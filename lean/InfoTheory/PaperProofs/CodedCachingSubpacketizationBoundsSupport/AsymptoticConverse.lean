import InfoTheory.PaperProofs.CodedCachingSubpacketizationBoundsSupport.Duality
import InfoTheory.PaperProofs.CodedCachingSubpacketizationBoundsSupport.AnalyticLemmas
import InfoTheory.PaperProofs.CodedCachingSubpacketizationBoundsSupport.Laplacian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Continuous-Time Random-Walk Entropy Converse (Section 3 & Appendix A)

Proves:
- **Lemma 1** (`lem:identity`): Exact Hamming-distance and degree-variance cancellation,
  plus finite-`K` MAN converse `B ≥ 1` and `S/F ≥ R_MAN(K, γ)`.
- **Lemma 2** (`lem:mismatch`): Spectral mismatch bound on `U(t)` and uniform
  side-restriction concentration for `A(t)` and `C(t)`.
- **Lemma 5** (`lem:app-pos`): Strict positivity of `A(t), C(t), M - A(t), M - C(t)` for `t > 0`.
- **Theorem 2** (`thm:asymp-converse`): Asymptotic random-walk entropy converse (a) and
  infeasibility / boundary tradeoff / `c₀(γ)` / `R_MAN` bounds (b).
-/

namespace InfoTheory.PaperProofs.CodedCachingSubpacketizationBounds

open scoped BigOperators Matrix
open MeasureTheory Filter Topology

/-! ## Spin Indicators and Mismatch Sums on a Bipartite Induced-Matching Graph -/

section BipartiteSpins

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {K : ℕ}

/-- Incidence indicator `c_i(v) ∈ {0, 1}` of vertex `v ∈ X ⊕ Y` to matching `M_i`. -/
noncomputable def incInd (H : BipartiteInducedMatchingGraph X Y K) (i : Fin K) : X ⊕ Y → ℝ :=
  fun v =>
    match v with
    | Sum.inl x => if ∃ y, (x, y) ∈ H.matchings i then 1 else 0
    | Sum.inr y => if ∃ x, (x, y) ∈ H.matchings i then 1 else 0

/-- Polarity-flipped indicator `z_i(x) = c_i(x)` on `X`, `z_i(y) = 1 - c_i(y)` on `Y` (eq. `eq:zi`). -/
noncomputable def spinZ (H : BipartiteInducedMatchingGraph X Y K) (i : Fin K) : X ⊕ Y → ℝ :=
  fun v =>
    match v with
    | Sum.inl x => incInd H i (Sum.inl x)
    | Sum.inr y => 1 - incInd H i (Sum.inr y)

/-- Row-side indicator `ℓ = 1_X`. -/
def sideInd : X ⊕ Y → ℝ :=
  fun v => match v with | Sum.inl _ => 1 | Sum.inr _ => 0

/-- Edge Hamming distance `D_{xy} = ∑_i (z_i(x) - z_i(y))^2`. -/
noncomputable def edgeHamming (H : BipartiteInducedMatchingGraph X Y K) (e : X × Y) : ℝ :=
  ∑ i : Fin K, (spinZ H i (Sum.inl e.1) - spinZ H i (Sum.inr e.2)) ^ 2

lemma incInd_zero_or_one (H : BipartiteInducedMatchingGraph X Y K) (i : Fin K) (v : X ⊕ Y) :
    incInd H i v = 0 ∨ incInd H i v = 1 := by
  cases v <;> simp only [incInd] <;> split_ifs <;> simp

lemma spinZ_zero_or_one (H : BipartiteInducedMatchingGraph X Y K) (i : Fin K) (v : X ⊕ Y) :
    spinZ H i v = 0 ∨ spinZ H i v = 1 := by
  cases v with
  | inl x => exact incInd_zero_or_one H i (Sum.inl x)
  | inr y =>
    rcases incInd_zero_or_one H i (Sum.inr y) with h | h <;> simp [spinZ, h]

lemma spinZ_sq (H : BipartiteInducedMatchingGraph X Y K) (i : Fin K) (v : X ⊕ Y) :
    spinZ H i v * spinZ H i v = spinZ H i v := by
  rcases spinZ_zero_or_one H i v with h | h <;> simp [h]

lemma spinZ_bounds (H : BipartiteInducedMatchingGraph X Y K) (i : Fin K) (v : X ⊕ Y) :
    0 ≤ spinZ H i v ∧ spinZ H i v ≤ 1 := by
  rcases spinZ_zero_or_one H i v with h | h <;> simp [h]

lemma sum_incInd_eq_deg (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] (v : X ⊕ Y) :
    ∑ i : Fin K, incInd H i v = (graphDeg H.toSimpleGraph v : ℝ) := by
  classical
  cases v with
  | inl x =>
    have hcard : (Finset.univ.filter fun i : Fin K => ∃ y, (x, y) ∈ H.matchings i).card =
        graphDeg H.toSimpleGraph (Sum.inl x) := by
      unfold graphDeg
      refine Finset.card_bij
        (fun i hi => Sum.inr (Classical.choose (Finset.mem_filter.mp hi).2)) ?_ ?_ ?_
      · intro i hi
        have hmem := Classical.choose_spec (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact H.mem_edgeSet.mpr ⟨i, hmem⟩
      · intro i₁ hi₁ i₂ hi₂ hEq
        have h1 := Classical.choose_spec (Finset.mem_filter.mp hi₁).2
        have h2 := Classical.choose_spec (Finset.mem_filter.mp hi₂).2
        have hy : Classical.choose (Finset.mem_filter.mp hi₁).2 =
            Classical.choose (Finset.mem_filter.mp hi₂).2 := Sum.inr.inj hEq
        rw [hy] at h1
        by_contra hne
        exact Finset.disjoint_left.mp (H.disjoint hne) h1 h2
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        cases u with
        | inl _ => exact False.elim hu
        | inr y =>
          rcases H.mem_edgeSet.mp hu with ⟨i, hi⟩
          have hi' : i ∈ Finset.univ.filter fun i : Fin K => ∃ y, (x, y) ∈ H.matchings i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hi⟩
          refine ⟨i, hi', ?_⟩
          congr 1
          exact H.left_unique i x _ y (Classical.choose_spec (Finset.mem_filter.mp hi').2) hi
    rw [← hcard]
    simp [incInd, Finset.sum_boole]
  | inr y =>
    have hcard : (Finset.univ.filter fun i : Fin K => ∃ x, (x, y) ∈ H.matchings i).card =
        graphDeg H.toSimpleGraph (Sum.inr y) := by
      unfold graphDeg
      refine Finset.card_bij
        (fun i hi => Sum.inl (Classical.choose (Finset.mem_filter.mp hi).2)) ?_ ?_ ?_
      · intro i hi
        have hmem := Classical.choose_spec (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact H.mem_edgeSet.mpr ⟨i, hmem⟩
      · intro i₁ hi₁ i₂ hi₂ hEq
        have h1 := Classical.choose_spec (Finset.mem_filter.mp hi₁).2
        have h2 := Classical.choose_spec (Finset.mem_filter.mp hi₂).2
        have hx : Classical.choose (Finset.mem_filter.mp hi₁).2 =
            Classical.choose (Finset.mem_filter.mp hi₂).2 := Sum.inl.inj hEq
        rw [hx] at h1
        by_contra hne
        exact Finset.disjoint_left.mp (H.disjoint hne) h1 h2
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        cases u with
        | inr _ => exact False.elim hu
        | inl x =>
          rcases H.mem_edgeSet.mp hu with ⟨i, hi⟩
          have hi' : i ∈ Finset.univ.filter fun i : Fin K => ∃ x, (x, y) ∈ H.matchings i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi⟩
          refine ⟨i, hi', ?_⟩
          congr 1
          exact H.right_unique i _ x y (Classical.choose_spec (Finset.mem_filter.mp hi').2) hi
    rw [← hcard]
    simp [incInd, Finset.sum_boole]

/-- Lemma 1 (edge Hamming distance): For any bipartite union `H` of `K` edge-disjoint induced
matchings and every edge `e = (x, y) ∈ E`, `D_{xy} = K + 2 - d_x - d_y ≥ 1`. -/
lemma edgeHamming_eq (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] {e : X × Y} (he : e ∈ H.edgeSet) :
    edgeHamming H e =
      (K : ℝ) + 2 - (graphDeg H.toSimpleGraph (Sum.inl e.1) : ℝ) -
        (graphDeg H.toSimpleGraph (Sum.inr e.2) : ℝ) ∧
    1 ≤ edgeHamming H e := by
  classical
  rcases H.mem_edgeSet.mp he with ⟨i₀, hi₀⟩
  -- For each i: (z_i(x) - z_i(y))^2 = (c_i(x) + c_i(y) - 1)^2
  -- For i = i₀: c_{i₀}(x) = 1, c_{i₀}(y) = 1, so (z_{i₀}(x) - z_{i₀}(y))^2 = 1.
  -- For i ≠ i₀: inducedness precludes c_i(x) = 1 ∧ c_i(y) = 1, so c_i(x) * c_i(y) = 0,
  -- hence (c_i(x) + c_i(y) - 1)^2 = 1 - c_i(x) - c_i(y)!
  have hterm : ∀ i : Fin K,
      (spinZ H i (Sum.inl e.1) - spinZ H i (Sum.inr e.2)) ^ 2 =
      (if i = i₀ then 2 else 0) + 1 - incInd H i (Sum.inl e.1) - incInd H i (Sum.inr e.2) := by
    intro i
    change (incInd H i (Sum.inl e.1) - (1 - incInd H i (Sum.inr e.2))) ^ 2 = _
    by_cases h : i = i₀
    · subst h
      have hx1 : incInd H i (Sum.inl e.1) = 1 := by simp [incInd]; exact ⟨e.2, hi₀⟩
      have hy1 : incInd H i (Sum.inr e.2) = 1 := by simp [incInd]; exact ⟨e.1, hi₀⟩
      rw [if_pos rfl, hx1, hy1]; norm_num
    · rw [if_neg h]
      -- Show incInd H i (inl e.1) * incInd H i (inr e.2) = 0 by inducedness
      have hprod : incInd H i (Sum.inl e.1) * incInd H i (Sum.inr e.2) = 0 := by
        rcases incInd_zero_or_one H i (Sum.inl e.1) with hx0 | hx1
        · simp [hx0]
        · rcases incInd_zero_or_one H i (Sum.inr e.2) with hy0 | hy1
          · simp [hy0]
          · exfalso
            have hx_ex : ∃ y', (e.1, y') ∈ H.matchings i := by
              by_contra hno; simp [incInd, hno] at hx1
            have hy_ex : ∃ x', (x', e.2) ∈ H.matchings i := by
              by_contra hno; simp [incInd, hno] at hy1
            rcases hx_ex with ⟨y', hy'⟩
            rcases hy_ex with ⟨x', hx'⟩
            have hEq := H.induced i i₀ e.1 y' x' e.2 hy' hx' hi₀
            exact h hEq.symm
      rcases incInd_zero_or_one H i (Sum.inl e.1) with hx0 | hx1 <;>
        rcases incInd_zero_or_one H i (Sum.inr e.2) with hy0 | hy1
      · rw [hx0, hy0]; norm_num
      · rw [hx0, hy1]; norm_num
      · rw [hx1, hy0]; norm_num
      · rw [hx1, hy1] at hprod; norm_num at hprod
  have hEq : edgeHamming H e =
      (K : ℝ) + 2 - (graphDeg H.toSimpleGraph (Sum.inl e.1) : ℝ) -
        (graphDeg H.toSimpleGraph (Sum.inr e.2) : ℝ) := by
    unfold edgeHamming
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [sum_incInd_eq_deg H (Sum.inl e.1), sum_incInd_eq_deg H (Sum.inr e.2)]
    ring
  have hge1 : 1 ≤ edgeHamming H e := by
    unfold edgeHamming
    have hle := Finset.single_le_sum
      (f := fun i : Fin K => (spinZ H i (Sum.inl e.1) - spinZ H i (Sum.inr e.2)) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
    have hx1 : spinZ H i₀ (Sum.inl e.1) = 1 := by simp [spinZ, incInd]; exact ⟨e.2, hi₀⟩
    have hy0 : spinZ H i₀ (Sum.inr e.2) = 0 := by
      have : incInd H i₀ (Sum.inr e.2) = 1 := by simp [incInd]; exact ⟨e.1, hi₀⟩
      simp [spinZ, this]
    rw [hx1, hy0] at hle
    norm_num at hle
    exact hle
  exact ⟨hEq, hge1⟩

lemma sum_deg_left (H : BipartiteInducedMatchingGraph X Y K) [DecidableRel H.toSimpleGraph.Adj] :
    ∑ x : X, (graphDeg H.toSimpleGraph (Sum.inl x) : ℝ) = (H.edgeSet.card : ℝ) := by
  have hnat : ∑ x : X, graphDeg H.toSimpleGraph (Sum.inl x) = H.edgeSet.card := by
    have hfib : ∀ x : X, graphDeg H.toSimpleGraph (Sum.inl x) =
        (H.edgeSet.filter fun e => e.1 = x).card := by
      intro x
      unfold graphDeg
      refine Finset.card_bij (fun u hu => (x, match u with | Sum.inl _ => False.elim (by simpa [BipartiteInducedMatchingGraph.toSimpleGraph] using (Finset.mem_filter.mp hu).2) | Sum.inr y => y)) ?_ ?_ ?_
      · intro u hu
        cases u with
        | inl _ => exact False.elim (by simpa [BipartiteInducedMatchingGraph.toSimpleGraph] using (Finset.mem_filter.mp hu).2)
        | inr y =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact ⟨hu, trivial⟩
      · intro u₁ hu₁ u₂ hu₂ hEq
        cases u₁ with
        | inl _ => exact False.elim (by simpa [BipartiteInducedMatchingGraph.toSimpleGraph] using (Finset.mem_filter.mp hu₁).2)
        | inr y₁ =>
          cases u₂ with
          | inl _ => exact False.elim (by simpa [BipartiteInducedMatchingGraph.toSimpleGraph] using (Finset.mem_filter.mp hu₂).2)
          | inr y₂ =>
            exact congrArg Sum.inr (Prod.mk.inj hEq).2
      · intro ⟨x', y⟩ hmem
        simp only [Finset.mem_filter] at hmem
        rcases hmem with ⟨he, rfl⟩
        exact ⟨Sum.inr y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
    simp_rw [hfib]
    exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => Finset.mem_univ _)).symm
  exact_mod_cast hnat

lemma sum_deg_right (H : BipartiteInducedMatchingGraph X Y K) [DecidableRel H.toSimpleGraph.Adj] :
    ∑ y : Y, (graphDeg H.toSimpleGraph (Sum.inr y) : ℝ) = (H.edgeSet.card : ℝ) := by
  have hnat : ∑ y : Y, graphDeg H.toSimpleGraph (Sum.inr y) = H.edgeSet.card := by
    have hfib : ∀ y : Y, graphDeg H.toSimpleGraph (Sum.inr y) =
        (H.edgeSet.filter fun e => e.2 = y).card := by
      intro y
      unfold graphDeg
      refine Finset.card_bij (fun u hu => (match u with | Sum.inl x => x | Sum.inr _ => False.elim (by simpa [BipartiteInducedMatchingGraph.toSimpleGraph] using (Finset.mem_filter.mp hu).2), y)) ?_ ?_ ?_
      · intro u hu
        cases u with
        | inr _ => exact False.elim (by simpa [BipartiteInducedMatchingGraph.toSimpleGraph] using (Finset.mem_filter.mp hu).2)
        | inl x =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact ⟨hu, trivial⟩
      · intro u₁ hu₁ u₂ hu₂ hEq
        cases u₁ with
        | inr _ => exact False.elim (by simpa [BipartiteInducedMatchingGraph.toSimpleGraph] using (Finset.mem_filter.mp hu₁).2)
        | inl x₁ =>
          cases u₂ with
          | inr _ => exact False.elim (by simpa [BipartiteInducedMatchingGraph.toSimpleGraph] using (Finset.mem_filter.mp hu₂).2)
          | inl x₂ =>
            exact congrArg Sum.inl (Prod.mk.inj hEq).1
      · intro ⟨x, y'⟩ hmem
        simp only [Finset.mem_filter] at hmem
        rcases hmem with ⟨he, rfl⟩
        exact ⟨Sum.inl x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
    simp_rw [hfib]
    exact (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ _ => Finset.mem_univ _)).symm
  exact_mod_cast hnat

lemma sum_edgeSet_deg_left (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] :
    ∑ e ∈ H.edgeSet, (graphDeg H.toSimpleGraph (Sum.inl e.1) : ℝ) =
      ∑ x : X, (graphDeg H.toSimpleGraph (Sum.inl x) : ℝ) ^ 2 := by
  have hnat : ∑ e ∈ H.edgeSet, graphDeg H.toSimpleGraph (Sum.inl e.1) =
      ∑ x : X, graphDeg H.toSimpleGraph (Sum.inl x) * graphDeg H.toSimpleGraph (Sum.inl x) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := H.edgeSet) (t := Finset.univ) (g := Prod.fst)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hconst : ∑ e ∈ H.edgeSet.filter (fun e => e.1 = x), graphDeg H.toSimpleGraph (Sum.inl e.1) =
        (H.edgeSet.filter fun e => e.1 = x).card * graphDeg H.toSimpleGraph (Sum.inl x) := by
      rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2]),
        Finset.sum_const, smul_eq_mul]
    rw [hconst]
    have hfib : (H.edgeSet.filter fun e => e.1 = x).card = graphDeg H.toSimpleGraph (Sum.inl x) := by
      unfold graphDeg
      refine Finset.card_bij (fun e _ => Sum.inr e.2) ?_ ?_ ?_
      · intro ⟨x', y⟩ he
        rcases Finset.mem_filter.mp he with ⟨hmem, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      · intro ⟨x₁, y₁⟩ he₁ ⟨x₂, y₂⟩ he₂ hEq
        have hx1 := (Finset.mem_filter.mp he₁).2
        have hx2 := (Finset.mem_filter.mp he₂).2
        exact Prod.ext (hx1.trans hx2.symm) (Sum.inr.inj hEq)
      · intro u hu
        cases u with
        | inl _ => exact False.elim (by simpa [BipartiteInducedMatchingGraph.toSimpleGraph] using (Finset.mem_filter.mp hu).2)
        | inr y =>
          exact ⟨(x, y), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩, rfl⟩
    rw [hfib]
  have hR : (∑ e ∈ H.edgeSet, (graphDeg H.toSimpleGraph (Sum.inl e.1) : ℝ)) =
      ∑ x : X, (graphDeg H.toSimpleGraph (Sum.inl x) : ℝ) * (graphDeg H.toSimpleGraph (Sum.inl x) : ℝ) := by
    exact_mod_cast hnat
  simpa [sq] using hR

lemma sum_edgeSet_deg_right (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] :
    ∑ e ∈ H.edgeSet, (graphDeg H.toSimpleGraph (Sum.inr e.2) : ℝ) =
      ∑ y : Y, (graphDeg H.toSimpleGraph (Sum.inr y) : ℝ) ^ 2 := by
  have hnat : ∑ e ∈ H.edgeSet, graphDeg H.toSimpleGraph (Sum.inr e.2) =
      ∑ y : Y, graphDeg H.toSimpleGraph (Sum.inr y) * graphDeg H.toSimpleGraph (Sum.inr y) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := H.edgeSet) (t := Finset.univ) (g := Prod.snd)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hconst : ∑ e ∈ H.edgeSet.filter (fun e => e.2 = y), graphDeg H.toSimpleGraph (Sum.inr e.2) =
        (H.edgeSet.filter fun e => e.2 = y).card * graphDeg H.toSimpleGraph (Sum.inr y) := by
      rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2]),
        Finset.sum_const, smul_eq_mul]
    rw [hconst]
    have hfib : (H.edgeSet.filter fun e => e.2 = y).card = graphDeg H.toSimpleGraph (Sum.inr y) := by
      unfold graphDeg
      refine Finset.card_bij (fun e _ => Sum.inl e.1) ?_ ?_ ?_
      · intro ⟨x, y'⟩ he
        rcases Finset.mem_filter.mp he with ⟨hmem, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      · intro ⟨x₁, y₁⟩ he₁ ⟨x₂, y₂⟩ he₂ hEq
        have hy1 := (Finset.mem_filter.mp he₁).2
        have hy2 := (Finset.mem_filter.mp he₂).2
        exact Prod.ext (Sum.inl.inj hEq) (hy1.trans hy2.symm)
      · intro u hu
        cases u with
        | inr _ => exact False.elim (by simpa [BipartiteInducedMatchingGraph.toSimpleGraph] using (Finset.mem_filter.mp hu).2)
        | inl x =>
          exact ⟨(x, y), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩, rfl⟩
    rw [hfib]
  have hR : (∑ e ∈ H.edgeSet, (graphDeg H.toSimpleGraph (Sum.inr e.2) : ℝ)) =
      ∑ y : Y, (graphDeg H.toSimpleGraph (Sum.inr y) : ℝ) * (graphDeg H.toSimpleGraph (Sum.inr y) : ℝ) := by
    exact_mod_cast hnat
  simpa [sq] using hR

/-- Sum of `D_{xy}` over all edges equals `|E|(K + 2) - ∑_v d_v^2`. -/
lemma sum_edgeHamming_eq (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] :
    ∑ e ∈ H.edgeSet, edgeHamming H e =
      (H.edgeSet.card : ℝ) * ((K : ℝ) + 2) -
        ∑ v : X ⊕ Y, (graphDeg H.toSimpleGraph v : ℝ) ^ 2 := by
  have hcongr : ∑ e ∈ H.edgeSet, edgeHamming H e =
      ∑ e ∈ H.edgeSet, ((K : ℝ) + 2 - (graphDeg H.toSimpleGraph (Sum.inl e.1) : ℝ) -
        (graphDeg H.toSimpleGraph (Sum.inr e.2) : ℝ)) :=
    Finset.sum_congr rfl fun e he => (edgeHamming_eq H he).1
  rw [hcongr]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [sum_edgeSet_deg_left, sum_edgeSet_deg_right, Fintype.sum_sum_type]
  ring

/-- Total Dirichlet energy of the polarity spins `z_i` equals `(1/n) ∑_{xy ∈ E} D_{xy}`. -/
lemma sum_dirichlet_spinZ (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] :
    ∑ i : Fin K, dirichlet H.toSimpleGraph (spinZ H i) =
      (1 / (Fintype.card (X ⊕ Y) : ℝ)) * ∑ e ∈ H.edgeSet, edgeHamming H e := by
  simp_rw [dirichlet_bipartite]
  rw [← Finset.mul_sum, Finset.sum_comm]
  rfl

/-- Total bit-mismatch sum `U(t)` (eq. `eq:Ut`). -/
noncomputable def mismatchU (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] (t : ℝ) : ℝ :=
  ∑ i : Fin K, uInner (spinZ H i) (spinZ H i - heatKernel H.toSimpleGraph t *ᵥ spinZ H i)

/-- Row-restricted bit-mismatch sum `A(t)` (eq. `eq:At`). -/
noncomputable def mismatchA (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] (t : ℝ) : ℝ :=
  (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
    ∑ i : Fin K, ∑ x : X, ∑ w : X ⊕ Y,
      heatKernel H.toSimpleGraph t w (Sum.inl x) * spinZ H i (Sum.inl x) * (1 - spinZ H i w)

/-- Symbol-restricted bit-mismatch sum `C(t)` (eq. `eq:Ct`). -/
noncomputable def mismatchC (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] (t : ℝ) : ℝ :=
  (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
    ∑ i : Fin K, ∑ y : Y, ∑ w : X ⊕ Y,
      heatKernel H.toSimpleGraph t w (Sum.inr y) * (1 - spinZ H i (Sum.inr y)) * spinZ H i w

/-- Lemma 5 (`lem:app-pos`): Whenever `H` has at least one edge, for every `t > 0`,
all four aggregate masses `A(t)`, `C(t)`, `M - A(t)`, `M - C(t)` are strictly positive. -/
lemma lemma_app_pos [Nonempty X] [Nonempty Y] (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] (hne : H.edgeSet.Nonempty) {t : ℝ} (ht : 0 < t) :
    let M : ℝ := (H.edgeSet.card : ℝ) / (Fintype.card (X ⊕ Y) : ℝ)
    0 < mismatchA H t ∧ 0 < mismatchC H t ∧
    0 < M - mismatchA H t ∧ 0 < M - mismatchC H t := by
  intro M
  have hn_pos : (0 : ℝ) < (Fintype.card (X ⊕ Y) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rcases hne with ⟨⟨x₀, y₀⟩, he₀⟩
  rcases H.mem_edgeSet.mp he₀ with ⟨i₀, hi₀⟩
  have hadj : H.toSimpleGraph.Adj (Sum.inl x₀) (Sum.inr y₀) := he₀
  have hzx1 : spinZ H i₀ (Sum.inl x₀) = 1 := by simp [spinZ, incInd]; exact ⟨y₀, hi₀⟩
  have hzy0 : spinZ H i₀ (Sum.inr y₀) = 0 := by
    have : incInd H i₀ (Sum.inr y₀) = 1 := by simp [incInd]; exact ⟨x₀, hi₀⟩
    simp [spinZ, this]
  -- Positivity of A(t): ≥ (1/n) P_t(y₀, x₀) > 0
  have hA_pos : 0 < mismatchA H t := by
    unfold mismatchA
    apply mul_pos (by positivity)
    have hnn : ∀ i : Fin K, ∀ x : X, ∀ w : X ⊕ Y,
        0 ≤ heatKernel H.toSimpleGraph t w (Sum.inl x) * spinZ H i (Sum.inl x) * (1 - spinZ H i w) := by
      intro i x w
      have h1 := heatKernel_nonneg H.toSimpleGraph ht.le w (Sum.inl x)
      have h2 := (spinZ_bounds H i (Sum.inl x)).1
      have h3 : 0 ≤ 1 - spinZ H i w := by linarith [(spinZ_bounds H i w).2]
      positivity
    have hle1 : heatKernel H.toSimpleGraph t (Sum.inr y₀) (Sum.inl x₀) *
          spinZ H i₀ (Sum.inl x₀) * (1 - spinZ H i₀ (Sum.inr y₀)) ≤
        ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl x₀) *
          spinZ H i₀ (Sum.inl x₀) * (1 - spinZ H i₀ w) :=
      Finset.single_le_sum (fun w _ => hnn i₀ x₀ w) (Finset.mem_univ (Sum.inr y₀))
    have hle2 : ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl x₀) *
          spinZ H i₀ (Sum.inl x₀) * (1 - spinZ H i₀ w) ≤
        ∑ x : X, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl x) *
          spinZ H i₀ (Sum.inl x) * (1 - spinZ H i₀ w) :=
      Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun w _ => hnn i₀ x w) (Finset.mem_univ x₀)
    have hle3 : ∑ x : X, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl x) *
          spinZ H i₀ (Sum.inl x) * (1 - spinZ H i₀ w) ≤
        ∑ i : Fin K, ∑ x : X, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl x) *
          spinZ H i (Sum.inl x) * (1 - spinZ H i w) :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun w _ => hnn i x w)
        (Finset.mem_univ i₀)
    have hp : 0 < heatKernel H.toSimpleGraph t (Sum.inr y₀) (Sum.inl x₀) :=
      heatKernel_pos_of_reachable H.toSimpleGraph ht hadj.symm.reachable
    have hstep : heatKernel H.toSimpleGraph t (Sum.inr y₀) (Sum.inl x₀) ≤
        ∑ i : Fin K, ∑ x : X, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl x) *
          spinZ H i (Sum.inl x) * (1 - spinZ H i w) := by
      calc heatKernel H.toSimpleGraph t (Sum.inr y₀) (Sum.inl x₀)
          = heatKernel H.toSimpleGraph t (Sum.inr y₀) (Sum.inl x₀) *
              spinZ H i₀ (Sum.inl x₀) * (1 - spinZ H i₀ (Sum.inr y₀)) := by rw [hzx1, hzy0]; ring
        _ ≤ _ := le_trans hle1 (le_trans hle2 hle3)
    exact lt_of_lt_of_le hp hstep
  -- Positivity of C(t): ≥ (1/n) P_t(x₀, y₀) > 0
  have hC_pos : 0 < mismatchC H t := by
    unfold mismatchC
    apply mul_pos (by positivity)
    have hnn : ∀ i : Fin K, ∀ y : Y, ∀ w : X ⊕ Y,
        0 ≤ heatKernel H.toSimpleGraph t w (Sum.inr y) * (1 - spinZ H i (Sum.inr y)) * spinZ H i w := by
      intro i y w
      have h1 := heatKernel_nonneg H.toSimpleGraph ht.le w (Sum.inr y)
      have h2 : 0 ≤ 1 - spinZ H i (Sum.inr y) := by linarith [(spinZ_bounds H i (Sum.inr y)).2]
      have h3 := (spinZ_bounds H i w).1
      positivity
    have hle1 : heatKernel H.toSimpleGraph t (Sum.inl x₀) (Sum.inr y₀) *
          (1 - spinZ H i₀ (Sum.inr y₀)) * spinZ H i₀ (Sum.inl x₀) ≤
        ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr y₀) *
          (1 - spinZ H i₀ (Sum.inr y₀)) * spinZ H i₀ w :=
      Finset.single_le_sum (fun w _ => hnn i₀ y₀ w) (Finset.mem_univ (Sum.inl x₀))
    have hle2 : ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr y₀) *
          (1 - spinZ H i₀ (Sum.inr y₀)) * spinZ H i₀ w ≤
        ∑ y : Y, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr y) *
          (1 - spinZ H i₀ (Sum.inr y)) * spinZ H i₀ w :=
      Finset.single_le_sum (fun y _ => Finset.sum_nonneg fun w _ => hnn i₀ y w) (Finset.mem_univ y₀)
    have hle3 : ∑ y : Y, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr y) *
          (1 - spinZ H i₀ (Sum.inr y)) * spinZ H i₀ w ≤
        ∑ i : Fin K, ∑ y : Y, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr y) *
          (1 - spinZ H i (Sum.inr y)) * spinZ H i w :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun w _ => hnn i y w)
        (Finset.mem_univ i₀)
    have hp : 0 < heatKernel H.toSimpleGraph t (Sum.inl x₀) (Sum.inr y₀) :=
      heatKernel_pos_of_reachable H.toSimpleGraph ht hadj.reachable
    have hstep : heatKernel H.toSimpleGraph t (Sum.inl x₀) (Sum.inr y₀) ≤
        ∑ i : Fin K, ∑ y : Y, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr y) *
          (1 - spinZ H i (Sum.inr y)) * spinZ H i w := by
      calc heatKernel H.toSimpleGraph t (Sum.inl x₀) (Sum.inr y₀)
          = heatKernel H.toSimpleGraph t (Sum.inl x₀) (Sum.inr y₀) *
              (1 - spinZ H i₀ (Sum.inr y₀)) * spinZ H i₀ (Sum.inl x₀) := by rw [hzx1, hzy0]; ring
        _ ≤ _ := le_trans hle1 (le_trans hle2 hle3)
    exact lt_of_lt_of_le hp hstep
  -- Express M - A(t) = (1/n) ∑_i ∑_x ∑_w P_t(w, x) z_i(x) z_i(w)
  have hMA_eq : M - mismatchA H t =
      (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
        ∑ i : Fin K, ∑ x : X, ∑ w : X ⊕ Y,
          heatKernel H.toSimpleGraph t w (Sum.inl x) * spinZ H i (Sum.inl x) * spinZ H i w := by
    have hM : M = (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
        ∑ i : Fin K, ∑ x : X, ∑ w : X ⊕ Y,
          heatKernel H.toSimpleGraph t w (Sum.inl x) * spinZ H i (Sum.inl x) := by
      have hinner : ∀ i : Fin K, ∀ x : X,
          ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl x) * spinZ H i (Sum.inl x) =
          spinZ H i (Sum.inl x) := by
        intro i x
        rw [← Finset.sum_mul]
        have hrow : ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl x) = 1 := by
          simp_rw [heatKernel_symm H.toSimpleGraph t _ (Sum.inl x)]
          exact heatKernel_row_sum H.toSimpleGraph t (Sum.inl x)
        rw [hrow, one_mul]
      simp_rw [hinner]
      rw [Finset.sum_comm]
      have hdeg : ∑ x : X, ∑ i : Fin K, spinZ H i (Sum.inl x) = (H.edgeSet.card : ℝ) := by
        have : ∀ x : X, ∑ i : Fin K, spinZ H i (Sum.inl x) = (graphDeg H.toSimpleGraph (Sum.inl x) : ℝ) :=
          fun x => sum_incInd_eq_deg H (Sum.inl x)
        simp_rw [this]
        exact sum_deg_left H
      rw [hdeg]; dsimp [M]; ring
    rw [hM]; unfold mismatchA; rw [← mul_sub]
    congr 1
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => by ring
  have hMA_pos : 0 < M - mismatchA H t := by
    rw [hMA_eq]
    apply mul_pos (by positivity)
    have hnn : ∀ i : Fin K, ∀ x : X, ∀ w : X ⊕ Y,
        0 ≤ heatKernel H.toSimpleGraph t w (Sum.inl x) * spinZ H i (Sum.inl x) * spinZ H i w := fun i x w => by
      have h1 := heatKernel_nonneg H.toSimpleGraph ht.le w (Sum.inl x)
      have h2 := (spinZ_bounds H i (Sum.inl x)).1
      have h3 := (spinZ_bounds H i w).1
      positivity
    have hle1 : heatKernel H.toSimpleGraph t (Sum.inl x₀) (Sum.inl x₀) *
          spinZ H i₀ (Sum.inl x₀) * spinZ H i₀ (Sum.inl x₀) ≤
        ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl x₀) *
          spinZ H i₀ (Sum.inl x₀) * spinZ H i₀ w :=
      Finset.single_le_sum (fun w _ => hnn i₀ x₀ w) (Finset.mem_univ (Sum.inl x₀))
    have hle2 : ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl x₀) *
          spinZ H i₀ (Sum.inl x₀) * spinZ H i₀ w ≤
        ∑ x : X, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl x) *
          spinZ H i₀ (Sum.inl x) * spinZ H i₀ w :=
      Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun w _ => hnn i₀ x w) (Finset.mem_univ x₀)
    have hle3 : ∑ x : X, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl x) *
          spinZ H i₀ (Sum.inl x) * spinZ H i₀ w ≤
        ∑ i : Fin K, ∑ x : X, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl x) *
          spinZ H i (Sum.inl x) * spinZ H i w :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun w _ => hnn i x w)
        (Finset.mem_univ i₀)
    have hp : 0 < heatKernel H.toSimpleGraph t (Sum.inl x₀) (Sum.inl x₀) :=
      heatKernel_pos_of_reachable H.toSimpleGraph ht (SimpleGraph.Reachable.refl _)
    have hstep : heatKernel H.toSimpleGraph t (Sum.inl x₀) (Sum.inl x₀) ≤
        ∑ i : Fin K, ∑ x : X, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl x) *
          spinZ H i (Sum.inl x) * spinZ H i w := by
      calc heatKernel H.toSimpleGraph t (Sum.inl x₀) (Sum.inl x₀)
          = heatKernel H.toSimpleGraph t (Sum.inl x₀) (Sum.inl x₀) *
              spinZ H i₀ (Sum.inl x₀) * spinZ H i₀ (Sum.inl x₀) := by rw [hzx1]; ring
        _ ≤ _ := le_trans hle1 (le_trans hle2 hle3)
    exact lt_of_lt_of_le hp hstep
  -- Express M - C(t) = (1/n) ∑_i ∑_y ∑_w P_t(w, y) (1 - z_i(y)) (1 - z_i(w))
  have hMC_eq : M - mismatchC H t =
      (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
        ∑ i : Fin K, ∑ y : Y, ∑ w : X ⊕ Y,
          heatKernel H.toSimpleGraph t w (Sum.inr y) * (1 - spinZ H i (Sum.inr y)) * (1 - spinZ H i w) := by
    have hM : M = (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
        ∑ i : Fin K, ∑ y : Y, ∑ w : X ⊕ Y,
          heatKernel H.toSimpleGraph t w (Sum.inr y) * (1 - spinZ H i (Sum.inr y)) := by
      have hinner : ∀ i : Fin K, ∀ y : Y,
          ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr y) * (1 - spinZ H i (Sum.inr y)) =
          1 - spinZ H i (Sum.inr y) := by
        intro i y
        rw [← Finset.sum_mul]
        have hrow : ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr y) = 1 := by
          simp_rw [heatKernel_symm H.toSimpleGraph t _ (Sum.inr y)]
          exact heatKernel_row_sum H.toSimpleGraph t (Sum.inr y)
        rw [hrow, one_mul]
      simp_rw [hinner]
      rw [Finset.sum_comm]
      have hdeg : ∑ y : Y, ∑ i : Fin K, (1 - spinZ H i (Sum.inr y)) = (H.edgeSet.card : ℝ) := by
        have : ∀ y : Y, ∑ i : Fin K, (1 - spinZ H i (Sum.inr y)) = (graphDeg H.toSimpleGraph (Sum.inr y) : ℝ) := by
          intro y
          have h1 : ∀ i : Fin K, 1 - spinZ H i (Sum.inr y) = incInd H i (Sum.inr y) := fun i => by
            dsimp [spinZ]; ring
          simp_rw [h1]
          exact sum_incInd_eq_deg H (Sum.inr y)
        simp_rw [this]
        exact sum_deg_right H
      rw [hdeg]; dsimp [M]; ring
    rw [hM]; unfold mismatchC; rw [← mul_sub]
    congr 1
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => by ring
  have hMC_pos : 0 < M - mismatchC H t := by
    rw [hMC_eq]
    apply mul_pos (by positivity)
    have hnn : ∀ i : Fin K, ∀ y : Y, ∀ w : X ⊕ Y,
        0 ≤ heatKernel H.toSimpleGraph t w (Sum.inr y) * (1 - spinZ H i (Sum.inr y)) * (1 - spinZ H i w) := fun i y w => by
      have h1 := heatKernel_nonneg H.toSimpleGraph ht.le w (Sum.inr y)
      have h2 : 0 ≤ 1 - spinZ H i (Sum.inr y) := by linarith [(spinZ_bounds H i (Sum.inr y)).2]
      have h3 : 0 ≤ 1 - spinZ H i w := by linarith [(spinZ_bounds H i w).2]
      positivity
    have hle1 : heatKernel H.toSimpleGraph t (Sum.inr y₀) (Sum.inr y₀) *
          (1 - spinZ H i₀ (Sum.inr y₀)) * (1 - spinZ H i₀ (Sum.inr y₀)) ≤
        ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr y₀) *
          (1 - spinZ H i₀ (Sum.inr y₀)) * (1 - spinZ H i₀ w) :=
      Finset.single_le_sum (fun w _ => hnn i₀ y₀ w) (Finset.mem_univ (Sum.inr y₀))
    have hle2 : ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr y₀) *
          (1 - spinZ H i₀ (Sum.inr y₀)) * (1 - spinZ H i₀ w) ≤
        ∑ y : Y, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr y) *
          (1 - spinZ H i₀ (Sum.inr y)) * (1 - spinZ H i₀ w) :=
      Finset.single_le_sum (fun y _ => Finset.sum_nonneg fun w _ => hnn i₀ y w) (Finset.mem_univ y₀)
    have hle3 : ∑ y : Y, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr y) *
          (1 - spinZ H i₀ (Sum.inr y)) * (1 - spinZ H i₀ w) ≤
        ∑ i : Fin K, ∑ y : Y, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr y) *
          (1 - spinZ H i (Sum.inr y)) * (1 - spinZ H i w) :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun w _ => hnn i y w)
        (Finset.mem_univ i₀)
    have hp : 0 < heatKernel H.toSimpleGraph t (Sum.inr y₀) (Sum.inr y₀) :=
      heatKernel_pos_of_reachable H.toSimpleGraph ht (SimpleGraph.Reachable.refl _)
    have hstep : heatKernel H.toSimpleGraph t (Sum.inr y₀) (Sum.inr y₀) ≤
        ∑ i : Fin K, ∑ y : Y, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr y) *
          (1 - spinZ H i (Sum.inr y)) * (1 - spinZ H i w) := by
      calc heatKernel H.toSimpleGraph t (Sum.inr y₀) (Sum.inr y₀)
          = heatKernel H.toSimpleGraph t (Sum.inr y₀) (Sum.inr y₀) *
              (1 - spinZ H i₀ (Sum.inr y₀)) * (1 - spinZ H i₀ (Sum.inr y₀)) := by rw [hzy0]; ring
        _ ≤ _ := le_trans hle1 (le_trans hle2 hle3)
    exact lt_of_lt_of_le hp hstep
  exact ⟨hA_pos, hC_pos, hMA_pos, hMC_pos⟩

/-- Entropy derivative lower bound in terms of `ψ(A(t)/M, C(t)/M)` (eq. `eq:Hprime-lb`). -/
lemma condEntropy_deriv_ge_psi [Nonempty X] [Nonempty Y] (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] (hne : H.edgeSet.Nonempty) {t : ℝ} (ht : 0 < t) :
    let M : ℝ := (H.edgeSet.card : ℝ) / (Fintype.card (X ⊕ Y) : ℝ)
    M * psi (mismatchA H t / M) (mismatchC H t / M) ≤ deriv (condEntropy H.toSimpleGraph) t := by
  classical
  intro M
  have hn_pos : (0 : ℝ) < (Fintype.card (X ⊕ Y) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM_pos : 0 < M := div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hne)) hn_pos
  obtain ⟨hA_pos, hC_pos, hMA_pos, hMC_pos⟩ := lemma_app_pos H hne ht
  rw [(hasDerivAt_condEntropy_bipartite H ht).deriv]
  -- Rewrite the sum over e ∈ H.edgeSet as a sum over i : Fin K and e ∈ H.matchings i
  have hbiU : ∀ w : X ⊕ Y,
      ∑ e ∈ H.edgeSet,
        (heatKernel H.toSimpleGraph t w (Sum.inl e.1) - heatKernel H.toSimpleGraph t w (Sum.inr e.2)) *
          Real.log (heatKernel H.toSimpleGraph t w (Sum.inl e.1) / heatKernel H.toSimpleGraph t w (Sum.inr e.2)) =
      ∑ i : Fin K, ∑ e ∈ H.matchings i,
        (heatKernel H.toSimpleGraph t w (Sum.inl e.1) - heatKernel H.toSimpleGraph t w (Sum.inr e.2)) *
          Real.log (heatKernel H.toSimpleGraph t w (Sum.inl e.1) / heatKernel H.toSimpleGraph t w (Sum.inr e.2)) := by
    intro w
    unfold BipartiteInducedMatchingGraph.edgeSet
    exact Finset.sum_biUnion fun i _ j _ hij => H.disjoint hij
  simp_rw [hbiU]
  -- Index set of triples (w, i, e) with e ∈ H.matchings i
  let allTriples : Finset ((X ⊕ Y) × (Σ i : Fin K, { e : X × Y // e ∈ H.matchings i })) := Finset.univ
  -- Split into group 1 (z_i(w) = 1) and group 0 (z_i(w) = 0)
  let pFun : ((X ⊕ Y) × (Σ i : Fin K, { e : X × Y // e ∈ H.matchings i })) → ℝ := fun q =>
    (1 / (Fintype.card (X ⊕ Y) : ℝ)) * heatKernel H.toSimpleGraph t q.1 (Sum.inl q.2.2.1.1)
  let qFun : ((X ⊕ Y) × (Σ i : Fin K, { e : X × Y // e ∈ H.matchings i })) → ℝ := fun q =>
    (1 / (Fintype.card (X ⊕ Y) : ℝ)) * heatKernel H.toSimpleGraph t q.1 (Sum.inr q.2.2.1.2)
  let S1 := allTriples.filter fun q => spinZ H q.2.1 q.1 = 1
  let S0 := allTriples.filter fun q => spinZ H q.2.1 q.1 = 0
  have hpart : ∀ q ∈ allTriples, q ∈ S1 ↔ q ∉ S0 := by
    intro q _
    simp only [S1, S0, Finset.mem_filter, allTriples, Finset.mem_univ, true_and]
    rcases spinZ_zero_or_one H q.2.1 q.1 with h | h <;> simp [h]
  have hS_disj : Disjoint S1 S0 := by
    rw [Finset.disjoint_left]
    intro q h1 h0
    exact (hpart q (Finset.mem_univ q)).mp h1 h0
  have hS_union : S1 ∪ S0 = allTriples := by
    ext q
    simp only [Finset.mem_union, allTriples, Finset.mem_univ, iff_true]
    by_cases h : q ∈ S0
    · exact Or.inr h
    · exact Or.inl ((hpart q (Finset.mem_univ q)).mpr h)
  -- Helper: sum over allTriples equals the nested sum
  have hsum_triples : ∀ f : (X ⊕ Y) → (i : Fin K) → (e : X × Y) → ℝ,
      ∑ q ∈ allTriples, f q.1 q.2.1 q.2.2.1 =
        ∑ w : X ⊕ Y, ∑ i : Fin K, ∑ e ∈ H.matchings i, f w i e := by
    intro f
    dsimp [allTriples]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_coe_sort (H.matchings i) (fun e => f w i e)
  -- Helper: sum of pFun over S1 is M - A(t), qFun over S1 is C(t), pFun over S0 is A(t), qFun over S0 is M - C(t)
  have hp_nonneg : ∀ q ∈ allTriples, 0 ≤ pFun q := fun q _ =>
    mul_nonneg (by positivity) (heatKernel_nonneg H.toSimpleGraph ht.le _ _)
  have hq_nonneg : ∀ q ∈ allTriples, 0 ≤ qFun q := fun q _ =>
    mul_nonneg (by positivity) (heatKernel_nonneg H.toSimpleGraph ht.le _ _)
  have hpq_zero : ∀ q ∈ allTriples, pFun q = 0 ↔ qFun q = 0 := fun q _ => by
    have hadj : H.toSimpleGraph.Adj (Sum.inl q.2.2.1.1) (Sum.inr q.2.2.1.2) :=
      H.mem_edgeSet.mpr ⟨q.2.1, q.2.2.2⟩
    dsimp [pFun, qFun]
    have hinv : (1 / (Fintype.card (X ⊕ Y) : ℝ)) ≠ 0 := by positivity
    simp only [mul_eq_zero, hinv, false_or]
    constructor
    · intro hp0
      have hnr : ¬ H.toSimpleGraph.Reachable q.1 (Sum.inl q.2.2.1.1) := fun hr =>
        (heatKernel_pos_of_reachable H.toSimpleGraph ht hr).ne' hp0
      have hnr' : ¬ H.toSimpleGraph.Reachable q.1 (Sum.inr q.2.2.1.2) := fun hr =>
        hnr (hr.trans hadj.symm.reachable)
      exact heatKernel_eq_zero_of_not_reachable H.toSimpleGraph t hnr'
    · intro hq0
      have hnr : ¬ H.toSimpleGraph.Reachable q.1 (Sum.inr q.2.2.1.2) := fun hr =>
        (heatKernel_pos_of_reachable H.toSimpleGraph ht hr).ne' hq0
      have hnr' : ¬ H.toSimpleGraph.Reachable q.1 (Sum.inl q.2.2.1.1) := fun hr =>
        hnr (hr.trans hadj.reachable)
      exact heatKernel_eq_zero_of_not_reachable H.toSimpleGraph t hnr'
  -- Compute the 4 sums
  have h_sum_pS0 : ∑ q ∈ S0, pFun q = mismatchA H t := by
    have h1 : ∑ q ∈ S0, pFun q = ∑ q ∈ allTriples, pFun q * (1 - spinZ H q.2.1 q.1) := by
      rw [← hS_union, Finset.sum_union hS_disj]
      have hzero1 : ∑ q ∈ S1, pFun q * (1 - spinZ H q.2.1 q.1) = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        have := (Finset.mem_filter.mp hq).2
        rw [this]; ring
      have hone0 : ∑ q ∈ S0, pFun q * (1 - spinZ H q.2.1 q.1) = ∑ q ∈ S0, pFun q := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have := (Finset.mem_filter.mp hq).2
        rw [this]; ring
      rw [hzero1, zero_add, hone0]
    rw [h1, hsum_triples (fun w i e => (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
      heatKernel H.toSimpleGraph t w (Sum.inl e.1) * (1 - spinZ H i w))]
    unfold mismatchA
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    -- Show ∑ e ∈ H.matchings i, ∑ w, P_t(w, e.1) (1 - z_i(w)) = ∑ x, ∑ w, P_t(w, x) z_i(x) (1 - z_i(w))
    have hfib : ∑ e ∈ H.matchings i, ∑ w : X ⊕ Y,
          heatKernel H.toSimpleGraph t w (Sum.inl e.1) * (1 - spinZ H i w) =
        ∑ x : X, ∑ w : X ⊕ Y,
          heatKernel H.toSimpleGraph t w (Sum.inl x) * (spinZ H i (Sum.inl x) * (1 - spinZ H i w)) := by
      have hleft : ∀ x : X,
          (∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl x) * (spinZ H i (Sum.inl x) * (1 - spinZ H i w))) =
          if ∃ y, (x, y) ∈ H.matchings i then
            ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl x) * (1 - spinZ H i w)
          else 0 := by
        intro x
        by_cases h : ∃ y, (x, y) ∈ H.matchings i
        · have hz : spinZ H i (Sum.inl x) = 1 := by simp [spinZ, incInd, h]
          simp [h, hz]
        · have hz : spinZ H i (Sum.inl x) = 0 := by simp [spinZ, incInd, h]
          simp [h, hz]
      simp_rw [hleft, ← Finset.sum_filter]
      refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
      · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, he⟩
      · intro e₁ he₁ e₂ he₂ hEq
        exact Prod.ext hEq (H.left_unique i e₁.1 e₁.2 e₂.2 he₁ (hEq ▸ he₂))
      · intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨y, hy⟩
        exact ⟨(x, y), hy, rfl⟩
      · intro _ _; rfl
    exact hfib
  have h_sum_qS1 : ∑ q ∈ S1, qFun q = mismatchC H t := by
    have h1 : ∑ q ∈ S1, qFun q = ∑ q ∈ allTriples, qFun q * spinZ H q.2.1 q.1 := by
      rw [← hS_union, Finset.sum_union hS_disj]
      have hzero0 : ∑ q ∈ S0, qFun q * spinZ H q.2.1 q.1 = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        have := (Finset.mem_filter.mp hq).2
        rw [this]; ring
      have hone1 : ∑ q ∈ S1, qFun q * spinZ H q.2.1 q.1 = ∑ q ∈ S1, qFun q := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have := (Finset.mem_filter.mp hq).2
        rw [this]; ring
      rw [hzero0, add_zero, hone1]
    rw [h1, hsum_triples (fun w i e => (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
      heatKernel H.toSimpleGraph t w (Sum.inr e.2) * spinZ H i w)]
    unfold mismatchC
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have hfib : ∑ e ∈ H.matchings i, ∑ w : X ⊕ Y,
          heatKernel H.toSimpleGraph t w (Sum.inr e.2) * spinZ H i w =
        ∑ y : Y, ∑ w : X ⊕ Y,
          heatKernel H.toSimpleGraph t w (Sum.inr y) * ((1 - spinZ H i (Sum.inr y)) * spinZ H i w) := by
      have hright : ∀ y : Y,
          (∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr y) * ((1 - spinZ H i (Sum.inr y)) * spinZ H i w)) =
          if ∃ x, (x, y) ∈ H.matchings i then
            ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr y) * spinZ H i w
          else 0 := by
        intro y
        by_cases h : ∃ x, (x, y) ∈ H.matchings i
        · have hz : 1 - spinZ H i (Sum.inr y) = 1 := by simp [spinZ, incInd, h]
          simp [h, hz]
        · have hz : 1 - spinZ H i (Sum.inr y) = 0 := by simp [spinZ, incInd, h]
          simp [h, hz]
      simp_rw [hright, ← Finset.sum_filter]
      refine Finset.sum_bij (fun e _ => e.2) ?_ ?_ ?_ ?_
      · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1, he⟩
      · intro e₁ he₁ e₂ he₂ hEq
        exact Prod.ext (H.right_unique i e₁.1 e₂.1 e₁.2 he₁ (hEq ▸ he₂)) hEq
      · intro y hy
        rcases (Finset.mem_filter.mp hy).2 with ⟨x, hx⟩
        exact ⟨(x, y), hx, rfl⟩
      · intro _ _; rfl
    exact hfib
  have h_sum_pAll : ∑ q ∈ allTriples, pFun q = M := by
    rw [hsum_triples (fun w _ e => (1 / (Fintype.card (X ⊕ Y) : ℝ)) * heatKernel H.toSimpleGraph t w (Sum.inl e.1))]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin K,
        ∑ w : X ⊕ Y, ∑ e ∈ H.matchings i, heatKernel H.toSimpleGraph t w (Sum.inl e.1) =
        ((H.matchings i).card : ℝ) := by
      intro i
      rw [Finset.sum_comm]
      have h1 : ∀ e ∈ H.matchings i, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl e.1) = 1 := fun e _ => by
        simp_rw [heatKernel_symm H.toSimpleGraph t _ (Sum.inl e.1)]
        exact heatKernel_row_sum H.toSimpleGraph t (Sum.inl e.1)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hinner]
    have hcard : (∑ i : Fin K, ((H.matchings i).card : ℝ)) = (H.edgeSet.card : ℝ) := by
      exact_mod_cast H.card_edgeSet.symm
    rw [hcard]; dsimp [M]; ring
  have h_sum_qAll : ∑ q ∈ allTriples, qFun q = M := by
    rw [hsum_triples (fun w _ e => (1 / (Fintype.card (X ⊕ Y) : ℝ)) * heatKernel H.toSimpleGraph t w (Sum.inr e.2))]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin K,
        ∑ w : X ⊕ Y, ∑ e ∈ H.matchings i, heatKernel H.toSimpleGraph t w (Sum.inr e.2) =
        ((H.matchings i).card : ℝ) := by
      intro i
      rw [Finset.sum_comm]
      have h1 : ∀ e ∈ H.matchings i, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr e.2) = 1 := fun e _ => by
        simp_rw [heatKernel_symm H.toSimpleGraph t _ (Sum.inr e.2)]
        exact heatKernel_row_sum H.toSimpleGraph t (Sum.inr e.2)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hinner]
    have hcard : (∑ i : Fin K, ((H.matchings i).card : ℝ)) = (H.edgeSet.card : ℝ) := by
      exact_mod_cast H.card_edgeSet.symm
    rw [hcard]; dsimp [M]; ring
  have h_sum_pS1 : ∑ q ∈ S1, pFun q = M - mismatchA H t := by
    have := Finset.sum_union hS_disj (f := pFun)
    rw [hS_union, h_sum_pAll, h_sum_pS0] at this
    linarith
  have h_sum_qS0 : ∑ q ∈ S0, qFun q = M - mismatchC H t := by
    have := Finset.sum_union hS_disj (f := qFun)
    rw [hS_union, h_sum_qAll, h_sum_qS1] at this
    linarith
  -- Apply symmetrized log-sum inequality to S1 and S0
  have hls1 := symm_log_sum_ineq S1 pFun qFun
    (fun q _ => hp_nonneg q (Finset.mem_univ q))
    (fun q _ => hq_nonneg q (Finset.mem_univ q))
    (fun q _ => hpq_zero q (Finset.mem_univ q))
    (by rw [h_sum_pS1]; exact hMA_pos)
    (by rw [h_sum_qS1]; exact hC_pos)
  have hls0 := symm_log_sum_ineq S0 pFun qFun
    (fun q _ => hp_nonneg q (Finset.mem_univ q))
    (fun q _ => hq_nonneg q (Finset.mem_univ q))
    (fun q _ => hpq_zero q (Finset.mem_univ q))
    (by rw [h_sum_pS0]; exact hA_pos)
    (by rw [h_sum_qS0]; exact hMC_pos)
  rw [h_sum_pS1, h_sum_qS1] at hls1
  rw [h_sum_pS0, h_sum_qS0] at hls0
  -- Combine S1 and S0 back into the entropy derivative
  have hrhs_eq :
      (∑ q ∈ S1, (pFun q - qFun q) * Real.log (pFun q / qFun q)) +
      (∑ q ∈ S0, (pFun q - qFun q) * Real.log (pFun q / qFun q)) =
      (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
        ∑ w : X ⊕ Y, ∑ i : Fin K, ∑ e ∈ H.matchings i,
          (heatKernel H.toSimpleGraph t w (Sum.inl e.1) - heatKernel H.toSimpleGraph t w (Sum.inr e.2)) *
            Real.log (heatKernel H.toSimpleGraph t w (Sum.inl e.1) / heatKernel H.toSimpleGraph t w (Sum.inr e.2)) := by
    rw [← Finset.sum_union hS_disj, hS_union]
    rw [hsum_triples (fun w _ e =>
      ((1 / (Fintype.card (X ⊕ Y) : ℝ)) * heatKernel H.toSimpleGraph t w (Sum.inl e.1) -
        (1 / (Fintype.card (X ⊕ Y) : ℝ)) * heatKernel H.toSimpleGraph t w (Sum.inr e.2)) *
      Real.log (((1 / (Fintype.card (X ⊕ Y) : ℝ)) * heatKernel H.toSimpleGraph t w (Sum.inl e.1)) /
        ((1 / (Fintype.card (X ⊕ Y) : ℝ)) * heatKernel H.toSimpleGraph t w (Sum.inr e.2))))]
    have hinv : (1 / (Fintype.card (X ⊕ Y) : ℝ)) ≠ 0 := by positivity
    simp_rw [mul_div_mul_left _ _ hinv, ← mul_sub, mul_assoc, ← Finset.mul_sum]
  -- Simplify LHS to M * psi (A/M) (C/M)
  have hlhs_eq :
      (M - mismatchA H t - mismatchC H t) * Real.log ((M - mismatchA H t) / mismatchC H t) +
      (mismatchA H t - (M - mismatchC H t)) * Real.log (mismatchA H t / (M - mismatchC H t)) =
      M * psi (mismatchA H t / M) (mismatchC H t / M) := by
    have hlog2 : Real.log (mismatchA H t / (M - mismatchC H t)) =
        -Real.log ((M - mismatchC H t) / mismatchA H t) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog2]
    have hlog_add : Real.log ((M - mismatchA H t) / mismatchC H t) +
        Real.log ((M - mismatchC H t) / mismatchA H t) =
        Real.log (((1 - mismatchA H t / M) * (1 - mismatchC H t / M)) /
          ((mismatchA H t / M) * (mismatchC H t / M))) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp [hM_pos.ne', hA_pos.ne', hC_pos.ne']
    unfold psi
    have hcoef : M * (1 - mismatchA H t / M - mismatchC H t / M) =
        M - mismatchA H t - mismatchC H t := by
      field_simp [hM_pos.ne']
    rw [← mul_assoc, hcoef, ← hlog_add]
    ring
  linarith

end BipartiteSpins

/-! ## Lemma 1 (`lem:identity`) and Lemma 2 (`lem:mismatch`) for PDAs -/

section PDAConverse

variable {K F Z S : ℕ}

/-- Parameters `p, q, B, a, b, M` of a `(K, F, Z, S)` PDA. -/
noncomputable def pdaP (F Z : ℕ) : ℝ := ((F - Z : ℕ) : ℝ) / (F : ℝ)
noncomputable def pdaQ (F Z S : ℕ) : ℝ := ((F - Z : ℕ) : ℝ) / (S : ℝ)
noncomputable def pdaB (K F Z S : ℕ) : ℝ := 2 + (K : ℝ) * (1 - pdaP F Z - pdaQ F Z S)
noncomputable def pdaA (F S : ℕ) : ℝ := (F : ℝ) / ((F + S : ℕ) : ℝ)
noncomputable def pdaBSide (F S : ℕ) : ℝ := (S : ℝ) / ((F + S : ℕ) : ℝ)
noncomputable def pdaM (K F Z S : ℕ) : ℝ := ((K * (F - Z) : ℕ) : ℝ) / ((F + S : ℕ) : ℝ)

/-- Lemma 1 (`lem:identity`): Exact Hamming-distance and degree-variance cancellation,
plus `B ≥ 1`, `p + q ≤ 1 + 1/K`, and the finite-`K` MAN converse. -/
theorem lemma_identity (P : PDA K F Z S) [DecidableRel P.toBipartiteRSGraph.toSimpleGraph.Adj] :
    let H := P.toBipartiteRSGraph.toBipartiteInducedMatchingGraph
    let p := pdaP F Z
    let q := pdaQ F Z S
    let B := pdaB K F Z S
    let m : ℝ := ((K * (F - Z) : ℕ) : ℝ)
    let dbar : Fin F ⊕ Fin S → ℝ := fun v => match v with | Sum.inl _ => (K : ℝ) * p | Sum.inr _ => (K : ℝ) * q
    (∑ e ∈ H.edgeSet, edgeHamming H e +
      ∑ v : Fin F ⊕ Fin S, ((graphDeg H.toSimpleGraph v : ℝ) - dbar v) ^ 2 = m * B) ∧
    1 ≤ B ∧
    p + q ≤ 1 + 1 / (K : ℝ) ∧
    (K : ℝ) * (1 - (Z : ℝ) / F) / (1 + (K : ℝ) * ((Z : ℝ) / F)) ≤ (S : ℝ) / F := by
  intro H p q B m dbar
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr P.hK
  have hFpos : (0 : ℝ) < F := Nat.cast_pos.mpr P.hF
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr P.hS
  have hFZpos : (0 : ℝ) < ((F - Z : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt P.hZ)
  have hm_eq : (H.edgeSet.card : ℝ) = m := by
    rw [H.card_edgeSet]
    have hcard : ∑ i : Fin K, (H.matchings i).card = K * (F - Z) := by
      simp [H, P.toBipartiteRSGraph.card_eq]
    dsimp [m]
    exact_mod_cast hcard
  have hm_pos : 0 < m := by
    dsimp [m]; push_cast; positivity
  have hvar : ∑ v : Fin F ⊕ Fin S, ((graphDeg H.toSimpleGraph v : ℝ) - dbar v) ^ 2 =
      (∑ v : Fin F ⊕ Fin S, (graphDeg H.toSimpleGraph v : ℝ) ^ 2) - m * (K : ℝ) * (p + q) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hL : ∑ x : Fin F, ((graphDeg H.toSimpleGraph (Sum.inl x) : ℝ) - (K : ℝ) * p) ^ 2 =
        (∑ x : Fin F, (graphDeg H.toSimpleGraph (Sum.inl x) : ℝ) ^ 2) - m * (K : ℝ) * p := by
      have hexp : ∀ x : Fin F, ((graphDeg H.toSimpleGraph (Sum.inl x) : ℝ) - (K : ℝ) * p) ^ 2 =
          (graphDeg H.toSimpleGraph (Sum.inl x) : ℝ) ^ 2 -
          2 * ((K : ℝ) * p) * (graphDeg H.toSimpleGraph (Sum.inl x) : ℝ) + ((K : ℝ) * p) ^ 2 :=
        fun x => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [sum_deg_left H, hm_eq]
      have hFp : (F : ℝ) * ((K : ℝ) * p) = m := by
        dsimp [p, pdaP, m]; push_cast; field_simp [hFpos.ne']
      nlinarith
    have hR : ∑ y : Fin S, ((graphDeg H.toSimpleGraph (Sum.inr y) : ℝ) - (K : ℝ) * q) ^ 2 =
        (∑ y : Fin S, (graphDeg H.toSimpleGraph (Sum.inr y) : ℝ) ^ 2) - m * (K : ℝ) * q := by
      have hexp : ∀ y : Fin S, ((graphDeg H.toSimpleGraph (Sum.inr y) : ℝ) - (K : ℝ) * q) ^ 2 =
          (graphDeg H.toSimpleGraph (Sum.inr y) : ℝ) ^ 2 -
          2 * ((K : ℝ) * q) * (graphDeg H.toSimpleGraph (Sum.inr y) : ℝ) + ((K : ℝ) * q) ^ 2 :=
        fun y => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [sum_deg_right H, hm_eq]
      have hSq : (S : ℝ) * ((K : ℝ) * q) = m := by
        dsimp [q, pdaQ, m]; push_cast; field_simp [hSpos.ne']
      nlinarith
    dsimp [dbar]
    rw [hL, hR]
    ring
  have hcancel : ∑ e ∈ H.edgeSet, edgeHamming H e +
      ∑ v : Fin F ⊕ Fin S, ((graphDeg H.toSimpleGraph v : ℝ) - dbar v) ^ 2 = m * B := by
    rw [sum_edgeHamming_eq H, hm_eq, hvar]
    dsimp [B, pdaB]
    ring
  have hD_ge : m ≤ ∑ e ∈ H.edgeSet, edgeHamming H e := by
    rw [← hm_eq]
    calc (H.edgeSet.card : ℝ) = ∑ _e ∈ H.edgeSet, (1 : ℝ) := by simp
      _ ≤ ∑ e ∈ H.edgeSet, edgeHamming H e :=
        Finset.sum_le_sum fun e he => (edgeHamming_eq H he).2
  have hvar_nn : 0 ≤ ∑ v : Fin F ⊕ Fin S, ((graphDeg H.toSimpleGraph v : ℝ) - dbar v) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB1 : 1 ≤ B := by nlinarith
  have hpq : p + q ≤ 1 + 1 / (K : ℝ) := by
    dsimp [B, pdaB] at hB1
    have : (K : ℝ) * (p + q) ≤ (K : ℝ) + 1 := by linarith
    have hdiv := (le_div_iff₀ hKpos).mpr (by linarith : (p + q) * (K : ℝ) ≤ (K : ℝ) + 1)
    have hrhs : ((K : ℝ) + 1) / (K : ℝ) = 1 + 1 / (K : ℝ) := by field_simp [hKpos.ne']
    linarith
  have hMAN : (K : ℝ) * (1 - (Z : ℝ) / F) / (1 + (K : ℝ) * ((Z : ℝ) / F)) ≤ (S : ℝ) / F := by
    have hp_eq : p = 1 - (Z : ℝ) / F := by
      dsimp [p, pdaP]
      rw [Nat.cast_sub P.hZ.le, sub_div, div_self hFpos.ne']
    have hq_eq : q = (1 - (Z : ℝ) / F) / ((S : ℝ) / F) := by
      dsimp [q, pdaQ]
      rw [Nat.cast_sub P.hZ.le]
      field_simp [hFpos.ne', hSpos.ne']
    have hden : 0 < 1 + (K : ℝ) * ((Z : ℝ) / F) := by positivity
    rw [div_le_iff₀ hden]
    have h1 : q ≤ (Z : ℝ) / F + 1 / (K : ℝ) := by linarith [hp_eq, hpq]
    have h2 : (1 - (Z : ℝ) / F) ≤ ((Z : ℝ) / F + 1 / (K : ℝ)) * ((S : ℝ) / F) := by
      rw [hq_eq, div_le_iff₀ (div_pos hSpos hFpos)] at h1
      exact h1
    have h3 : (K : ℝ) * ((Z : ℝ) / F + 1 / (K : ℝ)) = 1 + (K : ℝ) * ((Z : ℝ) / F) := by
      field_simp [hKpos.ne']; ring
    have h4 := mul_le_mul_of_nonneg_left h2 hKpos.le
    nlinarith
  exact ⟨hcancel, hB1, hpq, hMAN⟩

lemma Rman_anti_gamma {K : ℕ} {z γ : ℝ} (hz : z ≤ γ) (hγ : γ < 1) (hz0 : 0 ≤ z) :
    Rman K γ ≤ (K : ℝ) * (1 - z) / (1 + (K : ℝ) * z) := by
  unfold Rman
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h1 : 0 < 1 + (K : ℝ) * γ := by nlinarith
  have h2 : 0 < 1 + (K : ℝ) * z := by nlinarith
  rw [div_le_div_iff₀ h1 h2]
  have hid : (K : ℝ) * (1 - z) * (1 + (K : ℝ) * γ) - (K : ℝ) * (1 - γ) * (1 + (K : ℝ) * z) =
      (K : ℝ) * ((K : ℝ) + 1) * (γ - z) := by ring
  have hnn : 0 ≤ (K : ℝ) * ((K : ℝ) + 1) * (γ - z) := by
    have : 0 ≤ γ - z := by linarith
    positivity
  linarith

/-- Helper: Jensen's inequality for `λ ↦ 1 - e^{-tλ}` on finite nonnegative weights. -/
lemma jensen_one_sub_exp {ι : Type*} (s : Finset ι) (w lam : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < ∑ i ∈ s, w i)
    {t : ℝ} :
    ∑ i ∈ s, w i * (1 - Real.exp (-t * lam i)) ≤
      (∑ i ∈ s, w i) * (1 - Real.exp (-t * ((∑ i ∈ s, w i * lam i) / (∑ i ∈ s, w i)))) := by
  set W := ∑ i ∈ s, w i
  set μ := (∑ i ∈ s, w i * lam i) / W
  -- Since exp is convex, exp(-t lam_i) ≥ exp(-t μ) * (1 + (-t lam_i - (-t μ)))
  have hterm : ∀ i ∈ s,
      w i * Real.exp (-t * μ) * (1 - t * (lam i - μ)) ≤ w i * Real.exp (-t * lam i) := by
    intro i hi
    have h1 : 1 + (-t * lam i - (-t * μ)) ≤ Real.exp (-t * lam i - (-t * μ)) := by
      linarith [Real.add_one_le_exp (-t * lam i - (-t * μ))]
    have h2 : Real.exp (-t * μ) * (1 - t * (lam i - μ)) ≤ Real.exp (-t * lam i) := by
      calc Real.exp (-t * μ) * (1 - t * (lam i - μ))
          = Real.exp (-t * μ) * (1 + (-t * lam i - (-t * μ))) := by ring
        _ ≤ Real.exp (-t * μ) * Real.exp (-t * lam i - (-t * μ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (-t * lam i) := by rw [← Real.exp_add]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_left h2 (hw i hi)
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hlhs : ∑ i ∈ s, w i * Real.exp (-t * μ) * (1 - t * (lam i - μ)) = W * Real.exp (-t * μ) := by
    have hexp : ∀ i ∈ s, w i * Real.exp (-t * μ) * (1 - t * (lam i - μ)) =
        Real.exp (-t * μ) * w i - Real.exp (-t * μ) * t * (w i * lam i - μ * w i) :=
      fun i _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hzero : ∑ i ∈ s, w i * lam i - μ * W = 0 := by
      dsimp [μ]; field_simp [hW.ne']; ring
    rw [hzero]; ring
  rw [hlhs] at hsum
  have hrhs : ∑ i ∈ s, w i * (1 - Real.exp (-t * lam i)) = W - ∑ i ∈ s, w i * Real.exp (-t * lam i) := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib]
  rw [hrhs]
  linarith

set_option maxHeartbeats 1200000 in
/-- Lemma 2 (`lem:mismatch`): Spectral mismatch bound on `U(t)` and uniform side-restriction
concentration for `A(t)` and `C(t)`. -/
theorem lemma_mismatch (P : PDA K F Z S) [DecidableRel P.toBipartiteRSGraph.toSimpleGraph.Adj]
    {t : ℝ} (ht : 0 ≤ t) :
    let H := P.toBipartiteRSGraph.toBipartiteInducedMatchingGraph
    let p := pdaP F Z
    let q := pdaQ F Z S
    let B := pdaB K F Z S
    let a := pdaA F S
    let b := pdaBSide F S
    let M := pdaM K F Z S
    mismatchU H t ≤ (M / (p + q)) * (1 - Real.exp (-t * (p + q) * B)) ∧
    max |mismatchA H t - a * mismatchU H t| |mismatchC H t - b * mismatchU H t| ≤
      (2 * M * Real.sqrt ((K : ℝ) * B) + (K : ℝ) * Real.sqrt (M * B)) / ((K : ℝ) * (p + q)) := by
  intro H p q B a b M
  haveI : Nonempty (Fin F) := ⟨⟨0, P.hF⟩⟩
  haveI : Nonempty (Fin S) := ⟨⟨0, P.hS⟩⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr P.hK
  have hFpos : (0 : ℝ) < F := Nat.cast_pos.mpr P.hF
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr P.hS
  have hFZpos : (0 : ℝ) < ((F - Z : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt P.hZ)
  have hn_eq : (Fintype.card (Fin F ⊕ Fin S) : ℝ) = ((F + S : ℕ) : ℝ) := by simp
  have hn_pos : (0 : ℝ) < ((F + S : ℕ) : ℝ) := by push_cast; linarith
  have hp_pos : 0 < p := div_pos hFZpos hFpos
  have hq_pos : 0 < q := div_pos hFZpos hSpos
  have hpq_pos : 0 < p + q := by linarith
  have hM_pos : 0 < M := by dsimp [M, pdaM]; push_cast; positivity
  obtain ⟨hcancel, hB1, _, _⟩ := lemma_identity P
  have hB_pos : 0 < B := by linarith
  have hcard_E : (H.edgeSet.card : ℝ) = ((K * (F - Z) : ℕ) : ℝ) := by
    rw [H.card_edgeSet]
    have : ∑ i : Fin K, (H.matchings i).card = K * (F - Z) := by
      simp [H, P.toBipartiteRSGraph.card_eq]
    exact_mod_cast this
  -- Total Dirichlet energy bound: ∑_i ℰ(z_i) ≤ M B
  have hE_le : ∑ i : Fin K, dirichlet H.toSimpleGraph (spinZ H i) ≤ M * B := by
    rw [sum_dirichlet_spinZ H, hn_eq]
    have hD_le : ∑ e ∈ H.edgeSet, edgeHamming H e ≤ ((K * (F - Z) : ℕ) : ℝ) * B := by
      have hvar_nn : 0 ≤ ∑ v : Fin F ⊕ Fin S, ((graphDeg H.toSimpleGraph v : ℝ) -
          (match v with | Sum.inl _ => (K : ℝ) * p | Sum.inr _ => (K : ℝ) * q)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have h1 := mul_le_mul_of_nonneg_left hD_le (by positivity : (0 : ℝ) ≤ 1 / ((F + S : ℕ) : ℝ))
    have h2 : (1 / ((F + S : ℕ) : ℝ)) * (((K * (F - Z) : ℕ) : ℝ) * B) = M * B := by
      dsimp [M, pdaM]; ring
    linarith
  -- Sum of z_i(v) over v is S for every i
  have hsum_zi : ∀ i : Fin K, ∑ v : Fin F ⊕ Fin S, spinZ H i v = (S : ℝ) := by
    intro i
    rw [Fintype.sum_sum_type]
    have hX : ∑ x : Fin F, spinZ H i (Sum.inl x) = ((F - Z : ℕ) : ℝ) := by
      have hcard : (Finset.univ.filter fun x : Fin F => ∃ y, (x, y) ∈ H.matchings i).card = F - Z := by
        rw [← P.toBipartiteRSGraph.card_eq i]
        refine Finset.card_bij (fun x hx => (x, Classical.choose (Finset.mem_filter.mp hx).2)) ?_ ?_ ?_
        · intro x hx; exact Classical.choose_spec (Finset.mem_filter.mp hx).2
        · intro x₁ _ x₂ _ hEq; exact (Prod.mk.inj hEq).1
        · intro ⟨x, y⟩ hxy
          have hx' : x ∈ Finset.univ.filter fun x : Fin F => ∃ y, (x, y) ∈ H.matchings i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hxy⟩
          refine ⟨x, hx', ?_⟩
          exact Prod.ext rfl (H.left_unique i x _ y (Classical.choose_spec (Finset.mem_filter.mp hx').2) hxy)
      have hsum_eq : ∑ x : Fin F, spinZ H i (Sum.inl x) =
          ((Finset.univ.filter fun x : Fin F => ∃ y, (x, y) ∈ H.matchings i).card : ℝ) := by
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun x _ => by
          by_cases hx : ∃ y, (x, y) ∈ H.matchings i <;> simp [spinZ, incInd, hx]
      rw [hsum_eq, hcard]
    have hY : ∑ y : Fin S, spinZ H i (Sum.inr y) = (S : ℝ) - ((F - Z : ℕ) : ℝ) := by
      have hcard : (Finset.univ.filter fun y : Fin S => ∃ x, (x, y) ∈ H.matchings i).card = F - Z := by
        rw [← P.toBipartiteRSGraph.card_eq i]
        refine Finset.card_bij (fun y hy => (Classical.choose (Finset.mem_filter.mp hy).2, y)) ?_ ?_ ?_
        · intro y hy; exact Classical.choose_spec (Finset.mem_filter.mp hy).2
        · intro y₁ _ y₂ _ hEq; exact (Prod.mk.inj hEq).2
        · intro ⟨x, y⟩ hxy
          have hy' : y ∈ Finset.univ.filter fun y : Fin S => ∃ x, (x, y) ∈ H.matchings i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxy⟩
          refine ⟨y, hy', ?_⟩
          exact Prod.ext (H.right_unique i _ x y (Classical.choose_spec (Finset.mem_filter.mp hy').2) hxy) rfl
      have hsum_eq : ∑ y : Fin S, incInd H i (Sum.inr y) =
          ((Finset.univ.filter fun y : Fin S => ∃ x, (x, y) ∈ H.matchings i).card : ℝ) := by
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun y _ => by
          by_cases hy : ∃ x, (x, y) ∈ H.matchings i <;> simp [incInd, hy]
      have hsub : ∑ y : Fin S, spinZ H i (Sum.inr y) = (S : ℝ) - ∑ y : Fin S, incInd H i (Sum.inr y) := by
        simp [spinZ, Finset.sum_sub_distrib]
      rw [hsub, hsum_eq, hcard]
    rw [hX, hY]; ring
  -- Part 1: Spectral Jensen bound on U(t)
  have hU_bound : mismatchU H t ≤ (M / (p + q)) * (1 - Real.exp (-t * (p + q) * B)) := by
    let ztilde : Fin K → (Fin F ⊕ Fin S → ℝ) := fun i v => spinZ H i v - b
    -- Variance identity: ∑_i uInner (ztilde i) (ztilde i) = M / (p + q)
    have hV0 : ∑ i : Fin K, uInner (ztilde i) (ztilde i) = M / (p + q) := by
      have h1 : ∀ i : Fin K, uInner (ztilde i) (ztilde i) = a * b := by
        intro i
        unfold uInner
        rw [hn_eq]
        have hexp : ∑ v : Fin F ⊕ Fin S, ztilde i v * ztilde i v =
            (∑ v : Fin F ⊕ Fin S, spinZ H i v) - 2 * b * (∑ v : Fin F ⊕ Fin S, spinZ H i v) +
              ((F + S : ℕ) : ℝ) * b ^ 2 := by
          have : ∀ v, ztilde i v * ztilde i v = spinZ H i v - 2 * b * spinZ H i v + b ^ 2 := by
            intro v
            dsimp [ztilde]
            have := spinZ_sq H i v
            nlinarith
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          simp [hn_eq]
        rw [hexp, hsum_zi i]
        dsimp [a, b, pdaA, pdaBSide]
        push_cast
        field_simp [show (F : ℝ) + (S : ℝ) ≠ 0 by linarith]
        ring
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [a, b, M, p, q, pdaA, pdaBSide, pdaM, pdaP, pdaQ]
      push_cast
      field_simp [hFpos.ne', hSpos.ne', show (F : ℝ) + (S : ℝ) ≠ 0 by linarith,
        show ((F - Z : ℕ) : ℝ) / (F : ℝ) + ((F - Z : ℕ) : ℝ) / (S : ℝ) ≠ 0 by positivity]
      ring
    -- Also U(t) = ∑_i uInner (ztilde i) (ztilde i - P_t (ztilde i))
    have hU_tilde : mismatchU H t =
        ∑ i : Fin K, uInner (ztilde i) (ztilde i - heatKernel H.toSimpleGraph t *ᵥ ztilde i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hP1 : heatKernel H.toSimpleGraph t *ᵥ (fun _ => b) = fun _ => b := by
        ext v
        rw [Matrix.mulVec, dotProduct]
        have : ∑ w : Fin F ⊕ Fin S, heatKernel H.toSimpleGraph t v w * b =
            (∑ w : Fin F ⊕ Fin S, heatKernel H.toSimpleGraph t v w) * b := (Finset.sum_mul _ _ _).symm
        rw [this, heatKernel_row_sum, one_mul]
      have hsub : ztilde i - heatKernel H.toSimpleGraph t *ᵥ ztilde i =
          spinZ H i - heatKernel H.toSimpleGraph t *ᵥ spinZ H i := by
        have hPsub : heatKernel H.toSimpleGraph t *ᵥ ztilde i =
            heatKernel H.toSimpleGraph t *ᵥ spinZ H i - fun _ => b := by
          have : ztilde i = spinZ H i - fun _ => b := rfl
          rw [this, Matrix.mulVec_sub, hP1]
        ext v; simp [ztilde, hPsub]
      rw [hsub]
      have hconst0 : uInner (fun _ => b) (spinZ H i - heatKernel H.toSimpleGraph t *ᵥ spinZ H i) = 0 := by
        unfold uInner
        simp only [Pi.sub_apply]
        have hsum0 : ∑ v : Fin F ⊕ Fin S, b * (spinZ H i v - (heatKernel H.toSimpleGraph t *ᵥ spinZ H i) v) = 0 := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
          have hPsum : ∑ v : Fin F ⊕ Fin S, (heatKernel H.toSimpleGraph t *ᵥ spinZ H i) v =
              ∑ v : Fin F ⊕ Fin S, spinZ H i v := by
            simp only [Matrix.mulVec, dotProduct]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.sum_mul]
            have hcol : ∑ v : Fin F ⊕ Fin S, heatKernel H.toSimpleGraph t v w = 1 := by
              simp_rw [heatKernel_symm H.toSimpleGraph t _ w]
              exact heatKernel_row_sum H.toSimpleGraph t w
            rw [hcol, one_mul]
          rw [hPsum, sub_self, mul_zero]
        rw [hsum0, mul_zero]
      have hsplit : ztilde i = spinZ H i - fun _ => b := rfl
      rw [hsplit, uInner_sub_left, hconst0, sub_zero]
    -- Spectral weights μ_j = (1/n) ∑_i (∑_v ztilde_i(v) e_j(v))^2
    let μ : Fin (Fintype.card (Fin F ⊕ Fin S)) → ℝ := fun j =>
      (1 / (Fintype.card (Fin F ⊕ Fin S) : ℝ)) *
        ∑ i : Fin K, (∑ v : Fin F ⊕ Fin S, ztilde i v * lapEigenvec H.toSimpleGraph j v) ^ 2
    have hμ_nn : ∀ j, 0 ≤ μ j := fun j =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hμ_sum : ∑ j, μ j = M / (p + q) := by
      rw [← hV0]
      simp_rw [uInner_spectral H.toSimpleGraph]
      dsimp [μ]
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hμ_E : ∑ j, μ j * lapEigenval H.toSimpleGraph j ≤ M * B := by
      have hdir_eq : ∑ j, μ j * lapEigenval H.toSimpleGraph j =
          ∑ i : Fin K, dirichlet H.toSimpleGraph (ztilde i) := by
        simp_rw [dirichlet_spectral H.toSimpleGraph]
        dsimp [μ]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hdir_z : ∀ i : Fin K, dirichlet H.toSimpleGraph (ztilde i) = dirichlet H.toSimpleGraph (spinZ H i) := by
        intro i
        rw [dirichlet_bipartite, dirichlet_bipartite]
        congr 1; refine Finset.sum_congr rfl fun e _ => by dsimp [ztilde]; ring
      rw [hdir_eq]
      simp_rw [hdir_z]
      exact hE_le
    have hU_spec : mismatchU H t =
        ∑ j, μ j * (1 - Real.exp (-t * lapEigenval H.toSimpleGraph j)) := by
      rw [hU_tilde]
      have hterm : ∀ i : Fin K,
          uInner (ztilde i) (ztilde i - heatKernel H.toSimpleGraph t *ᵥ ztilde i) =
          (1 / (Fintype.card (Fin F ⊕ Fin S) : ℝ)) *
            ∑ j, (1 - Real.exp (-t * lapEigenval H.toSimpleGraph j)) *
              (∑ v : Fin F ⊕ Fin S, ztilde i v * lapEigenvec H.toSimpleGraph j v) ^ 2 := by
        intro i
        have hsub : uInner (ztilde i) (ztilde i - heatKernel H.toSimpleGraph t *ᵥ ztilde i) =
            uInner (ztilde i) (ztilde i) - uInner (ztilde i) (heatKernel H.toSimpleGraph t *ᵥ ztilde i) := by
          rw [uInner_comm, uInner_sub_left, uInner_comm (heatKernel H.toSimpleGraph t *ᵥ ztilde i)]
        rw [hsub, uInner_spectral H.toSimpleGraph, uInner_heatKernel_spectral H.toSimpleGraph,
          ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      dsimp [μ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ∀ i : Fin K,
          (1 / (Fintype.card (Fin F ⊕ Fin S) : ℝ)) *
            ((1 - Real.exp (-t * lapEigenval H.toSimpleGraph j)) *
              (∑ v : Fin F ⊕ Fin S, ztilde i v * lapEigenvec H.toSimpleGraph j v) ^ 2) =
          ((1 / (Fintype.card (Fin F ⊕ Fin S) : ℝ)) * (1 - Real.exp (-t * lapEigenval H.toSimpleGraph j))) *
            (∑ v : Fin F ⊕ Fin S, ztilde i v * lapEigenvec H.toSimpleGraph j v) ^ 2 := fun i => by ring
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.mul_sum]
      ring
    rw [hU_spec]
    have hJ := jensen_one_sub_exp Finset.univ μ (lapEigenval H.toSimpleGraph)
      (fun j _ => hμ_nn j) (by rw [hμ_sum]; positivity) (t := t)
    rw [hμ_sum] at hJ
    refine le_trans hJ ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : (∑ j, μ j * lapEigenval H.toSimpleGraph j) / (M / (p + q)) ≤ (p + q) * B := by
      rw [div_le_iff₀ (by positivity)]
      calc ∑ j, μ j * lapEigenval H.toSimpleGraph j ≤ M * B := hμ_E
        _ = (p + q) * B * (M / (p + q)) := by field_simp [hpq_pos.ne']
    have h2 : -t * ((p + q) * B) ≤ -t * ((∑ j, μ j * lapEigenval H.toSimpleGraph j) / (M / (p + q))) := by
      nlinarith
    have h3 : Real.exp (-t * ((p + q) * B)) ≤
        Real.exp (-t * ((∑ j, μ j * lapEigenval H.toSimpleGraph j) / (M / (p + q)))) :=
      Real.exp_le_exp.mpr h2
    have h4 : -t * (p + q) * B = -t * ((p + q) * B) := by ring
    rw [h4]
    linarith
  -- Part 2: Uniform side-restriction concentration for A(t) and C(t)
  have hAC_bound :
      max |mismatchA H t - a * mismatchU H t| |mismatchC H t - b * mismatchU H t| ≤
        (2 * M * Real.sqrt ((K : ℝ) * B) + (K : ℝ) * Real.sqrt (M * B)) / ((K : ℝ) * (p + q)) := by
    let ℓ : Fin F ⊕ Fin S → ℝ := sideInd
    let eVec : Fin F ⊕ Fin S → ℝ := fun v =>
      match v with
      | Sum.inl x => (graphDeg H.toSimpleGraph (Sum.inl x) : ℝ) - (K : ℝ) * p
      | Sum.inr y => -((graphDeg H.toSimpleGraph (Sum.inr y) : ℝ) - (K : ℝ) * q)
    -- L ℓ = K(p+q)(ℓ - a 1) + e
    have hLell : ∀ v : Fin F ⊕ Fin S,
        (laplacian H.toSimpleGraph *ᵥ ℓ) v = (K : ℝ) * (p + q) * (ℓ v - a) + eVec v := by
      intro v
      have h1a : 1 - a = b := by
        dsimp [a, b, pdaA, pdaBSide]; push_cast
        field_simp [show (F : ℝ) + (S : ℝ) ≠ 0 by linarith]; ring
      have hKp : (K : ℝ) * (p + q) * (1 - a) = (K : ℝ) * p := by
        dsimp [a, p, q, pdaA, pdaP, pdaQ]; push_cast
        field_simp [hFpos.ne', hSpos.ne', show (F : ℝ) + (S : ℝ) ≠ 0 by linarith]; ring
      have hKq : (K : ℝ) * (p + q) * (-a) = -((K : ℝ) * q) := by
        dsimp [a, p, q, pdaA, pdaP, pdaQ]; push_cast
        field_simp [hFpos.ne', hSpos.ne', show (F : ℝ) + (S : ℝ) ≠ 0 by linarith]; ring
      rw [laplacian_mulVec]
      cases v with
      | inl x =>
        have hsum : ∑ u : Fin F ⊕ Fin S, (if H.toSimpleGraph.Adj (Sum.inl x) u then ℓ (Sum.inl x) - ℓ u else 0) =
            (graphDeg H.toSimpleGraph (Sum.inl x) : ℝ) := by
          unfold graphDeg
          rw [Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl fun u _ => ?_
          cases u with
          | inl x' => simp [BipartiteInducedMatchingGraph.toSimpleGraph, ℓ, sideInd]
          | inr y => simp [ℓ, sideInd]
        rw [hsum]; dsimp [ℓ, sideInd, eVec]; linarith
      | inr y =>
        have hsum : ∑ u : Fin F ⊕ Fin S, (if H.toSimpleGraph.Adj (Sum.inr y) u then ℓ (Sum.inr y) - ℓ u else 0) =
            -(graphDeg H.toSimpleGraph (Sum.inr y) : ℝ) := by
          unfold graphDeg
          rw [Finset.card_filter]
          push_cast
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          cases u with
          | inr y' => simp [BipartiteInducedMatchingGraph.toSimpleGraph, ℓ]
          | inl x => split_ifs <;> simp [ℓ, sideInd]
        rw [hsum]; dsimp [ℓ, sideInd, eVec]
        have : (0 : ℝ) - a = -a := by ring
        rw [this]; linarith
    have he_norm : uInner eVec eVec ≤ M * B := by
      unfold uInner; rw [hn_eq]
      have hsq : ∑ v : Fin F ⊕ Fin S, eVec v * eVec v =
          ∑ v : Fin F ⊕ Fin S, ((graphDeg H.toSimpleGraph v : ℝ) -
            (match v with | Sum.inl _ => (K : ℝ) * p | Sum.inr _ => (K : ℝ) * q)) ^ 2 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        cases v <;> dsimp only [eVec] <;> ring
      rw [hsq]
      have hD_nn : 0 ≤ ∑ e ∈ H.edgeSet, edgeHamming H e :=
        Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hvar_le : ∑ v : Fin F ⊕ Fin S, ((graphDeg H.toSimpleGraph v : ℝ) -
          (match v with | Sum.inl _ => (K : ℝ) * p | Sum.inr _ => (K : ℝ) * q)) ^ 2 ≤
          ((K * (F - Z) : ℕ) : ℝ) * B := by linarith
      have h1 := mul_le_mul_of_nonneg_left hvar_le (by positivity : (0 : ℝ) ≤ 1 / ((F + S : ℕ) : ℝ))
      have h2 : (1 / ((F + S : ℕ) : ℝ)) * (((K * (F - Z) : ℕ) : ℝ) * B) = M * B := by
        dsimp [M, pdaM]; ring
      linarith
    have hE_ell : dirichlet H.toSimpleGraph ℓ = M := by
      rw [dirichlet_bipartite, hn_eq]
      have : ∑ _e ∈ H.edgeSet, (ℓ (Sum.inl _e.1) - ℓ (Sum.inr _e.2)) ^ 2 = (H.edgeSet.card : ℝ) := by
        simp [ℓ, sideInd]
      rw [this, hcard_E]; dsimp [M, pdaM]; ring
    -- Shared helper for any function g with 0 ≤ g(v) ≤ K and dirichlet G g ≤ 4 K M B:
    have hinner_bound : ∀ g : Fin F ⊕ Fin S → ℝ,
        (∀ v, 0 ≤ g v ∧ g v ≤ (K : ℝ)) →
        dirichlet H.toSimpleGraph g ≤ 4 * (K : ℝ) * M * B →
        |uInner (fun v => ℓ v - a) g| ≤
          (2 * M * Real.sqrt ((K : ℝ) * B) + (K : ℝ) * Real.sqrt (M * B)) / ((K : ℝ) * (p + q)) := by
      intro g hg_bnd hg_dir
      have hdecomp : (K : ℝ) * (p + q) * uInner (fun v => ℓ v - a) g =
          uInner (laplacian H.toSimpleGraph *ᵥ ℓ) g - uInner eVec g := by
        unfold uInner
        have hsum : ∑ v : Fin F ⊕ Fin S, (laplacian H.toSimpleGraph *ᵥ ℓ) v * g v =
            (K : ℝ) * (p + q) * (∑ v : Fin F ⊕ Fin S, (ℓ v - a) * g v) +
            ∑ v : Fin F ⊕ Fin S, eVec v * g v := by
          simp_rw [hLell, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hsum]; ring
      have h1 : |uInner (laplacian H.toSimpleGraph *ᵥ ℓ) g| ≤ 2 * M * Real.sqrt ((K : ℝ) * B) := by
        have hcs := dirichlet_cauchy_schwarz H.toSimpleGraph g ℓ
        have hsym : uInner (laplacian H.toSimpleGraph *ᵥ ℓ) g = uInner g (laplacian H.toSimpleGraph *ᵥ ℓ) :=
          uInner_comm _ _
        rw [hsym]
        have hsq : (uInner g (laplacian H.toSimpleGraph *ᵥ ℓ)) ^ 2 ≤ (2 * M * Real.sqrt ((K : ℝ) * B)) ^ 2 := by
          calc (uInner g (laplacian H.toSimpleGraph *ᵥ ℓ)) ^ 2
              ≤ dirichlet H.toSimpleGraph g * dirichlet H.toSimpleGraph ℓ := hcs
            _ = dirichlet H.toSimpleGraph g * M := by rw [hE_ell]
            _ ≤ (4 * (K : ℝ) * M * B) * M := mul_le_mul_of_nonneg_right hg_dir hM_pos.le
            _ = (2 * M * Real.sqrt ((K : ℝ) * B)) ^ 2 := by
                rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        exact abs_le_of_sq_le_sq hsq (by positivity)
      have h2 : |uInner eVec g| ≤ (K : ℝ) * Real.sqrt (M * B) := by
        have hg_norm : uInner g g ≤ (K : ℝ) ^ 2 := by
          unfold uInner
          have hle : ∑ v : Fin F ⊕ Fin S, g v * g v ≤ ∑ _v : Fin F ⊕ Fin S, (K : ℝ) ^ 2 :=
            Finset.sum_le_sum fun v _ => by
              have ⟨h0, hK⟩ := hg_bnd v
              nlinarith
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
          calc (1 / (Fintype.card (Fin F ⊕ Fin S) : ℝ)) * ∑ v, g v * g v
              ≤ (1 / (Fintype.card (Fin F ⊕ Fin S) : ℝ)) * ((Fintype.card (Fin F ⊕ Fin S) : ℝ) * (K : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left hle (by positivity)
            _ = (K : ℝ) ^ 2 := by field_simp [hn_eq ▸ hn_pos.ne']
        have hsq : (uInner eVec g) ^ 2 ≤ ((K : ℝ) * Real.sqrt (M * B)) ^ 2 := by
          calc (uInner eVec g) ^ 2 ≤ uInner eVec eVec * uInner g g := uInner_cauchy_schwarz eVec g
            _ ≤ (M * B) * (K : ℝ) ^ 2 :=
                mul_le_mul he_norm hg_norm (uInner_self_nonneg g) (by positivity)
            _ = ((K : ℝ) * Real.sqrt (M * B)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        exact abs_le_of_sq_le_sq hsq (by positivity)
      have habs : |(K : ℝ) * (p + q) * uInner (fun v => ℓ v - a) g| ≤
          2 * M * Real.sqrt ((K : ℝ) * B) + (K : ℝ) * Real.sqrt (M * B) := by
        rw [hdecomp]
        exact le_trans (abs_sub _ _) (add_le_add h1 h2)
      rw [abs_mul, abs_of_pos (mul_pos hKpos hpq_pos)] at habs
      exact (le_div_iff₀ (mul_pos hKpos hpq_pos)).mpr (by linarith)
    -- Helper: Dirichlet bound for g(v) = ∑_i α_i(v) β_i(v) with α_i, β_i ∈ [0, 1]
    have hprod_dir : ∀ (α β : Fin K → Fin F ⊕ Fin S → ℝ),
        (∀ i v, 0 ≤ α i v ∧ α i v ≤ 1) →
        (∀ i v, 0 ≤ β i v ∧ β i v ≤ 1) →
        (∑ i : Fin K, dirichlet H.toSimpleGraph (α i) ≤ M * B) →
        (∑ i : Fin K, dirichlet H.toSimpleGraph (β i) ≤ M * B) →
        dirichlet H.toSimpleGraph (fun v => ∑ i : Fin K, α i v * β i v) ≤ 4 * (K : ℝ) * M * B := by
      intro α β hα hβ hEα hEβ
      rw [dirichlet_bipartite]
      have hedge : ∀ e ∈ H.edgeSet,
          ((∑ i : Fin K, α i (Sum.inl e.1) * β i (Sum.inl e.1)) -
            (∑ i : Fin K, α i (Sum.inr e.2) * β i (Sum.inr e.2))) ^ 2 ≤
          2 * (K : ℝ) * ∑ i : Fin K, (α i (Sum.inl e.1) - α i (Sum.inr e.2)) ^ 2 +
          2 * (K : ℝ) * ∑ i : Fin K, (β i (Sum.inl e.1) - β i (Sum.inr e.2)) ^ 2 := by
        intro e _
        rw [← Finset.sum_sub_distrib]
        have hcs : (∑ i : Fin K, (α i (Sum.inl e.1) * β i (Sum.inl e.1) -
            α i (Sum.inr e.2) * β i (Sum.inr e.2))) ^ 2 ≤
            (K : ℝ) * ∑ i : Fin K, (α i (Sum.inl e.1) * β i (Sum.inl e.1) -
              α i (Sum.inr e.2) * β i (Sum.inr e.2)) ^ 2 := by
          have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
            (fun _ => (1 : ℝ))
            (fun i : Fin K => α i (Sum.inl e.1) * β i (Sum.inl e.1) -
              α i (Sum.inr e.2) * β i (Sum.inr e.2))
          simpa using this
        have hpt : ∀ i : Fin K,
            (α i (Sum.inl e.1) * β i (Sum.inl e.1) - α i (Sum.inr e.2) * β i (Sum.inr e.2)) ^ 2 ≤
            2 * (α i (Sum.inl e.1) - α i (Sum.inr e.2)) ^ 2 +
            2 * (β i (Sum.inl e.1) - β i (Sum.inr e.2)) ^ 2 := by
          intro i
          have h1 := hα i (Sum.inl e.1); have h2 := hα i (Sum.inr e.2)
          have h3 := hβ i (Sum.inl e.1); have h4 := hβ i (Sum.inr e.2)
          have hdecomp : α i (Sum.inl e.1) * β i (Sum.inl e.1) - α i (Sum.inr e.2) * β i (Sum.inr e.2) =
              (α i (Sum.inl e.1) - α i (Sum.inr e.2)) * β i (Sum.inl e.1) +
              α i (Sum.inr e.2) * (β i (Sum.inl e.1) - β i (Sum.inr e.2)) := by ring
          rw [hdecomp]
          have hsq2 : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by nlinarith [sq_nonneg (x - y)]
          have ha := hsq2 ((α i (Sum.inl e.1) - α i (Sum.inr e.2)) * β i (Sum.inl e.1))
            (α i (Sum.inr e.2) * (β i (Sum.inl e.1) - β i (Sum.inr e.2)))
          have hb1 : (β i (Sum.inl e.1)) ^ 2 ≤ 1 := by nlinarith
          have hb2 : (α i (Sum.inr e.2)) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (α i (Sum.inl e.1) - α i (Sum.inr e.2)),
            sq_nonneg (β i (Sum.inl e.1) - β i (Sum.inr e.2))]
        have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_pt
        nlinarith
      have hsum_e := Finset.sum_le_sum hedge
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_e
      have hswap1 : (1 / (Fintype.card (Fin F ⊕ Fin S) : ℝ)) *
          ∑ e ∈ H.edgeSet, ∑ i : Fin K, (α i (Sum.inl e.1) - α i (Sum.inr e.2)) ^ 2 =
          ∑ i : Fin K, dirichlet H.toSimpleGraph (α i) := by
        simp_rw [dirichlet_bipartite]; rw [← Finset.mul_sum, Finset.sum_comm]
      have hswap2 : (1 / (Fintype.card (Fin F ⊕ Fin S) : ℝ)) *
          ∑ e ∈ H.edgeSet, ∑ i : Fin K, (β i (Sum.inl e.1) - β i (Sum.inr e.2)) ^ 2 =
          ∑ i : Fin K, dirichlet H.toSimpleGraph (β i) := by
        simp_rw [dirichlet_bipartite]; rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 := mul_le_mul_of_nonneg_left hsum_e (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card (Fin F ⊕ Fin S) : ℝ))
      nlinarith [hswap1, hswap2, hEα, hEβ]
    -- Helper: P_t maps [0, 1]^V to [0, 1]^V
    have hP_bnd : ∀ f : Fin F ⊕ Fin S → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
        ∀ v, 0 ≤ (heatKernel H.toSimpleGraph t *ᵥ f) v ∧ (heatKernel H.toSimpleGraph t *ᵥ f) v ≤ 1 := by
      intro f hf v
      rw [Matrix.mulVec, dotProduct]
      constructor
      · exact Finset.sum_nonneg fun w _ => mul_nonneg (heatKernel_nonneg _ ht v w) (hf w).1
      · calc ∑ w, heatKernel H.toSimpleGraph t v w * f w
            ≤ ∑ w, heatKernel H.toSimpleGraph t v w * 1 :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hf w).2 (heatKernel_nonneg _ ht v w)
          _ = 1 := by simp [heatKernel_row_sum]
    -- Bound |A(t) - a U(t)| using g_t(v) = ∑_i z_i(v) (P_t (1 - z_i))(v)
    have hA_conc : |mismatchA H t - a * mismatchU H t| ≤
        (2 * M * Real.sqrt ((K : ℝ) * B) + (K : ℝ) * Real.sqrt (M * B)) / ((K : ℝ) * (p + q)) := by
      let g : Fin F ⊕ Fin S → ℝ := fun v =>
        ∑ i : Fin K, spinZ H i v * (heatKernel H.toSimpleGraph t *ᵥ (fun w => 1 - spinZ H i w)) v
      have hEq : mismatchA H t - a * mismatchU H t = uInner (fun v => ℓ v - a) g := by
        have hA_eq : mismatchA H t = uInner ℓ g := by
          unfold mismatchA uInner
          congr 1
          rw [Fintype.sum_sum_type]
          have hY0 : ∑ y : Fin S, ℓ (Sum.inr y) * g (Sum.inr y) = 0 := by simp [ℓ, sideInd]
          rw [hY0, add_zero]
          dsimp [ℓ, sideInd, g]
          simp only [one_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [heatKernel_symm H.toSimpleGraph t w (Sum.inl x)]; ring
        have hU_eq : mismatchU H t = uInner (fun _ => 1) g := by
          unfold mismatchU uInner
          rw [← Finset.mul_sum]
          congr 1
          dsimp [g]
          simp only [one_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
          have hP1 : (heatKernel H.toSimpleGraph t *ᵥ (fun w => 1 - spinZ H i w)) v =
              1 - (heatKernel H.toSimpleGraph t *ᵥ spinZ H i) v := by
            simp only [Matrix.mulVec, dotProduct, mul_sub, mul_one, Finset.sum_sub_distrib,
              heatKernel_row_sum]
          rw [hP1]
          have hsq := spinZ_sq H i v
          nlinarith
        rw [hA_eq, hU_eq]
        unfold uInner
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, one_mul]
        ring
      rw [hEq]
      apply hinner_bound g
      · intro v
        have h1 := fun i => hP_bnd (fun w => 1 - spinZ H i w)
          (fun w => ⟨by linarith [(spinZ_bounds H i w).2], by linarith [(spinZ_bounds H i w).1]⟩) v
        constructor
        · exact Finset.sum_nonneg fun i _ => mul_nonneg (spinZ_bounds H i v).1 (h1 i).1
        · calc ∑ i : Fin K, spinZ H i v * (heatKernel H.toSimpleGraph t *ᵥ (fun w => 1 - spinZ H i w)) v
              ≤ ∑ _i : Fin K, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                have := spinZ_bounds H i v; have := h1 i; nlinarith
            _ = (K : ℝ) := by simp
      · apply hprod_dir (spinZ H) (fun i => heatKernel H.toSimpleGraph t *ᵥ (fun w => 1 - spinZ H i w))
        · exact fun i v => spinZ_bounds H i v
        · exact fun i v => hP_bnd _ (fun w => ⟨by linarith [(spinZ_bounds H i w).2], by linarith [(spinZ_bounds H i w).1]⟩) v
        · exact hE_le
        · calc ∑ i : Fin K, dirichlet H.toSimpleGraph (heatKernel H.toSimpleGraph t *ᵥ (fun w => 1 - spinZ H i w))
              ≤ ∑ i : Fin K, dirichlet H.toSimpleGraph (fun w => 1 - spinZ H i w) :=
                Finset.sum_le_sum fun i _ => dirichlet_heatKernel_le H.toSimpleGraph ht _
            _ = ∑ i : Fin K, dirichlet H.toSimpleGraph (spinZ H i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [dirichlet_bipartite, dirichlet_bipartite]
                congr 1; refine Finset.sum_congr rfl fun e _ => by ring
            _ ≤ M * B := hE_le
    -- Bound |C(t) - b U(t)| using g̃_t(v) = ∑_i (1 - z_i(v)) (P_t z_i)(v)
    have hC_conc : |mismatchC H t - b * mismatchU H t| ≤
        (2 * M * Real.sqrt ((K : ℝ) * B) + (K : ℝ) * Real.sqrt (M * B)) / ((K : ℝ) * (p + q)) := by
      let gt : Fin F ⊕ Fin S → ℝ := fun v =>
        ∑ i : Fin K, (1 - spinZ H i v) * (heatKernel H.toSimpleGraph t *ᵥ spinZ H i) v
      have hEq : mismatchC H t - b * mismatchU H t = -(uInner (fun v => ℓ v - a) gt) := by
        have hC_eq : mismatchC H t = uInner (fun v => 1 - ℓ v) gt := by
          unfold mismatchC uInner
          congr 1
          rw [Fintype.sum_sum_type]
          have hX0 : ∑ x : Fin F, (1 - ℓ (Sum.inl x)) * gt (Sum.inl x) = 0 := by simp [ℓ, sideInd]
          rw [hX0, zero_add]
          dsimp [ℓ, sideInd, gt]
          simp only [sub_zero, one_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [heatKernel_symm H.toSimpleGraph t w (Sum.inr y)]; ring
        have hU_eq : mismatchU H t = uInner (fun _ => 1) gt := by
          unfold mismatchU uInner
          rw [← Finset.mul_sum]
          congr 1
          dsimp [gt]
          simp only [one_mul]
          symm
          rw [Finset.sum_comm]
          symm
          refine Finset.sum_congr rfl fun i _ => ?_
          have hPsum : ∑ v : Fin F ⊕ Fin S, (heatKernel H.toSimpleGraph t *ᵥ spinZ H i) v =
              ∑ v : Fin F ⊕ Fin S, spinZ H i v := by
            simp only [Matrix.mulVec, dotProduct]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.sum_mul]
            have hcol : ∑ v : Fin F ⊕ Fin S, heatKernel H.toSimpleGraph t v w = 1 := by
              simp_rw [heatKernel_symm H.toSimpleGraph t _ w]
              exact heatKernel_row_sum H.toSimpleGraph t w
            rw [hcol, one_mul]
          have h1 : ∑ v : Fin F ⊕ Fin S, (1 - spinZ H i v) * (heatKernel H.toSimpleGraph t *ᵥ spinZ H i) v =
              (∑ v : Fin F ⊕ Fin S, (heatKernel H.toSimpleGraph t *ᵥ spinZ H i) v) -
              ∑ v : Fin F ⊕ Fin S, spinZ H i v * (heatKernel H.toSimpleGraph t *ᵥ spinZ H i) v := by
            simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
          have h2 : ∑ v : Fin F ⊕ Fin S, spinZ H i v * (spinZ H i v - (heatKernel H.toSimpleGraph t *ᵥ spinZ H i) v) =
              (∑ v : Fin F ⊕ Fin S, spinZ H i v) -
              ∑ v : Fin F ⊕ Fin S, spinZ H i v * (heatKernel H.toSimpleGraph t *ᵥ spinZ H i) v := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, spinZ_sq]
          rw [h1, hPsum, ← h2]
        have hab : 1 - b = a := by
          dsimp [a, b, pdaA, pdaBSide]; push_cast
          field_simp [show (F : ℝ) + (S : ℝ) ≠ 0 by linarith]; ring
        rw [hC_eq, hU_eq]
        unfold uInner
        have hsum : ∑ v : Fin F ⊕ Fin S, (1 - ℓ v) * gt v - b * ∑ v : Fin F ⊕ Fin S, 1 * gt v =
            -(∑ v : Fin F ⊕ Fin S, (ℓ v - a) * gt v) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun v _ => by rw [← hab]; ring
        have hfac : (1 / (Fintype.card (Fin F ⊕ Fin S) : ℝ)) * ∑ v, (1 - ℓ v) * gt v -
            b * ((1 / (Fintype.card (Fin F ⊕ Fin S) : ℝ)) * ∑ v, 1 * gt v) =
            (1 / (Fintype.card (Fin F ⊕ Fin S) : ℝ)) *
              (∑ v, (1 - ℓ v) * gt v - b * ∑ v, 1 * gt v) := by ring
        rw [hfac, hsum]; ring
      rw [hEq, abs_neg]
      apply hinner_bound gt
      · intro v
        have h1 := fun i => hP_bnd (spinZ H i) (fun w => spinZ_bounds H i w) v
        constructor
        · exact Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(spinZ_bounds H i v).2]) (h1 i).1
        · calc ∑ i : Fin K, (1 - spinZ H i v) * (heatKernel H.toSimpleGraph t *ᵥ spinZ H i) v
              ≤ ∑ _i : Fin K, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                have := spinZ_bounds H i v; have := h1 i; nlinarith
            _ = (K : ℝ) := by simp
      · apply hprod_dir (fun i v => 1 - spinZ H i v) (fun i => heatKernel H.toSimpleGraph t *ᵥ spinZ H i)
        · exact fun i v => ⟨by linarith [(spinZ_bounds H i v).2], by linarith [(spinZ_bounds H i v).1]⟩
        · exact fun i v => hP_bnd (spinZ H i) (fun w => spinZ_bounds H i w) v
        · calc ∑ i : Fin K, dirichlet H.toSimpleGraph (fun v => 1 - spinZ H i v)
              = ∑ i : Fin K, dirichlet H.toSimpleGraph (spinZ H i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [dirichlet_bipartite, dirichlet_bipartite]
                congr 1; refine Finset.sum_congr rfl fun e _ => by ring
            _ ≤ M * B := hE_le
        · calc ∑ i : Fin K, dirichlet H.toSimpleGraph (heatKernel H.toSimpleGraph t *ᵥ spinZ H i)
              ≤ ∑ i : Fin K, dirichlet H.toSimpleGraph (spinZ H i) :=
                Finset.sum_le_sum fun i _ => dirichlet_heatKernel_le H.toSimpleGraph ht _
            _ ≤ M * B := hE_le
    exact max_le hA_conc hC_conc
  exact ⟨hU_bound, hAC_bound⟩

end PDAConverse

/-! ## Theorem 2 (`thm:asymp-converse`): Asymptotic Converse and Boundary Threshold -/

/-- Continuity of `deriv (condEntropy H.toSimpleGraph)` on `[a, b] ⊂ (0, ∞)`. -/
lemma condEntropy_bipartite_deriv_continuousOn {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {K : ℕ}
    (H : BipartiteInducedMatchingGraph X Y K) [DecidableRel H.toSimpleGraph.Adj]
    {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (deriv (condEntropy H.toSimpleGraph)) (Set.Icc a b) := by
  intro t ht
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  have heq : deriv (condEntropy H.toSimpleGraph) =ᶠ[𝓝 t]
      fun x => (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
        ∑ w : X ⊕ Y, ∑ e ∈ H.edgeSet,
          (heatKernel H.toSimpleGraph x w (Sum.inl e.1) -
            heatKernel H.toSimpleGraph x w (Sum.inr e.2)) *
          Real.log (heatKernel H.toSimpleGraph x w (Sum.inl e.1) /
            heatKernel H.toSimpleGraph x w (Sum.inr e.2)) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi (Set.mem_Ioi.mpr ht_pos)] with x hx
    exact (hasDerivAt_condEntropy_bipartite H (Set.mem_Ioi.mp hx)).deriv
  refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ heq.symm)
  have hP_cont : ∀ w u, Continuous (fun x : ℝ => heatKernel H.toSimpleGraph x w u) := fun w u => by
    unfold heatKernel; simp only [Matrix.of_apply]
    have hsum : ∀ s : Finset (Fin (Fintype.card (X ⊕ Y))),
        Continuous (fun x : ℝ => ∑ j ∈ s, Real.exp (-x * lapEigenval H.toSimpleGraph j) *
          lapEigenvec H.toSimpleGraph j w * lapEigenvec H.toSimpleGraph j u) := by
      intro s
      refine Finset.induction_on s (by simpa using continuous_const) ?_
      intro j s' hjs ih
      simp_rw [Finset.sum_insert hjs]
      exact (((Real.continuous_exp.comp (continuous_neg.mul continuous_const)).mul
        continuous_const).mul continuous_const).add ih
    exact hsum Finset.univ
  have hterm_cont : ∀ w : X ⊕ Y, ∀ e ∈ H.edgeSet,
      ContinuousAt (fun x : ℝ =>
        (heatKernel H.toSimpleGraph x w (Sum.inl e.1) -
          heatKernel H.toSimpleGraph x w (Sum.inr e.2)) *
        Real.log (heatKernel H.toSimpleGraph x w (Sum.inl e.1) /
          heatKernel H.toSimpleGraph x w (Sum.inr e.2))) t := by
    intro w e he
    by_cases hr : H.toSimpleGraph.Reachable w (Sum.inl e.1)
    · have hr' : H.toSimpleGraph.Reachable w (Sum.inr e.2) := hr.trans (SimpleGraph.Adj.reachable he)
      have hp1 : 0 < heatKernel H.toSimpleGraph t w (Sum.inl e.1) :=
        heatKernel_pos_of_reachable H.toSimpleGraph ht_pos hr
      have hp2 : 0 < heatKernel H.toSimpleGraph t w (Sum.inr e.2) :=
        heatKernel_pos_of_reachable H.toSimpleGraph ht_pos hr'
      exact ((hP_cont w (Sum.inl e.1)).continuousAt.sub (hP_cont w (Sum.inr e.2)).continuousAt).mul
        (((hP_cont w (Sum.inl e.1)).continuousAt.div (hP_cont w (Sum.inr e.2)).continuousAt hp2.ne').log
          (div_pos hp1 hp2).ne')
    · have hr' : ¬ H.toSimpleGraph.Reachable w (Sum.inr e.2) :=
        fun h => hr (h.trans (SimpleGraph.Adj.reachable he).symm)
      have h0 : (fun x : ℝ =>
          (heatKernel H.toSimpleGraph x w (Sum.inl e.1) -
            heatKernel H.toSimpleGraph x w (Sum.inr e.2)) *
          Real.log (heatKernel H.toSimpleGraph x w (Sum.inl e.1) /
            heatKernel H.toSimpleGraph x w (Sum.inr e.2))) = fun _ => 0 := by
        ext x
        rw [heatKernel_eq_zero_of_not_reachable _ _ hr, heatKernel_eq_zero_of_not_reachable _ _ hr']
        simp
      rw [h0]; exact continuousAt_const
  have hinner : ∀ w : X ⊕ Y, ∀ s : Finset (X × Y), (∀ e ∈ s, e ∈ H.edgeSet) →
      ContinuousAt (fun x : ℝ => ∑ e ∈ s,
        (heatKernel H.toSimpleGraph x w (Sum.inl e.1) -
          heatKernel H.toSimpleGraph x w (Sum.inr e.2)) *
        Real.log (heatKernel H.toSimpleGraph x w (Sum.inl e.1) /
          heatKernel H.toSimpleGraph x w (Sum.inr e.2))) t := by
    intro w s
    refine Finset.induction_on s (fun _ => by simpa using continuousAt_const) ?_
    intro e s' hes ih hs'
    simp_rw [Finset.sum_insert hes]
    exact (hterm_cont w e (hs' e (Finset.mem_insert_self _ _))).add
      (ih fun e' he' => hs' e' (Finset.mem_insert_of_mem he'))
  have houter : ∀ s : Finset (X ⊕ Y),
      ContinuousAt (fun x : ℝ => ∑ w ∈ s, ∑ e ∈ H.edgeSet,
        (heatKernel H.toSimpleGraph x w (Sum.inl e.1) -
          heatKernel H.toSimpleGraph x w (Sum.inr e.2)) *
        Real.log (heatKernel H.toSimpleGraph x w (Sum.inl e.1) /
          heatKernel H.toSimpleGraph x w (Sum.inr e.2))) t := by
    intro s
    refine Finset.induction_on s (by simpa using continuousAt_const) ?_
    intro w s' hws ih
    simp_rw [Finset.sum_insert hws]
    exact (hinner w H.edgeSet (fun _ h => h)).add ih
  exact continuousAt_const.mul (houter Finset.univ)

/-- Fundamental theorem of calculus for `s ↦ condEntropy H.toSimpleGraph (s / c) / d` on `[a, b]`. -/
lemma condEntropy_bipartite_ftc_div {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {K : ℕ}
    (H : BipartiteInducedMatchingGraph X Y K) [DecidableRel H.toSimpleGraph.Adj]
    {a b c d : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) :
    ContinuousOn (fun s => deriv (condEntropy H.toSimpleGraph) (s / c) / d / c) (Set.uIcc a b) ∧
    ∫ s in a..b, deriv (condEntropy H.toSimpleGraph) (s / c) / d / c =
      condEntropy H.toSimpleGraph (b / c) / d - condEntropy H.toSimpleGraph (a / c) / d := by
  have hcont : ContinuousOn (fun s => deriv (condEntropy H.toSimpleGraph) (s / c) / d / c)
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    have hcomp : ContinuousOn (fun s => deriv (condEntropy H.toSimpleGraph) (s / c)) (Set.Icc a b) := by
      have h1 := condEntropy_bipartite_deriv_continuousOn H (a := a / c) (b := b / c) (div_pos ha hc)
      refine h1.comp (continuous_id.div_const c).continuousOn fun s hs => ?_
      exact ⟨div_le_div_of_nonneg_right hs.1 hc.le, div_le_div_of_nonneg_right hs.2 hc.le⟩
    exact (hcomp.div_const d).div_const c
  refine ⟨hcont, ?_⟩
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hcont.intervalIntegrable
  intro s hs
  rw [Set.uIcc_of_le hab] at hs
  have ht_pos : 0 < s / c := div_pos (lt_of_lt_of_le ha hs.1) hc
  have hd := hasDerivAt_condEntropy_bipartite H ht_pos
  have hd' : HasDerivAt (condEntropy H.toSimpleGraph)
      (deriv (condEntropy H.toSimpleGraph) (s / c)) (s / c) := by
    rw [hd.deriv]; exact hd
  have hdiv : HasDerivAt (fun x : ℝ => x / c) (1 / c) s := (hasDerivAt_id' s).div_const c
  have hcomp : HasDerivAt (fun x => condEntropy H.toSimpleGraph (x / c))
      (deriv (condEntropy H.toSimpleGraph) (s / c) * (1 / c)) s := by
    simpa [Function.comp_def] using HasDerivAt.comp s hd' hdiv
  have hdivd := hcomp.div_const d
  have hval : deriv (condEntropy H.toSimpleGraph) (s / c) * (1 / c) / d =
      deriv (condEntropy H.toSimpleGraph) (s / c) / d / c := by ring
  rwa [hval] at hdivd

/-- Continuity of `s ↦ r(1 - r) ψ((1 - r)(1 - e^{-s}), r(1 - e^{-s}))` on `[a, b] ⊂ (0, ∞)`. -/
lemma continuousOn_Fr_deriv {r a b : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ha : 0 < a) :
    ContinuousOn
      (fun s => r * (1 - r) * psi ((1 - r) * (1 - Real.exp (-s))) (r * (1 - Real.exp (-s))))
      (Set.Icc a b) := by
  intro s hs
  have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
  have hu_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have hu_lt1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1u_pos : 0 < 1 - Real.exp (-s) := by linarith
  have hα_pos : 0 < (1 - r) * (1 - Real.exp (-s)) := by nlinarith
  have hβ_pos : 0 < r * (1 - Real.exp (-s)) := by nlinarith
  have h1α_pos : 0 < 1 - (1 - r) * (1 - Real.exp (-s)) := by nlinarith
  have h1β_pos : 0 < 1 - r * (1 - Real.exp (-s)) := by nlinarith
  have hnum_pos : 0 < (1 - (1 - r) * (1 - Real.exp (-s))) * (1 - r * (1 - Real.exp (-s))) := by positivity
  have hden_pos : 0 < ((1 - r) * (1 - Real.exp (-s))) * (r * (1 - Real.exp (-s))) := by positivity
  have hf1 : Continuous (fun x : ℝ => (1 - r) * (1 - Real.exp (-x))) :=
    continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp continuous_neg))
  have hf2 : Continuous (fun x : ℝ => r * (1 - Real.exp (-x))) :=
    continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp continuous_neg))
  unfold psi
  refine (continuousAt_const.mul ?_).continuousWithinAt
  refine ((continuousAt_const.sub hf1.continuousAt).sub hf2.continuousAt).mul ?_
  refine (((continuousAt_const.sub hf1.continuousAt).mul (continuousAt_const.sub hf2.continuousAt)).div
    (hf1.continuousAt.mul hf2.continuousAt) hden_pos.ne').log (div_pos hnum_pos hden_pos).ne'

/-- Extract a strictly increasing sequence from an unboundedly-often predicate on `ℕ`. -/
lemma exists_strictMono_of_forall_ge {P : ℕ → Prop} (h : ∀ N : ℕ, ∃ K ≥ N, P K) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ ∀ m : ℕ, P (seq m) := by
  let f : ℕ → ℕ := Nat.rec (Classical.choose (h 1)) (fun _ prev => Classical.choose (h (prev + 1)))
  refine ⟨f, strictMono_nat_of_lt_succ fun m => ?_, fun m => ?_⟩
  · have := (Classical.choose_spec (h (f m + 1))).1
    change f m + 1 ≤ f (m + 1) at this
    omega
  · cases m with
    | zero => exact (Classical.choose_spec (h 1)).2
    | succ m => exact (Classical.choose_spec (h (f m + 1))).2

set_option maxHeartbeats 2400000 in
/-- Theorem 2(a): For any sequence of `(K_m, F_m, Z_m, S_m)` PDAs with `K_m → ∞`,
`p_m → r ∈ (0, 1)`, and `p_m + q_m → 1`, the slack `B_m ≥ 1` satisfies
`liminf B_m log₂(F_m + S_m) / K_m ≥ h₂(r)`. -/
theorem theorem_asymp_converse_a
    {K F Z S : ℕ → ℕ} (P : ∀ m, PDA (K m) (F m) (Z m) (S m))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hK : Tendsto (fun m => (K m : ℝ)) atTop atTop)
    (hp : Tendsto (fun m => pdaP (F m) (Z m)) atTop (𝓝 r))
    (hpq : Tendsto (fun m => pdaP (F m) (Z m) + pdaQ (F m) (Z m) (S m)) atTop (𝓝 1)) :
    (∀ m, 1 ≤ pdaB (K m) (F m) (Z m) (S m)) ∧
    ∀ δ > 0, ∀ᶠ m in atTop,
      h2 r - δ ≤
        pdaB (K m) (F m) (Z m) (S m) * (Real.log (((F m + S m : ℕ) : ℝ)) / Real.log 2) / (K m : ℝ) := by
  classical
  have hB_ge1 : ∀ m, 1 ≤ pdaB (K m) (F m) (Z m) (S m) := fun m => (lemma_identity (P m)).2.1
  refine ⟨hB_ge1, fun δ hδ => ?_⟩
  -- Work in nats: let δ' = δ * log 2 > 0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set δ' : ℝ := δ * Real.log 2
  have hδ' : 0 < δ' := by positivity
  -- Choose 0 < a₀ < T₀ such that Fr r T₀ - Fr r a₀ ≥ hNat r - δ'/2
  have hFr_cont : Continuous (Fr r) := by
    unfold Fr
    have h1 : Continuous (fun s : ℝ => r * (1 - Real.exp (-s))) :=
      continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp continuous_neg))
    have h2 : Continuous (fun s : ℝ => (1 - r) * (1 - Real.exp (-s))) :=
      continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp continuous_neg))
    exact (continuous_const.mul (continuous_hNat.comp h1)).add
      (continuous_const.mul (continuous_hNat.comp h2))
  have hFr0 : Fr r 0 = 0 := by simp [Fr, hNat_zero]
  have hFr_zero : Tendsto (Fr r) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (Fr r) (𝓝[>] 0) (𝓝 (Fr r 0)) :=
      (hFr_cont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [hFr0] at h0
  have hFr_inf : Tendsto (Fr r) atTop (𝓝 (hNat r)) := by
    have hexp : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h1 : Tendsto (fun s : ℝ => r * (1 - Real.exp (-s))) atTop (𝓝 r) := by
      have := (tendsto_const_nhds (x := (1 : ℝ)).sub hexp).const_mul r; simpa using this
    have h2 : Tendsto (fun s : ℝ => (1 - r) * (1 - Real.exp (-s))) atTop (𝓝 (1 - r)) := by
      have := (tendsto_const_nhds (x := (1 : ℝ)).sub hexp).const_mul (1 - r); simpa using this
    have hsum := ((continuous_hNat.tendsto r).comp h1 |>.const_mul (1 - r)).add
      ((continuous_hNat.tendsto (1 - r)).comp h2 |>.const_mul r)
    have heq : (1 - r) * hNat r + r * hNat (1 - r) = hNat r := by rw [hNat_symm]; ring
    rwa [heq] at hsum
  obtain ⟨a₀, ha₀_pos, ha₀_lt⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ Fr r a₀ < δ' / 4 := by
    have hev := hFr_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ' / 4))
    rw [eventually_nhdsWithin_iff] at hev
    rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε, hball⟩
    exact ⟨ε / 2, by positivity, hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith) (Set.mem_Ioi.mpr (by positivity))⟩
  obtain ⟨T₀, hT₀_gt, hT₀_val⟩ : ∃ T₀ : ℝ, a₀ < T₀ ∧ hNat r - δ' / 4 < Fr r T₀ := by
    have hev := (hFr_inf.eventually (lt_mem_nhds (by linarith : hNat r - δ' / 4 < hNat r))).and
      (eventually_gt_atTop a₀)
    rcases hev.exists with ⟨T₀, h1, h2⟩
    exact ⟨T₀, h2, h1⟩
  have hlen : 0 < T₀ - a₀ := by linarith
  -- Uniform continuity of ψ on compact subset of Δ
  -- On [a₀, T₀], 1 - e^{-s} ∈ [1 - e^{-a₀}, 1 - e^{-T₀}] ⊂ (0, 1).
  -- Choose η > 0 small enough that (1 - e^{-T₀}) + 2η < 1, i.e., 2η < e^{-T₀},
  -- and such that for all s ∈ [a₀, T₀],
  -- r(1-r) * ψ((1-r)(1-e^{-s}) + η, r(1-e^{-s}) + η) ≥ r(1-r) * ψ((1-r)(1-e^{-s}), r(1-e^{-s})) - δ'/(4(T₀ - a₀)).
  let K_comp : Set (ℝ × ℝ) :=
    Set.Icc ((1 - r) * (1 - Real.exp (-a₀))) ((1 - r) * (1 - Real.exp (-T₀)) + Real.exp (-T₀) / 4) ×ˢ
    Set.Icc (r * (1 - Real.exp (-a₀))) (r * (1 - Real.exp (-T₀)) + Real.exp (-T₀) / 4)
  have hK_compact : IsCompact K_comp := isCompact_Icc.prod isCompact_Icc
  have hK_sub : ∀ x ∈ K_comp, 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1 := by
    intro ⟨x1, x2⟩ ⟨hx1, hx2⟩
    have ha1 : 0 < 1 - Real.exp (-a₀) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -a₀ < 0)]
    have hT1 : 0 < Real.exp (-T₀) := Real.exp_pos (-T₀)
    refine ⟨lt_of_lt_of_le (by positivity) hx1.1, lt_of_lt_of_le (by positivity) hx2.1, ?_⟩
    linarith [hx1.2, hx2.2]
  have hpsi_cont : ContinuousOn (fun x : ℝ × ℝ => psi x.1 x.2) K_comp := by
    intro x hx
    obtain ⟨hx1, hx2, hxsum⟩ := hK_sub x hx
    unfold psi
    have h1 : ContinuousAt (fun y : ℝ × ℝ => 1 - y.1 - y.2) x :=
      (continuousAt_const.sub continuousAt_fst).sub continuousAt_snd
    have hnum : ContinuousAt (fun y : ℝ × ℝ => (1 - y.1) * (1 - y.2)) x :=
      (continuousAt_const.sub continuousAt_fst).mul (continuousAt_const.sub continuousAt_snd)
    have hden : ContinuousAt (fun y : ℝ × ℝ => y.1 * y.2) x := continuousAt_fst.mul continuousAt_snd
    have hq_pos : 0 < ((1 - x.1) * (1 - x.2)) / (x.1 * x.2) := by
      have : 0 < 1 - x.1 := by linarith
      have : 0 < 1 - x.2 := by linarith
      positivity
    exact (h1.mul ((hnum.div hden (by positivity)).log hq_pos.ne')).continuousWithinAt
  have hpsi_uc := hK_compact.uniformContinuousOn_of_continuous hpsi_cont
  rw [Metric.uniformContinuousOn_iff] at hpsi_uc
  obtain ⟨η₀, hη₀_pos, hη₀_uc⟩ := hpsi_uc (δ' / (4 * (T₀ - a₀) * (r * (1 - r)))) (by
    have : 0 < 1 - r := by linarith
    positivity)
  set η : ℝ := min (Real.exp (-T₀) / 4) (η₀ / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le1 : η ≤ Real.exp (-T₀) / 4 := min_le_left _ _
  have hη_lt_η0 : η < η₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hq : Tendsto (fun m => pdaQ (F m) (Z m) (S m)) atTop (𝓝 (1 - r)) := by
    have := hpq.sub hp
    simpa [add_sub_cancel_left] using this
  have hB_div_K : Tendsto (fun m => pdaB (K m) (F m) (Z m) (S m) / (K m : ℝ)) atTop (𝓝 0) := by
    have hrew : ∀ m, 0 < (K m : ℝ) →
        pdaB (K m) (F m) (Z m) (S m) / (K m : ℝ) =
        2 / (K m : ℝ) + (1 - (pdaP (F m) (Z m) + pdaQ (F m) (Z m) (S m))) := by
      intro m hKm; unfold pdaB; field_simp [hKm.ne']; ring
    have hlim : Tendsto (fun m => 2 / (K m : ℝ) + (1 - (pdaP (F m) (Z m) + pdaQ (F m) (Z m) (S m))))
        atTop (𝓝 (0 + (1 - 1))) :=
      (tendsto_const_nhds.div_atTop hK).add (tendsto_const_nhds.sub hpq)
    rw [sub_self, add_zero] at hlim
    exact hlim.congr' (by
      filter_upwards [hK.eventually_gt_atTop 0] with m hm
      exact (hrew m hm).symm)
  have ha_lim : Tendsto (fun m => pdaA (F m) (S m)) atTop (𝓝 (1 - r)) := by
    have hrew : ∀ m, pdaA (F m) (S m) =
        pdaQ (F m) (Z m) (S m) / (pdaP (F m) (Z m) + pdaQ (F m) (Z m) (S m)) := by
      intro m
      have hFpos : (0 : ℝ) < F m := Nat.cast_pos.mpr (P m).hF
      have hSpos : (0 : ℝ) < S m := Nat.cast_pos.mpr (P m).hS
      have hFZpos : (0 : ℝ) < ((F m - Z m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt (P m).hZ)
      dsimp [pdaA, pdaP, pdaQ]; push_cast
      field_simp [hFpos.ne', hSpos.ne', hFZpos.ne', show (F m : ℝ) + (S m : ℝ) ≠ 0 by linarith]
      ring
    simp_rw [hrew]
    have hdiv := hq.div hpq one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have hb_lim : Tendsto (fun m => pdaBSide (F m) (S m)) atTop (𝓝 r) := by
    have hrew : ∀ m, pdaBSide (F m) (S m) = 1 - pdaA (F m) (S m) := by
      intro m
      have hFpos : (0 : ℝ) < F m := Nat.cast_pos.mpr (P m).hF
      have hSpos : (0 : ℝ) < S m := Nat.cast_pos.mpr (P m).hS
      dsimp [pdaA, pdaBSide]; push_cast
      field_simp [show (F m : ℝ) + (S m : ℝ) ≠ 0 by linarith]; ring
    simp_rw [hrew]
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub ha_lim
    rw [sub_sub_cancel] at hsub
    exact hsub
  have hMK_lim : Tendsto (fun m => pdaM (K m) (F m) (Z m) (S m) / (K m : ℝ)) atTop (𝓝 (r * (1 - r))) := by
    have hrew : ∀ m, pdaM (K m) (F m) (Z m) (S m) / (K m : ℝ) =
        pdaP (F m) (Z m) * pdaA (F m) (S m) := by
      intro m
      have hKpos : (0 : ℝ) < K m := Nat.cast_pos.mpr (P m).hK
      have hFpos : (0 : ℝ) < F m := Nat.cast_pos.mpr (P m).hF
      have hSpos : (0 : ℝ) < S m := Nat.cast_pos.mpr (P m).hS
      dsimp [pdaM, pdaP, pdaA]; push_cast
      field_simp [hKpos.ne', hFpos.ne', show (F m : ℝ) + (S m : ℝ) ≠ 0 by linarith]
    simp_rw [hrew]
    exact hp.mul ha_lim
  -- Concentration error / M tends to 0:
  -- err(m) / M(m) = (2 √(B/K) + √(B/M)) / (p + q) → 0
  have herr_lim : Tendsto (fun m =>
      (2 * pdaM (K m) (F m) (Z m) (S m) * Real.sqrt ((K m : ℝ) * pdaB (K m) (F m) (Z m) (S m)) +
        (K m : ℝ) * Real.sqrt (pdaM (K m) (F m) (Z m) (S m) * pdaB (K m) (F m) (Z m) (S m))) /
      ((K m : ℝ) * (pdaP (F m) (Z m) + pdaQ (F m) (Z m) (S m))) /
      pdaM (K m) (F m) (Z m) (S m)) atTop (𝓝 0) := by
    have hrew : ∀ m,
        (2 * pdaM (K m) (F m) (Z m) (S m) * Real.sqrt ((K m : ℝ) * pdaB (K m) (F m) (Z m) (S m)) +
          (K m : ℝ) * Real.sqrt (pdaM (K m) (F m) (Z m) (S m) * pdaB (K m) (F m) (Z m) (S m))) /
        ((K m : ℝ) * (pdaP (F m) (Z m) + pdaQ (F m) (Z m) (S m))) /
        pdaM (K m) (F m) (Z m) (S m) =
        (2 * Real.sqrt (pdaB (K m) (F m) (Z m) (S m) / (K m : ℝ)) +
          Real.sqrt ((pdaB (K m) (F m) (Z m) (S m) / (K m : ℝ)) /
            (pdaM (K m) (F m) (Z m) (S m) / (K m : ℝ)))) /
        (pdaP (F m) (Z m) + pdaQ (F m) (Z m) (S m)) := by
      intro m
      have hKpos : (0 : ℝ) < K m := Nat.cast_pos.mpr (P m).hK
      have hFpos : (0 : ℝ) < F m := Nat.cast_pos.mpr (P m).hF
      have hSpos : (0 : ℝ) < S m := Nat.cast_pos.mpr (P m).hS
      have hFZpos : (0 : ℝ) < ((F m - Z m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt (P m).hZ)
      have hMpos : 0 < pdaM (K m) (F m) (Z m) (S m) := by dsimp [pdaM]; push_cast; positivity
      have hBpos : 0 < pdaB (K m) (F m) (Z m) (S m) := by linarith [hB_ge1 m]
      have hpqpos : 0 < pdaP (F m) (Z m) + pdaQ (F m) (Z m) (S m) := by dsimp [pdaP, pdaQ]; positivity
      have hs1 : Real.sqrt ((K m : ℝ) * pdaB (K m) (F m) (Z m) (S m)) / (K m : ℝ) =
          Real.sqrt (pdaB (K m) (F m) (Z m) (S m) / (K m : ℝ)) := by
        have hne : Real.sqrt (K m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
        calc Real.sqrt ((K m : ℝ) * pdaB (K m) (F m) (Z m) (S m)) / (K m : ℝ)
            = (Real.sqrt (K m : ℝ) * Real.sqrt (pdaB (K m) (F m) (Z m) (S m))) /
                (Real.sqrt (K m : ℝ) * Real.sqrt (K m : ℝ)) := by
              rw [Real.sqrt_mul hKpos.le, Real.mul_self_sqrt hKpos.le]
          _ = Real.sqrt (pdaB (K m) (F m) (Z m) (S m)) / Real.sqrt (K m : ℝ) :=
              mul_div_mul_left _ _ hne
          _ = Real.sqrt (pdaB (K m) (F m) (Z m) (S m) / (K m : ℝ)) :=
              (Real.sqrt_div hBpos.le _).symm
      have hs2 : Real.sqrt (pdaM (K m) (F m) (Z m) (S m) * pdaB (K m) (F m) (Z m) (S m)) /
          pdaM (K m) (F m) (Z m) (S m) =
          Real.sqrt ((pdaB (K m) (F m) (Z m) (S m) / (K m : ℝ)) /
            (pdaM (K m) (F m) (Z m) (S m) / (K m : ℝ))) := by
        have hfrac : (pdaB (K m) (F m) (Z m) (S m) / (K m : ℝ)) /
            (pdaM (K m) (F m) (Z m) (S m) / (K m : ℝ)) =
            pdaB (K m) (F m) (Z m) (S m) / pdaM (K m) (F m) (Z m) (S m) := by
          field_simp [hKpos.ne']
        have hne : Real.sqrt (pdaM (K m) (F m) (Z m) (S m)) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
        rw [hfrac]
        calc Real.sqrt (pdaM (K m) (F m) (Z m) (S m) * pdaB (K m) (F m) (Z m) (S m)) /
              pdaM (K m) (F m) (Z m) (S m)
            = (Real.sqrt (pdaM (K m) (F m) (Z m) (S m)) * Real.sqrt (pdaB (K m) (F m) (Z m) (S m))) /
                (Real.sqrt (pdaM (K m) (F m) (Z m) (S m)) * Real.sqrt (pdaM (K m) (F m) (Z m) (S m))) := by
              rw [Real.sqrt_mul hMpos.le, Real.mul_self_sqrt hMpos.le]
          _ = Real.sqrt (pdaB (K m) (F m) (Z m) (S m)) / Real.sqrt (pdaM (K m) (F m) (Z m) (S m)) :=
              mul_div_mul_left _ _ hne
          _ = Real.sqrt (pdaB (K m) (F m) (Z m) (S m) / pdaM (K m) (F m) (Z m) (S m)) :=
              (Real.sqrt_div hBpos.le _).symm
      have h1 : 2 * Real.sqrt (pdaB (K m) (F m) (Z m) (S m) / (K m : ℝ)) * (K m : ℝ) =
          2 * Real.sqrt ((K m : ℝ) * pdaB (K m) (F m) (Z m) (S m)) := by
        rw [← hs1]; field_simp [hKpos.ne']
      have h2 : Real.sqrt ((pdaB (K m) (F m) (Z m) (S m) / (K m : ℝ)) /
          (pdaM (K m) (F m) (Z m) (S m) / (K m : ℝ))) * pdaM (K m) (F m) (Z m) (S m) =
          Real.sqrt (pdaM (K m) (F m) (Z m) (S m) * pdaB (K m) (F m) (Z m) (S m)) := by
        rw [← hs2]; field_simp [hMpos.ne']
      calc (2 * pdaM (K m) (F m) (Z m) (S m) * Real.sqrt ((K m : ℝ) * pdaB (K m) (F m) (Z m) (S m)) +
            (K m : ℝ) * Real.sqrt (pdaM (K m) (F m) (Z m) (S m) * pdaB (K m) (F m) (Z m) (S m))) /
          ((K m : ℝ) * (pdaP (F m) (Z m) + pdaQ (F m) (Z m) (S m))) /
          pdaM (K m) (F m) (Z m) (S m)
          = (2 * (Real.sqrt ((K m : ℝ) * pdaB (K m) (F m) (Z m) (S m)) / (K m : ℝ)) +
            Real.sqrt (pdaM (K m) (F m) (Z m) (S m) * pdaB (K m) (F m) (Z m) (S m)) /
            pdaM (K m) (F m) (Z m) (S m)) / (pdaP (F m) (Z m) + pdaQ (F m) (Z m) (S m)) := by
            field_simp [hKpos.ne', hMpos.ne', hpqpos.ne']
        _ = _ := by rw [hs1, hs2]
    simp_rw [hrew]
    have h1 : Tendsto (fun m => 2 * Real.sqrt (pdaB (K m) (F m) (Z m) (S m) / (K m : ℝ))) atTop (𝓝 0) := by
      have hc : Tendsto (fun m => Real.sqrt (pdaB (K m) (F m) (Z m) (S m) / (K m : ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hB_div_K
      rw [Real.sqrt_zero] at hc
      simpa using hc.const_mul 2
    have h2 : Tendsto (fun m => Real.sqrt ((pdaB (K m) (F m) (Z m) (S m) / (K m : ℝ)) /
        (pdaM (K m) (F m) (Z m) (S m) / (K m : ℝ)))) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun m => (pdaB (K m) (F m) (Z m) (S m) / (K m : ℝ)) /
          (pdaM (K m) (F m) (Z m) (S m) / (K m : ℝ))) atTop (𝓝 (0 / (r * (1 - r)))) :=
        hB_div_K.div hMK_lim (by
          have : 0 < 1 - r := by linarith
          positivity)
      rw [zero_div] at hdiv
      have hc : Tendsto (fun m => Real.sqrt ((pdaB (K m) (F m) (Z m) (S m) / (K m : ℝ)) /
          (pdaM (K m) (F m) (Z m) (S m) / (K m : ℝ)))) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hdiv
      rwa [Real.sqrt_zero] at hc
    have hsum := (h1.add h2).div hpq one_ne_zero
    rw [add_zero, zero_div] at hsum
    exact hsum
  have h_unif_exp : ∀ᶠ m in atTop,
      let pq := pdaP (F m) (Z m) + pdaQ (F m) (Z m) (S m)
      ∀ s ∈ Set.Icc a₀ T₀, (1 - Real.exp (-pq * s)) / pq ≤ (1 - Real.exp (-s)) + η / 3 := by
    have hT0_pos : 0 < 1 + T₀ := by linarith
    have h1 : ∀ᶠ m in atTop,
        let pq := pdaP (F m) (Z m) + pdaQ (F m) (Z m) (S m)
        (1 / 2 : ℝ) < pq ∧ |pq - 1| < min (1 / 2) (η / (6 * (1 + T₀))) := by
      refine (hpq.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and ?_
      have hdist := Metric.tendsto_atTop.mp hpq (min (1 / 2) (η / (6 * (1 + T₀))))
        (lt_min (by norm_num) (by positivity))
      rcases hdist with ⟨N, hN⟩
      exact Filter.eventually_atTop.mpr ⟨N, fun m hm => by simpa [Real.dist_eq] using hN m hm⟩
    filter_upwards [h1] with m ⟨hpq_half, hpq_close⟩
    dsimp only
    intro s hs
    set pq := pdaP (F m) (Z m) + pdaQ (F m) (Z m) (S m)
    have hclose : |pq - 1| < η / (6 * (1 + T₀)) := lt_of_lt_of_le hpq_close (min_le_right _ _)
    have hs_pos : 0 < s := lt_of_lt_of_le ha₀_pos hs.1
    have hs_le : s ≤ T₀ := hs.2
    have hexp_diff : |Real.exp (-pq * s) - Real.exp (-s)| ≤ |pq - 1| * s := by
      have hlip := lemma_app_finite_a (lam := pq) (t := s) (K := 1) (by linarith) hs_pos zero_lt_one
      have h1 : -s * pq = -pq * s := by ring
      have h2 : -s * 1 = -s := by ring
      rw [h1, h2] at hlip
      exact le_trans hlip (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _))
    have hfrac_diff : (1 - Real.exp (-pq * s)) / pq - (1 - Real.exp (-s)) =
        ((1 - pq) * (1 - Real.exp (-s)) + (Real.exp (-s) - Real.exp (-pq * s))) / pq := by
      field_simp [show pq ≠ 0 by linarith]; ring
    have h1mu_le : 1 - Real.exp (-s) ≤ 1 := by linarith [Real.exp_pos (-s)]
    have h1mu_nn : 0 ≤ 1 - Real.exp (-s) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -s ≤ 0)]
    have hnum_le : (1 - pq) * (1 - Real.exp (-s)) + (Real.exp (-s) - Real.exp (-pq * s)) ≤
        |pq - 1| * (1 + T₀) := by
      have ha : (1 - pq) * (1 - Real.exp (-s)) ≤ |pq - 1| * 1 := by
        have : 1 - pq ≤ |pq - 1| := by linarith [neg_le_abs (pq - 1)]
        nlinarith [abs_nonneg (pq - 1)]
      have hb : Real.exp (-s) - Real.exp (-pq * s) ≤ |pq - 1| * T₀ := by
        have : Real.exp (-s) - Real.exp (-pq * s) ≤ |Real.exp (-pq * s) - Real.exp (-s)| := by
          linarith [neg_le_abs (Real.exp (-pq * s) - Real.exp (-s))]
        nlinarith [abs_nonneg (pq - 1)]
      linarith
    have hdiv_le : ((1 - pq) * (1 - Real.exp (-s)) + (Real.exp (-s) - Real.exp (-pq * s))) / pq ≤ η / 3 := by
      calc _ ≤ (|pq - 1| * (1 + T₀)) / pq := div_le_div_of_nonneg_right hnum_le (by linarith)
        _ ≤ (|pq - 1| * (1 + T₀)) / (1 / 2) :=
            div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hT0_pos.le) (by norm_num) hpq_half.le
        _ = 2 * (|pq - 1| * (1 + T₀)) := by ring
        _ ≤ η / 3 := by
            have : |pq - 1| * (6 * (1 + T₀)) < η := (lt_div_iff₀ (by positivity)).mp hclose
            linarith
    linarith
  have hM_ratio_close : ∀ᶠ m in atTop,
      |pdaM (K m) (F m) (Z m) (S m) / (K m : ℝ) - r * (1 - r)| <
        δ' / (4 * (1 + hNat r)) * (r * (1 - r)) := by
    have h1mr : 0 < 1 - r := by linarith
    have hhn : 0 ≤ hNat r := by
      unfold hNat
      have h1 : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1.le
      have h2 : Real.log (1 - r) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      nlinarith
    have hdist := Metric.tendsto_atTop.mp hMK_lim
      (δ' / (4 * (1 + hNat r)) * (r * (1 - r))) (by positivity)
    rcases hdist with ⟨N, hN⟩
    exact Filter.eventually_atTop.mpr ⟨N, fun m hm => by simpa [Real.dist_eq] using hN m hm⟩
  have ha_close : ∀ᶠ m in atTop, |pdaA (F m) (S m) - (1 - r)| < η / 3 := by
    rcases Metric.tendsto_atTop.mp ha_lim (η / 3) (by positivity) with ⟨N, hN⟩
    exact Filter.eventually_atTop.mpr ⟨N, fun m hm => by have := hN m hm; rwa [Real.dist_eq] at this⟩
  have hb_close : ∀ᶠ m in atTop, |pdaBSide (F m) (S m) - r| < η / 3 := by
    rcases Metric.tendsto_atTop.mp hb_lim (η / 3) (by positivity) with ⟨N, hN⟩
    exact Filter.eventually_atTop.mpr ⟨N, fun m hm => by have := hN m hm; rwa [Real.dist_eq] at this⟩
  have herr_small : ∀ᶠ m in atTop,
      (2 * pdaM (K m) (F m) (Z m) (S m) * Real.sqrt ((K m : ℝ) * pdaB (K m) (F m) (Z m) (S m)) +
        (K m : ℝ) * Real.sqrt (pdaM (K m) (F m) (Z m) (S m) * pdaB (K m) (F m) (Z m) (S m))) /
      ((K m : ℝ) * (pdaP (F m) (Z m) + pdaQ (F m) (Z m) (S m))) /
      pdaM (K m) (F m) (Z m) (S m) < η / 3 :=
    herr_lim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h_unif_exp, hM_ratio_close, ha_close, hb_close, herr_small] with
      m hunif hMclose haclose hbclose herr
  -- Now work at this fixed m!
  set Hm := (P m).toBipartiteRSGraph.toBipartiteInducedMatchingGraph
  set Bm := pdaB (K m) (F m) (Z m) (S m)
  set Mm := pdaM (K m) (F m) (Z m) (S m)
  set am := pdaA (F m) (S m)
  set bm := pdaBSide (F m) (S m)
  set pqm := pdaP (F m) (Z m) + pdaQ (F m) (Z m) (S m)
  haveI : Nonempty (Fin (F m)) := ⟨⟨0, (P m).hF⟩⟩
  haveI : Nonempty (Fin (S m)) := ⟨⟨0, (P m).hS⟩⟩
  have hBm_pos : 0 < Bm := by linarith [hB_ge1 m]
  have hKm_pos : (0 : ℝ) < K m := Nat.cast_pos.mpr (P m).hK
  have hMm_pos : 0 < Mm := by
    dsimp [Mm, pdaM]; have := Nat.sub_pos_of_lt (P m).hZ; have := (P m).hF; push_cast; positivity
  have hHm_ne : Hm.edgeSet.Nonempty := by
    rw [← Finset.card_pos, Hm.card_edgeSet]
    have hcard : ∑ i : Fin (K m), (Hm.matchings i).card = K m * (F m - Z m) := by
      simp [Hm, (P m).toBipartiteRSGraph.card_eq]
    rw [hcard]
    exact Nat.mul_pos (P m).hK (Nat.sub_pos_of_lt (P m).hZ)
  have hMm_eq : Mm = (Hm.edgeSet.card : ℝ) / (Fintype.card (Fin (F m) ⊕ Fin (S m)) : ℝ) := by
    rw [Hm.card_edgeSet]
    have hcard : ∑ i : Fin (K m), (Hm.matchings i).card = K m * (F m - Z m) := by
      simp [Hm, (P m).toBipartiteRSGraph.card_eq]
    rw [hcard]; dsimp [Mm, pdaM]; simp
  -- Step 1: Pointwise lower bound on (1 / (K m)) * deriv (condEntropy) (s / Bm) for s ∈ [a₀, T₀]
  have hpt_lb : ∀ s ∈ Set.Icc a₀ T₀,
      (Mm / (K m : ℝ)) * psi ((1 - r) * (1 - Real.exp (-s))) (r * (1 - Real.exp (-s))) -
        (Mm / (K m : ℝ)) * (δ' / (4 * (T₀ - a₀) * (r * (1 - r)))) ≤
      deriv (condEntropy Hm.toSimpleGraph) (s / Bm) / (K m : ℝ) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le ha₀_pos hs.1
    have ht_pos : 0 < s / Bm := div_pos hs_pos hBm_pos
    obtain ⟨hU_ub, hAC_ub⟩ := lemma_mismatch (P m) ht_pos.le
    obtain ⟨hA_pos, hC_pos, hMA_pos, hMC_pos⟩ := lemma_app_pos Hm hHm_ne ht_pos
    rw [← hMm_eq] at hMA_pos hMC_pos
    have hderiv_ge := condEntropy_deriv_ge_psi Hm hHm_ne ht_pos
    rw [← hMm_eq] at hderiv_ge
    -- Bound U(s/Bm) / Mm ≤ (1 - e^{-s}) + η/3
    have hU_div : mismatchU Hm (s / Bm) / Mm ≤ (1 - Real.exp (-s)) + η / 3 := by
      have h1 : mismatchU Hm (s / Bm) / Mm ≤ (1 - Real.exp (-pqm * s)) / pqm := by
        rw [div_le_iff₀ hMm_pos]
        have heq : -(s / Bm) * pqm * Bm = -pqm * s := by field_simp [hBm_pos.ne']
        rw [heq] at hU_ub
        have hrhs : (1 - Real.exp (-pqm * s)) / pqm * Mm = Mm / pqm * (1 - Real.exp (-pqm * s)) := by ring
        linarith
      exact le_trans h1 (hunif s hs)
    have hU_nn : 0 ≤ mismatchU Hm (s / Bm) := by
      unfold mismatchU
      refine Finset.sum_nonneg fun i _ => ?_
      have hsub : uInner (spinZ Hm i) (spinZ Hm i - heatKernel Hm.toSimpleGraph (s / Bm) *ᵥ spinZ Hm i) =
          uInner (spinZ Hm i) (spinZ Hm i) -
          uInner (spinZ Hm i) (heatKernel Hm.toSimpleGraph (s / Bm) *ᵥ spinZ Hm i) := by
        rw [uInner_comm, uInner_sub_left, uInner_comm (heatKernel Hm.toSimpleGraph (s / Bm) *ᵥ spinZ Hm i)]
      rw [hsub, uInner_spectral Hm.toSimpleGraph, uInner_heatKernel_spectral Hm.toSimpleGraph,
        ← mul_sub, ← Finset.sum_sub_distrib]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
      have hlam := lapEigenval_nonneg Hm.toSimpleGraph j
      have hexp : Real.exp (-(s / Bm) * lapEigenval Hm.toSimpleGraph j) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith [sq_nonneg (∑ v : Fin (F m) ⊕ Fin (S m), spinZ Hm i v * lapEigenvec Hm.toSimpleGraph j v)]
    have hU_le1 : mismatchU Hm (s / Bm) / Mm ≤ 1 + η / 3 := by
      linarith [Real.exp_pos (-s)]
    have hFS_pos : (0 : ℝ) < (F m : ℝ) + (S m : ℝ) := by
      have := (P m).hF; have := (P m).hS; positivity
    have ham_le1 : am ≤ 1 := by
      dsimp [am, pdaA]; push_cast; rw [div_le_one hFS_pos]; linarith [Nat.cast_nonneg (α := ℝ) (S m)]
    have hbm_le1 : bm ≤ 1 := by
      dsimp [bm, pdaBSide]; push_cast; rw [div_le_one hFS_pos]; linarith [Nat.cast_nonneg (α := ℝ) (F m)]
    -- Bound A / Mm ≤ (1 - r)(1 - e^{-s}) + η and C / Mm ≤ r(1 - e^{-s}) + η
    have hA_ub : mismatchA Hm (s / Bm) / Mm ≤ (1 - r) * (1 - Real.exp (-s)) + η := by
      have h1 : |mismatchA Hm (s / Bm) - am * mismatchU Hm (s / Bm)| / Mm < η / 3 := by
        have hle := le_trans (le_max_left _ _) hAC_ub
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right hle hMm_pos.le) herr
      have h2 : mismatchA Hm (s / Bm) / Mm - am * (mismatchU Hm (s / Bm) / Mm) < η / 3 := by
        have : mismatchA Hm (s / Bm) - am * mismatchU Hm (s / Bm) ≤
            |mismatchA Hm (s / Bm) - am * mismatchU Hm (s / Bm)| := le_abs_self _
        have := div_le_div_of_nonneg_right this hMm_pos.le
        rw [sub_div, mul_div_assoc] at this
        linarith
      have h3 : am * (mismatchU Hm (s / Bm) / Mm) ≤ (1 - r) * (1 - Real.exp (-s)) + 2 * η / 3 := by
        have ham_nn : 0 ≤ am := by dsimp [am, pdaA]; positivity
        have h1m_nn : 0 ≤ 1 - Real.exp (-s) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -s ≤ 0)]
        have h1m_le : 1 - Real.exp (-s) ≤ 1 := by linarith [Real.exp_pos (-s)]
        have ha_diff : am - (1 - r) < η / 3 := by linarith [(abs_lt.mp haclose).2]
        nlinarith
      linarith
    have hC_ub : mismatchC Hm (s / Bm) / Mm ≤ r * (1 - Real.exp (-s)) + η := by
      have h1 : |mismatchC Hm (s / Bm) - bm * mismatchU Hm (s / Bm)| / Mm < η / 3 := by
        have hle := le_trans (le_max_right _ _) hAC_ub
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right hle hMm_pos.le) herr
      have h2 : mismatchC Hm (s / Bm) / Mm - bm * (mismatchU Hm (s / Bm) / Mm) < η / 3 := by
        have : mismatchC Hm (s / Bm) - bm * mismatchU Hm (s / Bm) ≤
            |mismatchC Hm (s / Bm) - bm * mismatchU Hm (s / Bm)| := le_abs_self _
        have := div_le_div_of_nonneg_right this hMm_pos.le
        rw [sub_div, mul_div_assoc] at this
        linarith
      have h3 : bm * (mismatchU Hm (s / Bm) / Mm) ≤ r * (1 - Real.exp (-s)) + 2 * η / 3 := by
        have hbm_nn : 0 ≤ bm := by dsimp [bm, pdaBSide]; positivity
        have h1m_nn : 0 ≤ 1 - Real.exp (-s) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -s ≤ 0)]
        have h1m_le : 1 - Real.exp (-s) ≤ 1 := by linarith [Real.exp_pos (-s)]
        have hb_diff : bm - r < η / 3 := by linarith [(abs_lt.mp hbclose).2]
        nlinarith
      linarith
    -- Apply monotonicity of ψ and uniform continuity on K_comp
    have hsum_lt1 : ((1 - r) * (1 - Real.exp (-s)) + η) + (r * (1 - Real.exp (-s)) + η) < 1 := by
      have : Real.exp (-T₀) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith [hs.2])
      linarith [Real.exp_pos (-T₀)]
    have hpsi_mono :
        psi ((1 - r) * (1 - Real.exp (-s)) + η) (r * (1 - Real.exp (-s)) + η) ≤
        psi (mismatchA Hm (s / Bm) / Mm) (mismatchC Hm (s / Bm) / Mm) :=
      psi_anti (div_pos hA_pos hMm_pos) (div_pos hC_pos hMm_pos) hA_ub hC_ub hsum_lt1
    have hpt1_mem : ((1 - r) * (1 - Real.exp (-s)), r * (1 - Real.exp (-s))) ∈ K_comp := by
      have hlo : 1 - Real.exp (-a₀) ≤ 1 - Real.exp (-s) := by linarith [Real.exp_le_exp.mpr (by linarith [hs.1] : -s ≤ -a₀)]
      have hhi : 1 - Real.exp (-s) ≤ 1 - Real.exp (-T₀) := by linarith [Real.exp_le_exp.mpr (by linarith [hs.2] : -T₀ ≤ -s)]
      exact ⟨⟨by nlinarith, by nlinarith [Real.exp_pos (-T₀)]⟩, ⟨by nlinarith, by nlinarith [Real.exp_pos (-T₀)]⟩⟩
    have hpt2_mem : ((1 - r) * (1 - Real.exp (-s)) + η, r * (1 - Real.exp (-s)) + η) ∈ K_comp := by
      have hlo : 1 - Real.exp (-a₀) ≤ 1 - Real.exp (-s) := by linarith [Real.exp_le_exp.mpr (by linarith [hs.1] : -s ≤ -a₀)]
      have hhi : 1 - Real.exp (-s) ≤ 1 - Real.exp (-T₀) := by linarith [Real.exp_le_exp.mpr (by linarith [hs.2] : -T₀ ≤ -s)]
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    have hdist_pts : dist ((1 - r) * (1 - Real.exp (-s)) + η, r * (1 - Real.exp (-s)) + η)
        ((1 - r) * (1 - Real.exp (-s)), r * (1 - Real.exp (-s))) < η₀ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp [abs_of_pos hη_pos, hη_lt_η0]
    have hpsi_close := hη₀_uc _ hpt2_mem _ hpt1_mem hdist_pts
    rw [Real.dist_eq] at hpsi_close
    have hpsi_lb : psi ((1 - r) * (1 - Real.exp (-s))) (r * (1 - Real.exp (-s))) -
        δ' / (4 * (T₀ - a₀) * (r * (1 - r))) ≤
        psi (mismatchA Hm (s / Bm) / Mm) (mismatchC Hm (s / Bm) / Mm) := by
      linarith [(abs_lt.mp hpsi_close).1, hpsi_mono]
    have h1 := mul_le_mul_of_nonneg_left hpsi_lb (div_nonneg hMm_pos.le hKm_pos.le)
    have h2 : (Mm / (K m : ℝ)) * psi (mismatchA Hm (s / Bm) / Mm) (mismatchC Hm (s / Bm) / Mm) ≤
        deriv (condEntropy Hm.toSimpleGraph) (s / Bm) / (K m : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hderiv_ge hKm_pos.le
    linarith
  -- Step 2: Integrate over [a₀, T₀] using FTC for H(s/Bm) and Fr(s)
  obtain ⟨hH_cont, hFTC_H⟩ := condEntropy_bipartite_ftc_div Hm (d := (K m : ℝ)) ha₀_pos hT₀_gt.le hBm_pos
  -- FTC for Fr r on [a₀, T₀]
  have hFr_deriv_cont : ContinuousOn
      (fun s => r * (1 - r) * psi ((1 - r) * (1 - Real.exp (-s))) (r * (1 - Real.exp (-s))))
      (Set.uIcc a₀ T₀) := by
    rw [Set.uIcc_of_le hT₀_gt.le]
    exact continuousOn_Fr_deriv hr0 hr1 ha₀_pos
  have hFTC_Fr := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hasDerivAt_Fr hr0 hr1 (lt_of_lt_of_le ha₀_pos ((Set.uIcc_of_le hT₀_gt.le ▸ hs).1)))
    hFr_deriv_cont.intervalIntegrable
  -- Compare integrals on [a₀, T₀]
  have hInt_le :
      ∫ s in a₀..T₀, ((Mm / (K m : ℝ)) / (r * (1 - r)) *
          (r * (1 - r) * psi ((1 - r) * (1 - Real.exp (-s))) (r * (1 - Real.exp (-s)))) -
          (Mm / (K m : ℝ)) * (δ' / (4 * (T₀ - a₀) * (r * (1 - r))))) ≤
      ∫ s in a₀..T₀, deriv (condEntropy Hm.toSimpleGraph) (s / Bm) / (K m : ℝ) := by
    apply intervalIntegral.integral_mono_on hT₀_gt.le
    · exact (hFr_deriv_cont.intervalIntegrable.const_mul _).sub intervalIntegrable_const
    · have hBm_int : IntervalIntegrable
          (fun s => Bm * (deriv (condEntropy Hm.toSimpleGraph) (s / Bm) / (K m : ℝ) / Bm))
          volume a₀ T₀ :=
        hH_cont.intervalIntegrable.const_mul Bm
      have hBm_eq : (fun s => Bm * (deriv (condEntropy Hm.toSimpleGraph) (s / Bm) / (K m : ℝ) / Bm)) =
          (fun s => deriv (condEntropy Hm.toSimpleGraph) (s / Bm) / (K m : ℝ)) := by
        ext s; field_simp [hBm_pos.ne']
      rwa [hBm_eq] at hBm_int
    · intro s hs
      have hsimp : (Mm / (K m : ℝ)) / (r * (1 - r)) *
          (r * (1 - r) * psi ((1 - r) * (1 - Real.exp (-s))) (r * (1 - Real.exp (-s)))) =
          (Mm / (K m : ℝ)) * psi ((1 - r) * (1 - Real.exp (-s))) (r * (1 - Real.exp (-s))) := by
        field_simp [show r * (1 - r) ≠ 0 by positivity]
      rw [hsimp]
      exact hpt_lb s hs
  -- Evaluate both sides
  have hLHS_eval :
      ∫ s in a₀..T₀, ((Mm / (K m : ℝ)) / (r * (1 - r)) *
          (r * (1 - r) * psi ((1 - r) * (1 - Real.exp (-s))) (r * (1 - Real.exp (-s)))) -
          (Mm / (K m : ℝ)) * (δ' / (4 * (T₀ - a₀) * (r * (1 - r))))) =
      ((Mm / (K m : ℝ)) / (r * (1 - r))) * (Fr r T₀ - Fr r a₀ - δ' / 4) := by
    rw [intervalIntegral.integral_sub (hFr_deriv_cont.intervalIntegrable.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hFTC_Fr, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hlen.ne', show r * (1 - r) ≠ 0 by positivity]
  let Hscaled : ℝ → ℝ := fun s => condEntropy Hm.toSimpleGraph (s / Bm) / (K m : ℝ)
  have hRHS_eval :
      ∫ s in a₀..T₀, deriv (condEntropy Hm.toSimpleGraph) (s / Bm) / (K m : ℝ) =
      Bm * (Hscaled T₀ - Hscaled a₀) := by
    have h1 : (fun s => deriv (condEntropy Hm.toSimpleGraph) (s / Bm) / (K m : ℝ)) =
        fun s => Bm * (deriv (condEntropy Hm.toSimpleGraph) (s / Bm) / (K m : ℝ) / Bm) := by
      ext s; field_simp [hBm_pos.ne']
    rw [h1, intervalIntegral.integral_const_mul, hFTC_H]
  -- Bound Hscaled T₀ - Hscaled a₀ ≤ log(F + S) / K
  have hH_ub : Hscaled T₀ - Hscaled a₀ ≤ Real.log (((F m + S m : ℕ) : ℝ)) / (K m : ℝ) := by
    have hHT : condEntropy Hm.toSimpleGraph (T₀ / Bm) ≤ Real.log (((F m + S m : ℕ) : ℝ)) := by
      have := condEntropy_le_log_card Hm.toSimpleGraph (div_pos (lt_trans ha₀_pos hT₀_gt) hBm_pos).le
      simpa using this
    have hHa : 0 ≤ condEntropy Hm.toSimpleGraph (a₀ / Bm) := by
      unfold condEntropy
      have hterm : ∀ w v : Fin (F m) ⊕ Fin (S m),
          heatKernel Hm.toSimpleGraph (a₀ / Bm) w v * Real.log (heatKernel Hm.toSimpleGraph (a₀ / Bm) w v) ≤ 0 := by
        intro w v
        have hnn := heatKernel_nonneg Hm.toSimpleGraph (div_pos ha₀_pos hBm_pos).le w v
        have hle1 : heatKernel Hm.toSimpleGraph (a₀ / Bm) w v ≤ 1 := by
          have := Finset.single_le_sum (f := fun u => heatKernel Hm.toSimpleGraph (a₀ / Bm) w u)
            (fun u _ => heatKernel_nonneg Hm.toSimpleGraph (div_pos ha₀_pos hBm_pos).le w u) (Finset.mem_univ v)
          rwa [heatKernel_row_sum] at this
        exact mul_nonpos_of_nonneg_of_nonpos hnn (Real.log_nonpos hnn hle1)
      have hsum : ∑ w, ∑ v, heatKernel Hm.toSimpleGraph (a₀ / Bm) w v *
          Real.log (heatKernel Hm.toSimpleGraph (a₀ / Bm) w v) ≤ 0 :=
        Finset.sum_nonpos fun w _ => Finset.sum_nonpos fun v _ => hterm w v
      have hinv : (0 : ℝ) ≤ 1 / (Fintype.card (Fin (F m) ⊕ Fin (S m)) : ℝ) := by positivity
      rw [neg_mul, neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos hinv hsum
    dsimp [Hscaled]
    have := div_le_div_of_nonneg_right (by linarith : condEntropy Hm.toSimpleGraph (T₀ / Bm) -
        condEntropy Hm.toSimpleGraph (a₀ / Bm) ≤ Real.log (((F m + S m : ℕ) : ℝ))) hKm_pos.le
    linarith [sub_div (condEntropy Hm.toSimpleGraph (T₀ / Bm)) (condEntropy Hm.toSimpleGraph (a₀ / Bm)) (K m : ℝ)]
  -- Combine: Bm * log(F+S) / K ≥ (Mm/Km)/(r(1-r)) * (hNat r - 3δ'/4) ≥ hNat r - δ'
  have hcomb : ((Mm / (K m : ℝ)) / (r * (1 - r))) * (hNat r - 3 * δ' / 4) ≤
      Bm * (Real.log (((F m + S m : ℕ) : ℝ)) / (K m : ℝ)) := by
    have h1 : ((Mm / (K m : ℝ)) / (r * (1 - r))) * (hNat r - 3 * δ' / 4) ≤
        ((Mm / (K m : ℝ)) / (r * (1 - r))) * (Fr r T₀ - Fr r a₀ - δ' / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : Bm * (Hscaled T₀ - Hscaled a₀) ≤ Bm * (Real.log (((F m + S m : ℕ) : ℝ)) / (K m : ℝ)) :=
      mul_le_mul_of_nonneg_left hH_ub hBm_pos.le
    linarith
  have hratio_ge : 1 - δ' / (4 * (1 + hNat r)) ≤ (Mm / (K m : ℝ)) / (r * (1 - r)) := by
    have h1 := (abs_lt.mp hMclose).1
    rw [le_div_iff₀ (by positivity : 0 < r * (1 - r))]
    linarith
  have hhn_nn : 0 ≤ hNat r := by
    unfold hNat
    have h1 : r * Real.log r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0.le (Real.log_nonpos hr0.le hr1.le)
    have h2 : (1 - r) * Real.log (1 - r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
    linarith
  have hnats_lb : hNat r - δ' ≤ Bm * (Real.log (((F m + S m : ℕ) : ℝ)) / (K m : ℝ)) := by
    by_cases hpos : 0 ≤ hNat r - 3 * δ' / 4
    · have h1 : (1 - δ' / (4 * (1 + hNat r))) * (hNat r - 3 * δ' / 4) ≤
          ((Mm / (K m : ℝ)) / (r * (1 - r))) * (hNat r - 3 * δ' / 4) :=
        mul_le_mul_of_nonneg_right hratio_ge hpos
      have h2 : (δ' / (4 * (1 + hNat r))) * (hNat r - 3 * δ' / 4) ≤ δ' / 4 := by
        have hlt : hNat r - 3 * δ' / 4 ≤ 1 + hNat r := by linarith
        calc (δ' / (4 * (1 + hNat r))) * (hNat r - 3 * δ' / 4)
            ≤ (δ' / (4 * (1 + hNat r))) * (1 + hNat r) := mul_le_mul_of_nonneg_left hlt (by positivity)
          _ = δ' / 4 := by field_simp [show (1 : ℝ) + hNat r ≠ 0 by linarith]
      linarith
    · have hFS_ge1 : (1 : ℝ) ≤ ((F m + S m : ℕ) : ℝ) := by
        have := (P m).hF; exact_mod_cast (by omega : 1 ≤ F m + S m)
      have hlog_nn : 0 ≤ Real.log (((F m + S m : ℕ) : ℝ)) := Real.log_nonneg hFS_ge1
      have hrhs_nn : 0 ≤ Bm * (Real.log (((F m + S m : ℕ) : ℝ)) / (K m : ℝ)) := by positivity
      linarith
  -- Divide by log 2
  have hdiv := div_le_div_of_nonneg_right hnats_lb hlog2.le
  unfold h2
  have hl : (hNat r - δ') / Real.log 2 = hNat r / Real.log 2 - δ := by
    dsimp [δ']; field_simp [hlog2.ne']
  have hr : Bm * (Real.log (((F m + S m : ℕ) : ℝ)) / (K m : ℝ)) / Real.log 2 =
      Bm * (Real.log (((F m + S m : ℕ) : ℝ)) / Real.log 2) / (K m : ℝ) := by ring
  linarith

/-- Theorem 2(b), infeasibility: For fixed `c < c₀(γ)`, `F*_{γ, c}(K) = ∞` for all
`K > c / (γ (c₀(γ) - c))`. -/
theorem theorem_asymp_converse_b_infeasible {γ c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc0 : 0 < c) (hc : c < c0 γ) {K : ℕ} (hK : c / (γ * (c0 γ - c)) < (K : ℝ)) :
    FStar γ c K = ⊤ := by
  apply FStar_eq_top_of_not_exists
  intro F ⟨_, Z, S, ⟨P⟩, hZF, hSF⟩
  classical
  have hpq := (lemma_identity P).2.2.1
  have hFpos : (0 : ℝ) < F := Nat.cast_pos.mpr P.hF
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr P.hS
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr P.hK
  have hp_ge : 1 - γ ≤ pdaP F Z := by
    dsimp [pdaP]; rw [Nat.cast_sub P.hZ.le, sub_div, div_self hFpos.ne']; linarith
  have hq_ge : (1 - γ) / c ≤ pdaQ F Z S := by
    have hq_eq : pdaQ F Z S = pdaP F Z / ((S : ℝ) / F) := by
      dsimp [pdaP, pdaQ]; field_simp [hFpos.ne', hSpos.ne']
    rw [hq_eq]
    calc (1 - γ) / c ≤ pdaP F Z / c := div_le_div_of_nonneg_right hp_ge hc0.le
      _ ≤ pdaP F Z / ((S : ℝ) / F) :=
        div_le_div_of_nonneg_left (by linarith) (div_pos hSpos hFpos) hSF
  have hsum_ge : 1 + γ * (c0 γ - c) / c ≤ pdaP F Z + pdaQ F Z S := by
    have hEq : (1 - γ) + (1 - γ) / c = 1 + γ * (c0 γ - c) / c := by
      unfold c0; field_simp [hγ0.ne', hc0.ne']; ring
    linarith
  have h1K : 1 / (K : ℝ) < γ * (c0 γ - c) / c := by
    rw [div_lt_div_iff₀ hKpos hc0]
    have h1 := (div_lt_iff₀ (mul_pos hγ0 (by linarith : 0 < c0 γ - c))).mp hK
    linarith
  linarith

/-- Theorem 2(b), boundary tradeoff (`eq:boundary-tradeoff`): For any `γ ∈ (0, 1)` and
nonnegative `ε_K → 0`, along `c = c₀(γ) + ε_K`,
`log₂ F ≥ (h₂(γ) - o(1)) K / (2 + K γ ε_K / (c₀(γ) + ε_K))`. -/
theorem theorem_asymp_converse_b_boundary {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ε : ℕ → ℝ} (hε_nn : ∀ K, 0 ≤ ε K) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∀ δ > 0, ∀ᶠ K in atTop, ∀ F : ℕ, HasPDA γ (c0 γ + ε K) K F →
      (h2 γ - δ) * (K : ℝ) / (2 + (K : ℝ) * γ * ε K / (c0 γ + ε K)) ≤
        Real.log (F : ℝ) / Real.log 2 := by
  classical
  intro δ hδ
  have hc0_pos : 0 < c0 γ := div_pos (by linarith) hγ0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Proof by contradiction: if the bound fails along an infinite subsequence K_m → ∞,
  -- apply theorem_asymp_converse_a to that subsequence!
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  -- Extract a strictly increasing sequence K_m with counterexample PDAs
  have hex : ∀ N : ℕ, ∃ K ≥ N, ∃ F : ℕ, HasPDA γ (c0 γ + ε K) K F ∧
      Real.log (F : ℝ) / Real.log 2 <
        (h2 γ - δ) * (K : ℝ) / (2 + (K : ℝ) * γ * ε K / (c0 γ + ε K)) := by
    intro N
    have hfreq := Filter.frequently_atTop.mp hnot N
    rcases hfreq with ⟨K, hKN, hfail⟩
    push Not at hfail
    rcases hfail with ⟨F, hHas, hlt⟩
    exact ⟨K, hKN, F, hHas, hlt⟩
  obtain ⟨seq, hseq_strict, hseq_prop⟩ := exists_strictMono_of_forall_ge hex
  have hseq_tend : Tendsto (fun m : ℕ => Nat.cast (R := ℝ) (seq m)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hseq_strict.tendsto_atTop
  let Fm : ℕ → ℕ := fun m => Classical.choose (hseq_prop m)
  have hFm_has : ∀ m, HasPDA γ (c0 γ + ε (seq m)) (seq m) (Fm m) := fun m =>
    (Classical.choose_spec (hseq_prop m)).1
  have hFm_lt : ∀ m, Real.log (Fm m : ℝ) / Real.log 2 <
      (h2 γ - δ) * (seq m : ℝ) / (2 + (seq m : ℝ) * γ * ε (seq m) / (c0 γ + ε (seq m))) := fun m =>
    (Classical.choose_spec (hseq_prop m)).2
  let Zm : ℕ → ℕ := fun m => Classical.choose (hFm_has m).2
  let Sm : ℕ → ℕ := fun m => Classical.choose (Classical.choose_spec (hFm_has m).2)
  have hZSm : ∀ m, Nonempty (PDA (seq m) (Fm m) (Zm m) (Sm m)) ∧
      (Zm m : ℝ) / (Fm m : ℝ) ≤ γ ∧ (Sm m : ℝ) / (Fm m : ℝ) ≤ c0 γ + ε (seq m) := fun m =>
    Classical.choose_spec (Classical.choose_spec (hFm_has m).2)
  let Pm : ∀ m, PDA (seq m) (Fm m) (Zm m) (Sm m) := fun m => Classical.choice (hZSm m).1
  -- Show p_m → 1 - γ and p_m + q_m → 1
  have hε_sub : Tendsto (fun m => ε (seq m)) atTop (𝓝 0) := hε_lim.comp hseq_strict.tendsto_atTop
  have hpq_lb : ∀ m, 1 - γ * ε (seq m) / (c0 γ + ε (seq m)) ≤
      pdaP (Fm m) (Zm m) + pdaQ (Fm m) (Zm m) (Sm m) := by
    intro m
    have hFpos : (0 : ℝ) < Fm m := Nat.cast_pos.mpr (Pm m).hF
    have hSpos : (0 : ℝ) < Sm m := Nat.cast_pos.mpr (Pm m).hS
    have hc_pos : 0 < c0 γ + ε (seq m) := by linarith [hε_nn (seq m)]
    have hp_ge : 1 - γ ≤ pdaP (Fm m) (Zm m) := by
      dsimp [pdaP]; rw [Nat.cast_sub (Pm m).hZ.le, sub_div, div_self hFpos.ne']
      linarith [(hZSm m).2.1]
    have hq_ge : pdaP (Fm m) (Zm m) / (c0 γ + ε (seq m)) ≤ pdaQ (Fm m) (Zm m) (Sm m) := by
      have hq_eq : pdaQ (Fm m) (Zm m) (Sm m) = pdaP (Fm m) (Zm m) / ((Sm m : ℝ) / (Fm m : ℝ)) := by
        dsimp [pdaP, pdaQ]; field_simp [hFpos.ne', hSpos.ne']
      rw [hq_eq]
      exact div_le_div_of_nonneg_left (by linarith) (div_pos hSpos hFpos) (hZSm m).2.2
    have h1 : (1 - γ) * (1 + 1 / (c0 γ + ε (seq m))) ≤
        pdaP (Fm m) (Zm m) + pdaQ (Fm m) (Zm m) (Sm m) := by
      have hdiv : (1 - γ) / (c0 γ + ε (seq m)) ≤ pdaP (Fm m) (Zm m) / (c0 γ + ε (seq m)) :=
        div_le_div_of_nonneg_right hp_ge hc_pos.le
      have hexp : (1 - γ) * (1 + 1 / (c0 γ + ε (seq m))) = (1 - γ) + (1 - γ) / (c0 γ + ε (seq m)) := by ring
      linarith
    have hid : (1 - γ) * (1 + 1 / (c0 γ + ε (seq m))) = 1 - γ * ε (seq m) / (c0 γ + ε (seq m)) := by
      have hden1 : (1 : ℝ) - γ + γ * ε (seq m) ≠ 0 := by nlinarith [hε_nn (seq m)]
      unfold c0; field_simp [hγ0.ne', hc_pos.ne', hden1]; ring
    linarith
  have hpq_lim : Tendsto (fun m => pdaP (Fm m) (Zm m) + pdaQ (Fm m) (Zm m) (Sm m)) atTop (𝓝 1) := by
    have hlo : Tendsto (fun m => 1 - γ * ε (seq m) / (c0 γ + ε (seq m))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m => γ * ε (seq m) / (c0 γ + ε (seq m))) atTop (𝓝 (γ * 0 / (c0 γ + 0))) :=
        (hε_sub.const_mul γ).div ((tendsto_const_nhds (x := c0 γ)).add hε_sub) (by linarith)
      simp only [mul_zero, zero_div] at h1
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    have hhi : Tendsto (fun m => 1 + 1 / (seq m : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hseq_tend)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi hpq_lb (fun m => (lemma_identity (Pm m)).2.2.1)
  have hp_lim : Tendsto (fun m => pdaP (Fm m) (Zm m)) atTop (𝓝 (1 - γ)) := by
    have hlo : ∀ m, 1 - γ ≤ pdaP (Fm m) (Zm m) := fun m => by
      have hFpos : (0 : ℝ) < Fm m := Nat.cast_pos.mpr (Pm m).hF
      dsimp [pdaP]; rw [Nat.cast_sub (Pm m).hZ.le, sub_div, div_self hFpos.ne']
      linarith [(hZSm m).2.1]
    have hhi : ∀ m, pdaP (Fm m) (Zm m) ≤ (1 + 1 / (seq m : ℝ)) / (1 + 1 / (c0 γ + ε (seq m))) := by
      intro m
      have hFpos : (0 : ℝ) < Fm m := Nat.cast_pos.mpr (Pm m).hF
      have hSpos : (0 : ℝ) < Sm m := Nat.cast_pos.mpr (Pm m).hS
      have hc_pos : 0 < c0 γ + ε (seq m) := by linarith [hε_nn (seq m)]
      have hq_ge : pdaP (Fm m) (Zm m) / (c0 γ + ε (seq m)) ≤ pdaQ (Fm m) (Zm m) (Sm m) := by
        have hq_eq : pdaQ (Fm m) (Zm m) (Sm m) = pdaP (Fm m) (Zm m) / ((Sm m : ℝ) / (Fm m : ℝ)) := by
          dsimp [pdaP, pdaQ]; field_simp [hFpos.ne', hSpos.ne']
        rw [hq_eq]
        exact div_le_div_of_nonneg_left (by linarith [hlo m]) (div_pos hSpos hFpos) (hZSm m).2.2
      have h1 : pdaP (Fm m) (Zm m) * (1 + 1 / (c0 γ + ε (seq m))) ≤ 1 + 1 / (seq m : ℝ) := by
        have := (lemma_identity (Pm m)).2.2.1
        have : pdaP (Fm m) (Zm m) * (1 + 1 / (c0 γ + ε (seq m))) =
            pdaP (Fm m) (Zm m) + pdaP (Fm m) (Zm m) / (c0 γ + ε (seq m)) := by ring
        linarith
      exact (le_div_iff₀ (by positivity)).mpr h1
    have hhi_lim : Tendsto (fun m => (1 + 1 / (seq m : ℝ)) / (1 + 1 / (c0 γ + ε (seq m))))
        atTop (𝓝 (1 - γ)) := by
      have hnum : Tendsto (fun m => 1 + 1 / (seq m : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hseq_tend)
      have hden : Tendsto (fun m => 1 + 1 / (c0 γ + ε (seq m))) atTop (𝓝 (1 + 1 / c0 γ)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div
            (by simpa using (tendsto_const_nhds (x := c0 γ)).add hε_sub) hc0_pos.ne')
      have hdiv := hnum.div hden (by positivity)
      have hval : 1 / (1 + 1 / c0 γ) = 1 - γ := by unfold c0; field_simp [hγ0.ne', show (1 : ℝ) - γ ≠ 0 by linarith]; ring
      rwa [hval] at hdiv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi_lim hlo hhi
  -- Apply Theorem 2(a) with δ/2
  obtain ⟨_, hasymp⟩ := theorem_asymp_converse_a Pm (by linarith : 0 < 1 - γ) (by linarith : 1 - γ < 1)
    hseq_tend hp_lim hpq_lim
  have h1 := hasymp (δ / 2) (by positivity)
  -- Also B_m * log₂(1 + c₀ + ε_m) / K_m → 0 since B_m / K_m → 0
  have hB_le : ∀ m, pdaB (seq m) (Fm m) (Zm m) (Sm m) ≤
      2 + (seq m : ℝ) * γ * ε (seq m) / (c0 γ + ε (seq m)) := by
    intro m
    dsimp [pdaB]
    have h1 := hpq_lb m
    have hK_nn : (0 : ℝ) ≤ seq m := Nat.cast_nonneg _
    have hmul : (seq m : ℝ) * (1 - pdaP (Fm m) (Zm m) - pdaQ (Fm m) (Zm m) (Sm m)) ≤
        (seq m : ℝ) * (γ * ε (seq m) / (c0 γ + ε (seq m))) :=
      mul_le_mul_of_nonneg_left (by linarith) hK_nn
    have hrew : (seq m : ℝ) * (γ * ε (seq m) / (c0 γ + ε (seq m))) =
        (seq m : ℝ) * γ * ε (seq m) / (c0 γ + ε (seq m)) := by ring
    linarith
  have hB_div_K : Tendsto (fun m => pdaB (seq m) (Fm m) (Zm m) (Sm m) / (seq m : ℝ)) atTop (𝓝 0) := by
    have hlo : ∀ m, (0 : ℝ) ≤ pdaB (seq m) (Fm m) (Zm m) (Sm m) / (seq m : ℝ) := fun m =>
      div_nonneg (by linarith [(lemma_identity (Pm m)).2.1]) (Nat.cast_nonneg _)
    have hhi : ∀ m, pdaB (seq m) (Fm m) (Zm m) (Sm m) / (seq m : ℝ) ≤
        2 / (seq m : ℝ) + γ * ε (seq m) / (c0 γ + ε (seq m)) := by
      intro m
      have hKpos : (0 : ℝ) < seq m := Nat.cast_pos.mpr (Pm m).hK
      have h1 := div_le_div_of_nonneg_right (hB_le m) hKpos.le
      have h2 : (2 + (seq m : ℝ) * γ * ε (seq m) / (c0 γ + ε (seq m))) / (seq m : ℝ) =
          2 / (seq m : ℝ) + γ * ε (seq m) / (c0 γ + ε (seq m)) := by
        field_simp [hKpos.ne']
      linarith
    have hhi_lim : Tendsto (fun m => 2 / (seq m : ℝ) + γ * ε (seq m) / (c0 γ + ε (seq m))) atTop (𝓝 0) := by
      have ha := tendsto_const_nhds (x := (2 : ℝ)).div_atTop hseq_tend
      have hb : Tendsto (fun m => γ * ε (seq m) / (c0 γ + ε (seq m))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m => γ * ε (seq m) / (c0 γ + ε (seq m))) atTop (𝓝 (γ * 0 / (c0 γ + 0))) :=
          (hε_sub.const_mul γ).div ((tendsto_const_nhds (x := c0 γ)).add hε_sub) (by linarith)
        simp only [mul_zero, zero_div] at h1
        exact h1
      simpa using ha.add hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi_lim hlo hhi
  have hextra : ∀ᶠ m in atTop,
      pdaB (seq m) (Fm m) (Zm m) (Sm m) *
        (Real.log (1 + c0 γ + ε (seq m)) / Real.log 2) / (seq m : ℝ) < δ / 2 := by
    have hlim : Tendsto (fun m =>
        (pdaB (seq m) (Fm m) (Zm m) (Sm m) / (seq m : ℝ)) *
          (Real.log (1 + c0 γ + ε (seq m)) / Real.log 2)) atTop (𝓝 0) := by
      have hlog_lim : Tendsto (fun m => Real.log (1 + c0 γ + ε (seq m)) / Real.log 2)
          atTop (𝓝 (Real.log (1 + c0 γ + 0) / Real.log 2)) :=
        ((Real.continuousAt_log (by linarith)).tendsto.comp
          (tendsto_const_nhds.add hε_sub)).div_const _
      simpa using hB_div_K.mul hlog_lim
    have hev := hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2))
    filter_upwards [hev] with m hm
    have heq : (pdaB (seq m) (Fm m) (Zm m) (Sm m) / (seq m : ℝ)) *
        (Real.log (1 + c0 γ + ε (seq m)) / Real.log 2) =
        pdaB (seq m) (Fm m) (Zm m) (Sm m) *
          (Real.log (1 + c0 γ + ε (seq m)) / Real.log 2) / (seq m : ℝ) := by ring
    linarith
  obtain ⟨m, hm1, hm2⟩ := (h1.and hextra).exists
  rw [h2_symm] at hm1
  -- Compare log(Fm + Sm) ≤ log(Fm) + log(1 + c₀ + ε)
  have hFpos : (0 : ℝ) < Fm m := Nat.cast_pos.mpr (Pm m).hF
  have hKpos : (0 : ℝ) < seq m := Nat.cast_pos.mpr (Pm m).hK
  have hlog_add : Real.log (((Fm m + Sm m : ℕ) : ℝ)) ≤
      Real.log (Fm m : ℝ) + Real.log (1 + c0 γ + ε (seq m)) := by
    have h1 : ((Fm m + Sm m : ℕ) : ℝ) ≤ (Fm m : ℝ) * (1 + c0 γ + ε (seq m)) := by
      have hSF := (hZSm m).2.2
      have : (Sm m : ℝ) ≤ (c0 γ + ε (seq m)) * (Fm m : ℝ) := (div_le_iff₀ hFpos).mp hSF
      push_cast; linarith
    have h2 := Real.log_le_log (by push_cast; linarith [(Pm m).hS]) h1
    rw [Real.log_mul hFpos.ne' (by linarith [hε_nn (seq m)])] at h2
    exact h2
  have hB_pos : 0 < pdaB (seq m) (Fm m) (Zm m) (Sm m) := by linarith [(lemma_identity (Pm m)).2.1]
  have hD_pos : 0 < 2 + (seq m : ℝ) * γ * ε (seq m) / (c0 γ + ε (seq m)) := by
    have : 0 ≤ (seq m : ℝ) * γ * ε (seq m) / (c0 γ + ε (seq m)) :=
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ0.le) (hε_nn (seq m)))
        (by linarith [hε_nn (seq m)])
    linarith
  have hF_ge1 : (1 : ℝ) ≤ (Fm m : ℝ) := by exact_mod_cast (Pm m).hF
  have hlogF_nn : 0 ≤ Real.log (Fm m : ℝ) / Real.log 2 := div_nonneg (Real.log_nonneg hF_ge1) hlog2.le
  have hstep1 : h2 γ - δ <
      pdaB (seq m) (Fm m) (Zm m) (Sm m) * (Real.log (Fm m : ℝ) / Real.log 2) / (seq m : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hlog_add hlog2.le
    rw [add_div] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hdiv hB_pos.le
    have hdivK := div_le_div_of_nonneg_right hmul hKpos.le
    rw [mul_add, add_div] at hdivK
    linarith
  have hstep2 : pdaB (seq m) (Fm m) (Zm m) (Sm m) * (Real.log (Fm m : ℝ) / Real.log 2) / (seq m : ℝ) ≤
      (2 + (seq m : ℝ) * γ * ε (seq m) / (c0 γ + ε (seq m))) *
        (Real.log (Fm m : ℝ) / Real.log 2) / (seq m : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hB_le m) hlogF_nn) hKpos.le
  have hstep3 : (2 + (seq m : ℝ) * γ * ε (seq m) / (c0 γ + ε (seq m))) *
      (Real.log (Fm m : ℝ) / Real.log 2) / (seq m : ℝ) < h2 γ - δ := by
    have hlt := hFm_lt m
    have hmul := mul_lt_mul_of_pos_left hlt hD_pos
    have hcancel : (2 + (seq m : ℝ) * γ * ε (seq m) / (c0 γ + ε (seq m))) *
        ((h2 γ - δ) * (seq m : ℝ) / (2 + (seq m : ℝ) * γ * ε (seq m) / (c0 γ + ε (seq m)))) =
        (h2 γ - δ) * (seq m : ℝ) := by
      field_simp [hD_pos.ne']
    rw [hcancel] at hmul
    exact (div_lt_iff₀ hKpos).mpr hmul
  linarith

/-- Theorem 2(b), `c = c₀(γ)` specialization: `F*_{γ, c₀(γ)}(K) ≥ 2^{(h₂(γ)/2 - o(1)) K}`. -/
theorem theorem_asymp_converse_b_c0 {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ δ > 0, ∀ᶠ K in atTop, ∀ F : ℕ, HasPDA γ (c0 γ) K F →
      (2 : ℝ) ^ ((h2 γ / 2 - δ) * (K : ℝ)) ≤ (F : ℝ) := by
  intro δ hδ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := theorem_asymp_converse_b_boundary hγ0 hγ1 (ε := fun _ => 0) (fun _ => le_rfl)
    tendsto_const_nhds (2 * δ) (by positivity)
  filter_upwards [h] with K hK F hHas
  have hFpos : (0 : ℝ) < F := Nat.cast_pos.mpr hHas.1
  have h1 := hK F (by simpa using hHas)
  simp only [mul_zero, zero_div, add_zero] at h1
  have h2_ineq : (h2 γ / 2 - δ) * (K : ℝ) ≤ Real.log (F : ℝ) / Real.log 2 := by
    have : (h2 γ - 2 * δ) * (K : ℝ) / 2 = (h2 γ / 2 - δ) * (K : ℝ) := by ring
    linarith
  have h3 : (h2 γ / 2 - δ) * (K : ℝ) * Real.log 2 ≤ Real.log (F : ℝ) :=
    (le_div_iff₀ hlog2).mp h2_ineq
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc Real.exp (Real.log 2 * ((h2 γ / 2 - δ) * (K : ℝ)))
      ≤ Real.exp (Real.log (F : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = (F : ℝ) := Real.exp_log hFpos

/-- Theorem 2(b), exact MAN rate `c = R_MAN(K, γ)` specialization:
`F*_{γ, R_MAN(K, γ)}(K) ≥ 2^{(h₂(γ) - o(1)) K}`. -/
theorem theorem_asymp_converse_b_Rman {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ δ > 0, ∀ᶠ K in atTop, ∀ F : ℕ, HasPDA γ (Rman K γ) K F →
      (2 : ℝ) ^ ((h2 γ - δ) * (K : ℝ)) ≤ (F : ℝ) := by
  classical
  intro δ hδ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hex : ∀ N : ℕ, ∃ K ≥ N, ∃ F : ℕ, HasPDA γ (Rman K γ) K F ∧
      (F : ℝ) < (2 : ℝ) ^ ((h2 γ - δ) * (K : ℝ)) := by
    intro N
    rcases Filter.frequently_atTop.mp hnot N with ⟨K, hKN, hfail⟩
    push Not at hfail
    rcases hfail with ⟨F, hHas, hlt⟩
    exact ⟨K, hKN, F, hHas, hlt⟩
  obtain ⟨seq, hseq_strict, hseq_prop⟩ := exists_strictMono_of_forall_ge hex
  have hseq_tend : Tendsto (fun m : ℕ => Nat.cast (R := ℝ) (seq m)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hseq_strict.tendsto_atTop
  let Fm : ℕ → ℕ := fun m => Classical.choose (hseq_prop m)
  have hFm_has : ∀ m, HasPDA γ (Rman (seq m) γ) (seq m) (Fm m) := fun m => (Classical.choose_spec (hseq_prop m)).1
  have hFm_lt : ∀ m, (Fm m : ℝ) < (2 : ℝ) ^ ((h2 γ - δ) * (seq m : ℝ)) := fun m => (Classical.choose_spec (hseq_prop m)).2
  let Zm : ℕ → ℕ := fun m => Classical.choose (hFm_has m).2
  let Sm : ℕ → ℕ := fun m => Classical.choose (Classical.choose_spec (hFm_has m).2)
  have hZSm : ∀ m, Nonempty (PDA (seq m) (Fm m) (Zm m) (Sm m)) ∧
      (Zm m : ℝ) / (Fm m : ℝ) ≤ γ ∧ (Sm m : ℝ) / (Fm m : ℝ) ≤ Rman (seq m) γ := fun m =>
    Classical.choose_spec (Classical.choose_spec (hFm_has m).2)
  let Pm : ∀ m, PDA (seq m) (Fm m) (Zm m) (Sm m) := fun m => Classical.choice (hZSm m).1
  -- At Rman, p + q = 1 + 1/K identically, so B = 1 identically!
  have hB_eq1 : ∀ m, pdaB (seq m) (Fm m) (Zm m) (Sm m) = 1 := by
    intro m
    have hKpos : (0 : ℝ) < seq m := Nat.cast_pos.mpr (Pm m).hK
    have hFpos : (0 : ℝ) < Fm m := Nat.cast_pos.mpr (Pm m).hF
    have hSpos : (0 : ℝ) < Sm m := Nat.cast_pos.mpr (Pm m).hS
    have hRpos : 0 < Rman (seq m) γ := by unfold Rman; positivity
    have hp_ge : 1 - γ ≤ pdaP (Fm m) (Zm m) := by
      dsimp [pdaP]; rw [Nat.cast_sub (Pm m).hZ.le, sub_div, div_self hFpos.ne']; linarith [(hZSm m).2.1]
    have hq_ge : (1 - γ) / Rman (seq m) γ ≤ pdaQ (Fm m) (Zm m) (Sm m) := by
      have hq_eq : pdaQ (Fm m) (Zm m) (Sm m) = pdaP (Fm m) (Zm m) / ((Sm m : ℝ) / (Fm m : ℝ)) := by
        dsimp [pdaP, pdaQ]; field_simp [hFpos.ne', hSpos.ne']
      rw [hq_eq]
      calc (1 - γ) / Rman (seq m) γ ≤ pdaP (Fm m) (Zm m) / Rman (seq m) γ :=
            div_le_div_of_nonneg_right hp_ge hRpos.le
        _ ≤ pdaP (Fm m) (Zm m) / ((Sm m : ℝ) / (Fm m : ℝ)) :=
            div_le_div_of_nonneg_left (by linarith) (div_pos hSpos hFpos) (hZSm m).2.2
    have hsum_ge : 1 + 1 / (seq m : ℝ) ≤ pdaP (Fm m) (Zm m) + pdaQ (Fm m) (Zm m) (Sm m) := by
      have hid : (1 - γ) + (1 - γ) / Rman (seq m) γ = 1 + 1 / (seq m : ℝ) := by
        unfold Rman; field_simp [hKpos.ne', show (1 : ℝ) - γ ≠ 0 by linarith, show (1 : ℝ) + (seq m : ℝ) * γ ≠ 0 by positivity]
        ring
      linarith
    have hsum_le := (lemma_identity (Pm m)).2.2.1
    have hsum_eq : pdaP (Fm m) (Zm m) + pdaQ (Fm m) (Zm m) (Sm m) = 1 + 1 / (seq m : ℝ) :=
      le_antisymm hsum_le hsum_ge
    unfold pdaB; rw [sub_sub, hsum_eq]; field_simp [hKpos.ne']; ring
  have hpq_lim : Tendsto (fun m => pdaP (Fm m) (Zm m) + pdaQ (Fm m) (Zm m) (Sm m)) atTop (𝓝 1) := by
    have hrew : ∀ m, pdaP (Fm m) (Zm m) + pdaQ (Fm m) (Zm m) (Sm m) = 1 + 1 / (seq m : ℝ) := fun m => by
      have hKpos : (0 : ℝ) < seq m := Nat.cast_pos.mpr (Pm m).hK
      have hB := hB_eq1 m; unfold pdaB at hB
      have : (seq m : ℝ) * (pdaP (Fm m) (Zm m) + pdaQ (Fm m) (Zm m) (Sm m)) = (seq m : ℝ) + 1 := by linarith
      field_simp [hKpos.ne']; linarith
    simp_rw [hrew]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hseq_tend)
  have hRman_le : ∀ m, Rman (seq m) γ ≤ c0 γ := fun m => by
    unfold Rman c0
    rw [div_le_div_iff₀ (by positivity) hγ0]
    nlinarith
  have hp_lim : Tendsto (fun m => pdaP (Fm m) (Zm m)) atTop (𝓝 (1 - γ)) := by
    have hlo : ∀ m, 1 - γ ≤ pdaP (Fm m) (Zm m) := fun m => by
      have hFpos : (0 : ℝ) < Fm m := Nat.cast_pos.mpr (Pm m).hF
      dsimp [pdaP]; rw [Nat.cast_sub (Pm m).hZ.le, sub_div, div_self hFpos.ne']; linarith [(hZSm m).2.1]
    have hhi : ∀ m, pdaP (Fm m) (Zm m) ≤ (1 + 1 / (seq m : ℝ)) / (1 + 1 / c0 γ) := by
      intro m
      have hFpos : (0 : ℝ) < Fm m := Nat.cast_pos.mpr (Pm m).hF
      have hSpos : (0 : ℝ) < Sm m := Nat.cast_pos.mpr (Pm m).hS
      have hc0_pos : 0 < c0 γ := div_pos (by linarith) hγ0
      have hq_ge : pdaP (Fm m) (Zm m) / c0 γ ≤ pdaQ (Fm m) (Zm m) (Sm m) := by
        have hq_eq : pdaQ (Fm m) (Zm m) (Sm m) = pdaP (Fm m) (Zm m) / ((Sm m : ℝ) / (Fm m : ℝ)) := by
          dsimp [pdaP, pdaQ]; field_simp [hFpos.ne', hSpos.ne']
        rw [hq_eq]
        exact div_le_div_of_nonneg_left (by linarith [hlo m]) (div_pos hSpos hFpos)
          (le_trans (hZSm m).2.2 (hRman_le m))
      have h1 : pdaP (Fm m) (Zm m) * (1 + 1 / c0 γ) ≤ 1 + 1 / (seq m : ℝ) := by
        have := (lemma_identity (Pm m)).2.2.1
        have : pdaP (Fm m) (Zm m) * (1 + 1 / c0 γ) = pdaP (Fm m) (Zm m) + pdaP (Fm m) (Zm m) / c0 γ := by ring
        linarith
      exact (le_div_iff₀ (by positivity)).mpr h1
    have hhi_lim : Tendsto (fun m => (1 + 1 / (seq m : ℝ)) / (1 + 1 / c0 γ)) atTop (𝓝 (1 - γ)) := by
      have hnum : Tendsto (fun m => 1 + 1 / (seq m : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hseq_tend)
      have hdiv := hnum.div_const (1 + 1 / c0 γ)
      have hval : 1 / (1 + 1 / c0 γ) = 1 - γ := by
        unfold c0; field_simp [hγ0.ne', show (1 : ℝ) - γ ≠ 0 by linarith]; ring
      rwa [hval] at hdiv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi_lim hlo hhi
  obtain ⟨_, hasymp⟩ := theorem_asymp_converse_a Pm (by linarith : 0 < 1 - γ) (by linarith : 1 - γ < 1)
    hseq_tend hp_lim hpq_lim
  have h1 := hasymp (δ / 2) (by positivity)
  have heps2 : ∀ᶠ m in atTop, (Real.log (1 + c0 γ) / Real.log 2) / (seq m : ℝ) < δ / 2 :=
    (tendsto_const_nhds.div_atTop hseq_tend).eventually (gt_mem_nhds (by positivity))
  obtain ⟨m, hm1, hm2⟩ := (h1.and heps2).exists
  rw [h2_symm, hB_eq1 m, one_mul] at hm1
  have hFpos : (0 : ℝ) < Fm m := Nat.cast_pos.mpr (Pm m).hF
  have hKpos : (0 : ℝ) < seq m := Nat.cast_pos.mpr (Pm m).hK
  have hlog_add : Real.log (((Fm m + Sm m : ℕ) : ℝ)) ≤ Real.log (Fm m : ℝ) + Real.log (1 + c0 γ) := by
    have h1 : ((Fm m + Sm m : ℕ) : ℝ) ≤ (Fm m : ℝ) * (1 + c0 γ) := by
      have hSF := le_trans (hZSm m).2.2 (hRman_le m)
      have : (Sm m : ℝ) ≤ c0 γ * (Fm m : ℝ) := (div_le_iff₀ hFpos).mp hSF
      push_cast; linarith
    have hc0_pos : 0 < c0 γ := div_pos (by linarith) hγ0
    have hlog_le := Real.log_le_log (by push_cast; linarith [(Pm m).hS]) h1
    rw [Real.log_mul hFpos.ne' (by linarith)] at hlog_le
    exact hlog_le
  have hlogF_lt : Real.log (Fm m : ℝ) / Real.log 2 < (h2 γ - δ) * (seq m : ℝ) := by
    have hlt := hFm_lt m
    have hlog := Real.log_lt_log hFpos hlt
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp] at hlog
    exact (div_lt_iff₀ hlog2).mpr (by linarith)
  have hdiv := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlog_add hlog2.le) hKpos.le
  rw [add_div, add_div] at hdiv
  have hlt2 : Real.log (Fm m : ℝ) / Real.log 2 / (seq m : ℝ) < h2 γ - δ := (div_lt_iff₀ hKpos).mpr hlogF_lt
  linarith

end InfoTheory.PaperProofs.CodedCachingSubpacketizationBounds
