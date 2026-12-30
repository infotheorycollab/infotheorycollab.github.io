import InfoTheory.PaperProofs.CodedCachingSubpacketizationBoundsSupport.AsymptoticConverse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Sharp Non-Asymptotic Quarter-Density Bound and Exact Subpacketization (Section 4)

Proves:
- **Lemma 3** (`lem:spin`): Spin identities and sharp entropy-rate lower bound
  `H'(t) ≥ (K/2) φ(ρ(t))` at `M = K/4`.
- **Theorem 3** (`thm:finite-quarter`): Sharp non-asymptotic bound `n ≥ 2^{K/2}` for
  any bipartite union of `K ≥ 16` edge-disjoint induced matchings with `|E|/n = K/4`,
  with strict inequality unless `G` is `(K/2)`-regular.
- **Corollary 1** (`cor:fhs`): Sharp bound `K ≤ 2 log₂ N + 2` for general `(N/4, K)`-RS
  graphs (`K ≥ 16`), `K ≤ 2 log₂ N` for bipartite ones, and attainment by the hypercube `Q_d`
  (`N = 2^d`, `K = 2d`, `d ≥ 8`).
- **Corollary 2** (`cor:exact-half`): Exact minimum subpacketization
  `F^*_{1/2, 1}(K) = 2^{K/2 - 1}` for even `K ≥ 16`, and
  `2^{K/2 - 1} - 1 ≤ F^*_{1/2, 1}(K) ≤ 2^{(K-1)/2}` for odd `K ≥ 17`.
-/

namespace InfoTheory.PaperProofs.CodedCachingSubpacketizationBounds

open scoped BigOperators Matrix
open MeasureTheory Filter Topology

/-! ## Section 4.1: Spin Indicators and Lemma 3 (`lem:spin`) -/

section SpinIdentities

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {K : ℕ}

/-- Bipartition spin `σ(x) = +1` on `X`, `σ(y) = -1` on `Y`. -/
def bipartSpin : X ⊕ Y → ℝ :=
  fun v => 2 * sideInd v - 1

/-- Color-`i` spin `f_i = 2 z_i - 1 ∈ {-1, +1}`. -/
noncomputable def spinF (H : BipartiteInducedMatchingGraph X Y K) (i : Fin K) : X ⊕ Y → ℝ :=
  fun v => 2 * spinZ H i v - 1

/-- Degree variance around `K/2`: `w = (1/n) ∑_v (d_v - K/2)^2`. -/
noncomputable def degVarQuarter (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] : ℝ :=
  (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
    ∑ v : X ⊕ Y, ((graphDeg H.toSimpleGraph v : ℝ) - (K : ℝ) / 2) ^ 2

/-- Spin correlation `ρ(t) = 1 - (A(t) + C(t)) / M` where `M = |E| / n`. -/
noncomputable def rhoQuarter (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] (t : ℝ) : ℝ :=
  1 - (mismatchA H t + mismatchC H t) /
    ((H.edgeSet.card : ℝ) / (Fintype.card (X ⊕ Y) : ℝ))

lemma bipartSpin_inl (x : X) : bipartSpin (Sum.inl x : X ⊕ Y) = 1 := by
  simp [bipartSpin, sideInd]; norm_num

lemma bipartSpin_inr (y : Y) : bipartSpin (Sum.inr y : X ⊕ Y) = -1 := by
  simp [bipartSpin, sideInd]

lemma bipartSpin_sq (v : X ⊕ Y) : bipartSpin v * bipartSpin v = 1 := by
  cases v <;> simp [bipartSpin, sideInd] <;> norm_num

lemma spinF_sq (H : BipartiteInducedMatchingGraph X Y K) (i : Fin K) (v : X ⊕ Y) :
    spinF H i v * spinF H i v = 1 := by
  rcases spinZ_zero_or_one H i v with h | h <;> simp [spinF, h] <;> norm_num

lemma incInd_eq_bipartSpin_spinF (H : BipartiteInducedMatchingGraph X Y K) (i : Fin K) (v : X ⊕ Y) :
    incInd H i v = (1 + bipartSpin v * spinF H i v) / 2 := by
  cases v with
  | inl x => simp [bipartSpin, sideInd, spinF, spinZ]; ring
  | inr y => simp [bipartSpin, sideInd, spinF, spinZ]; ring

lemma incInd_mul_spinF (H : BipartiteInducedMatchingGraph X Y K) (i : Fin K) (v : X ⊕ Y) :
    incInd H i v * spinF H i v = (spinF H i v + bipartSpin v) / 2 := by
  rw [incInd_eq_bipartSpin_spinF]
  have hsq : spinF H i v * spinF H i v = 1 := spinF_sq H i v
  calc (1 + bipartSpin v * spinF H i v) / 2 * spinF H i v
      = (spinF H i v + bipartSpin v * (spinF H i v * spinF H i v)) / 2 := by ring
    _ = (spinF H i v + bipartSpin v) / 2 := by rw [hsq, mul_one]

lemma laplacian_mulVec_bipartSpin (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] (v : X ⊕ Y) :
    (laplacian H.toSimpleGraph *ᵥ bipartSpin) v =
      2 * (graphDeg H.toSimpleGraph v : ℝ) * bipartSpin v := by
  classical
  rw [laplacian_mulVec]
  cases v with
  | inl x =>
    rw [bipartSpin_inl, mul_one]
    unfold graphDeg
    rw [Finset.card_filter]; push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases u with
    | inl x' => simp [BipartiteInducedMatchingGraph.toSimpleGraph]
    | inr y => split_ifs <;> simp [bipartSpin_inl, bipartSpin_inr]; ring
  | inr y =>
    rw [bipartSpin_inr, mul_neg_one]
    unfold graphDeg
    rw [Finset.card_filter]; push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases u with
    | inr y' => simp [BipartiteInducedMatchingGraph.toSimpleGraph]
    | inl x => split_ifs <;> simp [bipartSpin_inl, bipartSpin_inr]; ring

/-- **Lemma 3(a)** (`eq:spin-id` part 1): `∑_{i=1}^K f_i = (L - K I) σ`. -/
lemma sum_spinF_eq (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] (v : X ⊕ Y) :
    ∑ i : Fin K, spinF H i v =
      (laplacian H.toSimpleGraph *ᵥ bipartSpin) v - (K : ℝ) * bipartSpin v := by
  have hd : (graphDeg H.toSimpleGraph v : ℝ) =
      ((K : ℝ) + bipartSpin v * ∑ i : Fin K, spinF H i v) / 2 := by
    rw [← sum_incInd_eq_deg H v]
    simp_rw [incInd_eq_bipartSpin_spinF]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have h1 : bipartSpin v * (2 * (graphDeg H.toSimpleGraph v : ℝ) - (K : ℝ)) =
      ∑ i : Fin K, spinF H i v := by
    have h2 : 2 * (graphDeg H.toSimpleGraph v : ℝ) - (K : ℝ) =
        bipartSpin v * ∑ i : Fin K, spinF H i v := by linarith
    rw [h2, ← mul_assoc, bipartSpin_sq, one_mul]
  rw [laplacian_mulVec_bipartSpin, ← h1]
  ring

lemma sum_graphDeg_bipartite (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] :
    ∑ v : X ⊕ Y, (graphDeg H.toSimpleGraph v : ℝ) = 2 * (H.edgeSet.card : ℝ) := by
  classical
  have hsum : ∑ v : X ⊕ Y, graphDeg H.toSimpleGraph v = 2 * H.edgeSet.card := by
    rw [Fintype.sum_sum_type]
    have hX : ∑ x : X, graphDeg H.toSimpleGraph (Sum.inl x) = H.edgeSet.card := by
      unfold graphDeg
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      rw [Fintype.sum_sum_type]
      have h0 : ∑ x' : X, ∑ x : X, (if H.toSimpleGraph.Adj (Sum.inl x) (Sum.inl x') then 1 else 0) = 0 := by
        simp [BipartiteInducedMatchingGraph.toSimpleGraph]
      rw [h0, zero_add]
      have h1 : ∑ y : Y, ∑ x : X, (if H.toSimpleGraph.Adj (Sum.inl x) (Sum.inr y) then 1 else 0) =
          ∑ p : X × Y, (if p ∈ H.edgeSet then 1 else 0) := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
          by_cases h : (x, y) ∈ H.edgeSet <;> simp [BipartiteInducedMatchingGraph.toSimpleGraph, h]
      rw [h1, ← Finset.card_filter]
      congr 1; ext p; simp
    have hY : ∑ y : Y, graphDeg H.toSimpleGraph (Sum.inr y) = H.edgeSet.card := by
      unfold graphDeg
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      rw [Fintype.sum_sum_type]
      have h0 : ∑ y' : Y, ∑ y : Y, (if H.toSimpleGraph.Adj (Sum.inr y) (Sum.inr y') then 1 else 0) = 0 := by
        simp [BipartiteInducedMatchingGraph.toSimpleGraph]
      rw [h0, add_zero]
      have h1 : ∑ x : X, ∑ y : Y, (if H.toSimpleGraph.Adj (Sum.inr y) (Sum.inl x) then 1 else 0) =
          ∑ p : X × Y, (if p ∈ H.edgeSet then 1 else 0) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          by_cases h : (x, y) ∈ H.edgeSet <;> simp [BipartiteInducedMatchingGraph.toSimpleGraph, h]
      rw [h1, ← Finset.card_filter]
      congr 1; ext p; simp
    omega
  exact_mod_cast hsum

/-- **Lemma 3(b)** (`eq:spin-id` part 2): At `|E|/n = K/4`,
`∑_{i=1}^K ℰ(f_i) = 2K - 4w`. -/
lemma sum_dirichlet_spinF (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj]
    (hn : 0 < Fintype.card (X ⊕ Y))
    (hM : (H.edgeSet.card : ℝ) / (Fintype.card (X ⊕ Y) : ℝ) = (K : ℝ) / 4) :
    ∑ i : Fin K, dirichlet H.toSimpleGraph (spinF H i) = 2 * (K : ℝ) - 4 * degVarQuarter H := by
  have hn_pos : (0 : ℝ) < (Fintype.card (X ⊕ Y) : ℝ) := by exact_mod_cast hn
  have hE_eq : (H.edgeSet.card : ℝ) = (Fintype.card (X ⊕ Y) : ℝ) * (K : ℝ) / 4 := by
    field_simp [hn_pos.ne'] at hM ⊢; linarith
  have hdir4 : ∀ i : Fin K, dirichlet H.toSimpleGraph (spinF H i) =
      4 * dirichlet H.toSimpleGraph (spinZ H i) := fun i => by
    rw [dirichlet_bipartite, dirichlet_bipartite]
    have hterm : ∑ e ∈ H.edgeSet, (spinF H i (Sum.inl e.1) - spinF H i (Sum.inr e.2)) ^ 2 =
        4 * ∑ e ∈ H.edgeSet, (spinZ H i (Sum.inl e.1) - spinZ H i (Sum.inr e.2)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp [spinF]; ring
    rw [hterm]; ring
  simp_rw [hdir4]
  rw [← Finset.mul_sum, sum_dirichlet_spinZ, sum_edgeHamming_eq]
  have hdeg_sum := sum_graphDeg_bipartite H
  have hnw : (Fintype.card (X ⊕ Y) : ℝ) * degVarQuarter H =
      (∑ v : X ⊕ Y, (graphDeg H.toSimpleGraph v : ℝ) ^ 2) - (H.edgeSet.card : ℝ) * (K : ℝ) := by
    unfold degVarQuarter
    rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul]
    have hexp : ∑ v : X ⊕ Y, ((graphDeg H.toSimpleGraph v : ℝ) - (K : ℝ) / 2) ^ 2 =
        (∑ v : X ⊕ Y, (graphDeg H.toSimpleGraph v : ℝ) ^ 2) -
        (K : ℝ) * (∑ v : X ⊕ Y, (graphDeg H.toSimpleGraph v : ℝ)) +
        (Fintype.card (X ⊕ Y) : ℝ) * ((K : ℝ) ^ 2 / 4) := by
      have h1 : ∀ v : X ⊕ Y, ((graphDeg H.toSimpleGraph v : ℝ) - (K : ℝ) / 2) ^ 2 =
          (graphDeg H.toSimpleGraph v : ℝ) ^ 2 - (K : ℝ) * (graphDeg H.toSimpleGraph v : ℝ) +
            (K : ℝ) ^ 2 / 4 := fun v => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hexp, hdeg_sum, hE_eq]
    ring
  have hH_sum : (H.edgeSet.card : ℝ) * ((K : ℝ) + 2) -
      ∑ v : X ⊕ Y, (graphDeg H.toSimpleGraph v : ℝ) ^ 2 =
      (Fintype.card (X ⊕ Y) : ℝ) * ((K : ℝ) / 2 - degVarQuarter H) := by
    linarith [hE_eq, hnw]
  rw [hH_sum]
  field_simp [hn_pos.ne']
  ring

/-- Helper: `mismatchA H t + mismatchC H t` expressed as a spin sum. -/
lemma mismatchA_add_mismatchC_eq (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj] (t : ℝ) :
    mismatchA H t + mismatchC H t =
      (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
        ∑ i : Fin K, ∑ w : X ⊕ Y, ∑ v : X ⊕ Y,
          heatKernel H.toSimpleGraph t w v * incInd H i v *
            ((1 - spinF H i v * spinF H i w) / 2) := by
  unfold mismatchA mismatchC
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun x w => heatKernel H.toSimpleGraph t w (Sum.inl x) * spinZ H i (Sum.inl x) * (1 - spinZ H i w))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun y w => heatKernel H.toSimpleGraph t w (Sum.inr y) * (1 - spinZ H i (Sum.inr y)) * spinZ H i w)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    rcases incInd_zero_or_one H i (Sum.inl x) with hx | hx <;>
      rcases spinZ_zero_or_one H i w with hw | hw <;>
      · simp only [spinZ, spinF, hx, hw]; ring
  · refine Finset.sum_congr rfl fun y _ => ?_
    rcases incInd_zero_or_one H i (Sum.inr y) with hy | hy <;>
      rcases spinZ_zero_or_one H i w with hw | hw <;>
      · simp only [spinZ, spinF, hy, hw]; ring

/-- **Lemma 3(c)** (`eq:Krho`): At `|E|/n = K/4`,
`K ρ(t) = ∑_i ⟪f_i, P_t f_i⟫ + ⟪σ, P_t (L - K I) σ⟫`. -/
lemma K_mul_rhoQuarter (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj]
    (hn : 0 < Fintype.card (X ⊕ Y)) (hK : 1 ≤ K)
    (hM : (H.edgeSet.card : ℝ) / (Fintype.card (X ⊕ Y) : ℝ) = (K : ℝ) / 4) (t : ℝ) :
    (K : ℝ) * rhoQuarter H t =
      (∑ i : Fin K, uInner (spinF H i) (heatKernel H.toSimpleGraph t *ᵥ spinF H i)) +
      uInner bipartSpin
        (heatKernel H.toSimpleGraph t *ᵥ
          (laplacian H.toSimpleGraph *ᵥ bipartSpin - (K : ℝ) • bipartSpin)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card (X ⊕ Y) : ℝ) := by exact_mod_cast hn
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  set M : ℝ := (H.edgeSet.card : ℝ) / (Fintype.card (X ⊕ Y) : ℝ)
  have hM_pos : 0 < M := by rw [hM]; positivity
  -- Compute 2M = (1/n) ∑_i ∑_w ∑_v P_t(w, v) c_i(v)
  have h2M : 2 * M = (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
      ∑ i : Fin K, ∑ w : X ⊕ Y, ∑ v : X ⊕ Y, heatKernel H.toSimpleGraph t w v * incInd H i v := by
    have hsum1 : ∑ i : Fin K, ∑ w : X ⊕ Y, ∑ v : X ⊕ Y,
        heatKernel H.toSimpleGraph t w v * incInd H i v =
        ∑ v : X ⊕ Y, (graphDeg H.toSimpleGraph v : ℝ) := by
      calc ∑ i : Fin K, ∑ w : X ⊕ Y, ∑ v : X ⊕ Y, heatKernel H.toSimpleGraph t w v * incInd H i v
          = ∑ i : Fin K, ∑ v : X ⊕ Y, ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w v * incInd H i v := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin K, ∑ v : X ⊕ Y, incInd H i v := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_mul]
            have hcol : ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w v = 1 := by
              simp_rw [heatKernel_symm H.toSimpleGraph t _ v]
              exact heatKernel_row_sum H.toSimpleGraph t v
            rw [hcol, one_mul]
        _ = ∑ v : X ⊕ Y, ∑ i : Fin K, incInd H i v := Finset.sum_comm
        _ = ∑ v : X ⊕ Y, (graphDeg H.toSimpleGraph v : ℝ) := by
            refine Finset.sum_congr rfl fun v _ => sum_incInd_eq_deg H v
    rw [hsum1, sum_graphDeg_bipartite]
    dsimp [M]; ring
  -- Subtract: 2M ρ(t) = 2M - 2(A(t) + C(t))
  have h2Mrho : 2 * M * rhoQuarter H t =
      (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
        ∑ i : Fin K, ∑ w : X ⊕ Y, ∑ v : X ⊕ Y,
          heatKernel H.toSimpleGraph t w v * (incInd H i v * spinF H i v) * spinF H i w := by
    have h1 : 2 * M * rhoQuarter H t = 2 * M - 2 * (mismatchA H t + mismatchC H t) := by
      unfold rhoQuarter
      change 2 * M * (1 - (mismatchA H t + mismatchC H t) / M) = _
      field_simp [hM_pos.ne']
    rw [h1, h2M, mismatchA_add_mismatchC_eq]
    have h2 : 2 * ((1 / (Fintype.card (X ⊕ Y) : ℝ)) *
        ∑ i : Fin K, ∑ w : X ⊕ Y, ∑ v : X ⊕ Y,
          heatKernel H.toSimpleGraph t w v * incInd H i v * ((1 - spinF H i v * spinF H i w) / 2)) =
        (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
          ∑ i : Fin K, ∑ w : X ⊕ Y, ∑ v : X ⊕ Y,
            heatKernel H.toSimpleGraph t w v * incInd H i v * (1 - spinF H i v * spinF H i w) := by
      rw [← mul_assoc, mul_comm 2 _, mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    rw [h2, ← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  -- Multiply by 2 (using 4M = K) and substitute incInd * spinF = (spinF + bipartSpin)/2
  have h4M : 4 * M = (K : ℝ) := by rw [hM]; ring
  have hKrho : (K : ℝ) * rhoQuarter H t = 2 * (2 * M * rhoQuarter H t) := by
    rw [← h4M]; ring
  rw [hKrho, h2Mrho]
  have hsplit : 2 * ((1 / (Fintype.card (X ⊕ Y) : ℝ)) *
      ∑ i : Fin K, ∑ w : X ⊕ Y, ∑ v : X ⊕ Y,
        heatKernel H.toSimpleGraph t w v * (incInd H i v * spinF H i v) * spinF H i w) =
      (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
        ∑ i : Fin K, ∑ w : X ⊕ Y, ∑ v : X ⊕ Y,
          heatKernel H.toSimpleGraph t w v * (spinF H i v + bipartSpin v) * spinF H i w := by
    rw [← mul_assoc, mul_comm 2 _, mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by
      rw [incInd_mul_spinF]; ring
  rw [hsplit]
  have hsum_split : ∑ i : Fin K, ∑ w : X ⊕ Y, ∑ v : X ⊕ Y,
      heatKernel H.toSimpleGraph t w v * (spinF H i v + bipartSpin v) * spinF H i w =
      (∑ i : Fin K, ∑ w : X ⊕ Y, spinF H i w * (heatKernel H.toSimpleGraph t *ᵥ spinF H i) w) +
      ∑ v : X ⊕ Y, bipartSpin v *
        (heatKernel H.toSimpleGraph t *ᵥ
          (laplacian H.toSimpleGraph *ᵥ bipartSpin - (K : ℝ) • bipartSpin)) v := by
    have hadd : ∀ i : Fin K, ∑ w : X ⊕ Y, ∑ v : X ⊕ Y,
        heatKernel H.toSimpleGraph t w v * (spinF H i v + bipartSpin v) * spinF H i w =
        (∑ w : X ⊕ Y, spinF H i w * (heatKernel H.toSimpleGraph t *ᵥ spinF H i) w) +
        (∑ v : X ⊕ Y, ∑ w : X ⊕ Y, bipartSpin v * heatKernel H.toSimpleGraph t v w * spinF H i w) := by
      intro i
      have h1 : ∀ w : X ⊕ Y, ∑ v : X ⊕ Y,
          heatKernel H.toSimpleGraph t w v * (spinF H i v + bipartSpin v) * spinF H i w =
          spinF H i w * (heatKernel H.toSimpleGraph t *ᵥ spinF H i) w +
          ∑ v : X ⊕ Y, bipartSpin v * heatKernel H.toSimpleGraph t v w * spinF H i w := by
        intro w
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [heatKernel_symm H.toSimpleGraph t v w]; ring
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1; exact Finset.sum_comm
    simp_rw [hadd, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum]
    have hsf := sum_spinF_eq H w
    have hvec : (laplacian H.toSimpleGraph *ᵥ (bipartSpin : X ⊕ Y → ℝ) -
        (K : ℝ) • (bipartSpin : X ⊕ Y → ℝ)) w =
        ∑ i : Fin K, spinF H i w := by
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hsf]
    rw [hvec]; ring
  rw [hsum_split, mul_add]
  unfold uInner
  rw [Finset.mul_sum]

/-- **Lemma 3(d)** (`lem:spin` range): For `t > 0`, `ρ(t) ∈ (-1, 1)`. -/
lemma rhoQuarter_mem_Ioo (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj]
    (hn : 0 < Fintype.card (X ⊕ Y)) (hK : 1 ≤ K)
    (hM : (H.edgeSet.card : ℝ) / (Fintype.card (X ⊕ Y) : ℝ) = (K : ℝ) / 4)
    {t : ℝ} (ht : 0 < t) :
    -1 < rhoQuarter H t ∧ rhoQuarter H t < 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  set M : ℝ := (H.edgeSet.card : ℝ) / (Fintype.card (X ⊕ Y) : ℝ)
  have hM_pos : 0 < M := by rw [hM]; positivity
  have hE_ne : H.edgeSet.Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0
    have hE0 : H.edgeSet.card = 0 := by omega
    have : M = 0 := by dsimp [M]; simp [hE0]
    linarith
  rcases hE_ne with ⟨⟨x₀, y₀⟩, he₀⟩
  haveI : Nonempty X := ⟨x₀⟩
  haveI : Nonempty Y := ⟨y₀⟩
  obtain ⟨hA, hC, hMA, hMC⟩ := lemma_app_pos H ⟨(x₀, y₀), he₀⟩ ht
  unfold rhoQuarter
  change -1 < 1 - (mismatchA H t + mismatchC H t) / M ∧ 1 - (mismatchA H t + mismatchC H t) / M < 1
  constructor
  · have : (mismatchA H t + mismatchC H t) / M < 2 := (div_lt_iff₀ hM_pos).mpr (by linarith)
    linarith
  · have : 0 < (mismatchA H t + mismatchC H t) / M := div_pos (by linarith) hM_pos
    linarith

/-- **Lemma 3(e)** (`eq:Hprime-phi`): For `t > 0` at `|E|/n = K/4`,
`H'(t) ≥ (K/2) φ(ρ(t))`. -/
lemma condEntropy_deriv_ge_phi (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj]
    (hn : 0 < Fintype.card (X ⊕ Y)) (hK : 1 ≤ K)
    (hM : (H.edgeSet.card : ℝ) / (Fintype.card (X ⊕ Y) : ℝ) = (K : ℝ) / 4)
    {t : ℝ} (ht : 0 < t) :
    (K : ℝ) / 2 * phi (rhoQuarter H t) ≤ deriv (condEntropy H.toSimpleGraph) t := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card (X ⊕ Y) : ℝ) := by exact_mod_cast hn
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  set M : ℝ := (H.edgeSet.card : ℝ) / (Fintype.card (X ⊕ Y) : ℝ)
  have hM_pos : 0 < M := by rw [hM]; positivity
  obtain ⟨hrho_lo, hrho_hi⟩ := rhoQuarter_mem_Ioo H hn hK hM ht
  let edgeColor : (e : X × Y) → e ∈ H.edgeSet → Fin K := fun e he =>
    Classical.choose (H.mem_edgeSet.mp he)
  have hedgeColor_mem : ∀ (e : X × Y) (he : e ∈ H.edgeSet), e ∈ H.matchings (edgeColor e he) :=
    fun e he => Classical.choose_spec (H.mem_edgeSet.mp he)
  have hedgeColor_eq : ∀ (i : Fin K) (e : X × Y) (he : e ∈ H.matchings i),
      edgeColor e (H.mem_edgeSet.mpr ⟨i, he⟩) = i := by
    intro i e he
    by_contra hne
    exact Finset.disjoint_left.mp (H.disjoint hne)
      (hedgeColor_mem e (H.mem_edgeSet.mpr ⟨i, he⟩)) he
  let S_idx : Finset ((X ⊕ Y) × (X × Y)) := Finset.univ ×ˢ H.edgeSet
  let a : (X ⊕ Y) × (X × Y) → ℝ := fun p =>
    if he : p.2 ∈ H.edgeSet then
      if spinZ H (edgeColor p.2 he) p.1 = 1 then
        heatKernel H.toSimpleGraph t p.1 (Sum.inl p.2.1) / (Fintype.card (X ⊕ Y) : ℝ)
      else
        heatKernel H.toSimpleGraph t p.1 (Sum.inr p.2.2) / (Fintype.card (X ⊕ Y) : ℝ)
    else 0
  let b : (X ⊕ Y) × (X × Y) → ℝ := fun p =>
    if he : p.2 ∈ H.edgeSet then
      if spinZ H (edgeColor p.2 he) p.1 = 1 then
        heatKernel H.toSimpleGraph t p.1 (Sum.inr p.2.2) / (Fintype.card (X ⊕ Y) : ℝ)
      else
        heatKernel H.toSimpleGraph t p.1 (Sum.inl p.2.1) / (Fintype.card (X ⊕ Y) : ℝ)
    else 0
  have ha_nn : ∀ p ∈ S_idx, 0 ≤ a p := fun p _ => by
    dsimp [a]; split_ifs
    · exact div_nonneg (heatKernel_nonneg H.toSimpleGraph ht.le _ _) hn_pos.le
    · exact div_nonneg (heatKernel_nonneg H.toSimpleGraph ht.le _ _) hn_pos.le
    · exact le_rfl
  have hb_nn : ∀ p ∈ S_idx, 0 ≤ b p := fun p _ => by
    dsimp [b]; split_ifs
    · exact div_nonneg (heatKernel_nonneg H.toSimpleGraph ht.le _ _) hn_pos.le
    · exact div_nonneg (heatKernel_nonneg H.toSimpleGraph ht.le _ _) hn_pos.le
    · exact le_rfl
  have hzero : ∀ p ∈ S_idx, a p = 0 ↔ b p = 0 := by
    intro p hp
    have he : p.2 ∈ H.edgeSet := (Finset.mem_product.mp hp).2
    have hreach : H.toSimpleGraph.Reachable p.1 (Sum.inl p.2.1) ↔
        H.toSimpleGraph.Reachable p.1 (Sum.inr p.2.2) :=
      ⟨fun hr => hr.trans (SimpleGraph.Adj.reachable he),
       fun hr => hr.trans (SimpleGraph.Adj.reachable he).symm⟩
    have hiff : heatKernel H.toSimpleGraph t p.1 (Sum.inl p.2.1) = 0 ↔
        heatKernel H.toSimpleGraph t p.1 (Sum.inr p.2.2) = 0 := by
      constructor
      · intro h0
        have hnr : ¬ H.toSimpleGraph.Reachable p.1 (Sum.inl p.2.1) := fun hr =>
          (heatKernel_pos_of_reachable H.toSimpleGraph ht hr).ne' h0
        exact heatKernel_eq_zero_of_not_reachable _ _ (mt hreach.mpr hnr)
      · intro h0
        have hnr : ¬ H.toSimpleGraph.Reachable p.1 (Sum.inr p.2.2) := fun hr =>
          (heatKernel_pos_of_reachable H.toSimpleGraph ht hr).ne' h0
        exact heatKernel_eq_zero_of_not_reachable _ _ (mt hreach.mp hnr)
    dsimp [a, b]; rw [dif_pos he, dif_pos he]
    split_ifs <;> simp [div_eq_zero_iff, hn_pos.ne', hiff]
  have hsum_b : ∑ p ∈ S_idx, b p = M * (1 - rhoQuarter H t) := by
    have hb_eq : ∑ p ∈ S_idx, b p = mismatchA H t + mismatchC H t := by
      dsimp [S_idx]
      rw [Finset.sum_product]
      unfold mismatchA mismatchC
      rw [← mul_add, ← Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      -- Swap w to outer sum on RHS too
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K))) H.matchings :=
        fun i _ j _ hij => H.disjoint hij
      have hE_eq : H.edgeSet = Finset.univ.biUnion H.matchings := rfl
      have hLHS : ∑ w : X ⊕ Y, ∑ e ∈ H.edgeSet, b (w, e) =
          (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
            ∑ i : Fin K, ∑ w : X ⊕ Y, ∑ e ∈ H.matchings i,
              (if spinZ H i w = 1 then heatKernel H.toSimpleGraph t w (Sum.inr e.2)
               else heatKernel H.toSimpleGraph t w (Sum.inl e.1)) := by
        rw [Finset.mul_sum]
        have h1 : ∀ w : X ⊕ Y, ∑ e ∈ H.edgeSet, b (w, e) =
            ∑ i : Fin K, (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
              ∑ e ∈ H.matchings i,
                (if spinZ H i w = 1 then heatKernel H.toSimpleGraph t w (Sum.inr e.2)
                 else heatKernel H.toSimpleGraph t w (Sum.inl e.1)) := by
          intro w
          rw [hE_eq, Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he => ?_
          have he' : e ∈ H.edgeSet := H.mem_edgeSet.mpr ⟨i, he⟩
          dsimp [b]; rw [dif_pos he', hedgeColor_eq i e he]
          split_ifs <;> ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
      rw [hLHS, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun x w => heatKernel H.toSimpleGraph t w (Sum.inl x) * spinZ H i (Sum.inl x) * (1 - spinZ H i w))]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun y w => heatKernel H.toSimpleGraph t w (Sum.inr y) * (1 - spinZ H i (Sum.inr y)) * spinZ H i w)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rcases spinZ_zero_or_one H i w with hw | hw
      · -- spinZ H i w = 0: LHS = ∑_{e ∈ M_i} P_t(w, inl e.1), RHS = ∑_x P_t(w, inl x) * incInd(inl x)
        simp only [hw, zero_ne_one, ↓reduceIte, sub_zero, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
        have hfilt : ∑ x : X, heatKernel H.toSimpleGraph t w (Sum.inl x) * spinZ H i (Sum.inl x) =
            ∑ x ∈ Finset.univ.filter (fun x : X => ∃ y, (x, y) ∈ H.matchings i),
              heatKernel H.toSimpleGraph t w (Sum.inl x) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by
            by_cases hx : ∃ y, (x, y) ∈ H.matchings i <;> simp [spinZ, incInd, hx]
        rw [hfilt]
        refine (Finset.sum_bij (fun e _ => e.1)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, he⟩)
          (fun e₁ he₁ e₂ he₂ h => Prod.ext h (H.left_unique i e₁.1 e₁.2 e₂.2 he₁ (h ▸ he₂)))
          (fun x hx => ⟨(x, Classical.choose (Finset.mem_filter.mp hx).2),
            Classical.choose_spec (Finset.mem_filter.mp hx).2, rfl⟩)
          (fun _ _ => rfl))
      · -- spinZ H i w = 1: LHS = ∑_{e ∈ M_i} P_t(w, inr e.2), RHS = ∑_y P_t(w, inr y) * incInd(inr y)
        simp only [hw, ↓reduceIte, sub_self, mul_zero, Finset.sum_const_zero, zero_add, mul_one]
        have hfilt : ∑ y : Y, heatKernel H.toSimpleGraph t w (Sum.inr y) * (1 - spinZ H i (Sum.inr y)) =
            ∑ y ∈ Finset.univ.filter (fun y : Y => ∃ x, (x, y) ∈ H.matchings i),
              heatKernel H.toSimpleGraph t w (Sum.inr y) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => by
            by_cases hy : ∃ x, (x, y) ∈ H.matchings i <;> simp [spinZ, incInd, hy]
        rw [hfilt]
        refine (Finset.sum_bij (fun e _ => e.2)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1, he⟩)
          (fun e₁ he₁ e₂ he₂ h => Prod.ext (H.right_unique i e₁.1 e₂.1 e₁.2 he₁ (h ▸ he₂)) h)
          (fun y hy => ⟨(Classical.choose (Finset.mem_filter.mp hy).2, y),
            Classical.choose_spec (Finset.mem_filter.mp hy).2, rfl⟩)
          (fun _ _ => rfl))
    rw [hb_eq]; unfold rhoQuarter
    change mismatchA H t + mismatchC H t = M * (1 - (1 - (mismatchA H t + mismatchC H t) / M))
    field_simp [hM_pos.ne']; ring
  have hsum_ab : ∑ p ∈ S_idx, (a p + b p) = 2 * M := by
    dsimp [S_idx]
    rw [Finset.sum_product, Finset.sum_comm]
    have hinner : ∀ e ∈ H.edgeSet, ∑ w : X ⊕ Y, (a (w, e) + b (w, e)) =
        2 / (Fintype.card (X ⊕ Y) : ℝ) := by
      intro e he
      have hterm : ∀ w : X ⊕ Y, a (w, e) + b (w, e) =
          (heatKernel H.toSimpleGraph t w (Sum.inl e.1) +
           heatKernel H.toSimpleGraph t w (Sum.inr e.2)) / (Fintype.card (X ⊕ Y) : ℝ) := by
        intro w; dsimp [a, b]; rw [dif_pos he, dif_pos he]; split_ifs <;> ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
      have h1 : ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inl e.1) = 1 := by
        simp_rw [heatKernel_symm H.toSimpleGraph t _ (Sum.inl e.1)]
        exact heatKernel_row_sum H.toSimpleGraph t (Sum.inl e.1)
      have h2 : ∑ w : X ⊕ Y, heatKernel H.toSimpleGraph t w (Sum.inr e.2) = 1 := by
        simp_rw [heatKernel_symm H.toSimpleGraph t _ (Sum.inr e.2)]
        exact heatKernel_row_sum H.toSimpleGraph t (Sum.inr e.2)
      rw [h1, h2]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    dsimp [M]; ring
  have hsum_a : ∑ p ∈ S_idx, a p = M * (1 + rhoQuarter H t) := by
    rw [Finset.sum_add_distrib] at hsum_ab
    linarith
  have hA_pos : 0 < ∑ p ∈ S_idx, a p := by rw [hsum_a]; nlinarith
  have hB_pos : 0 < ∑ p ∈ S_idx, b p := by rw [hsum_b]; nlinarith
  have hineq := symm_log_sum_ineq S_idx a b ha_nn hb_nn hzero hA_pos hB_pos
  -- Match LHS of hineq with deriv condEntropy t
  have hderiv_eq : deriv (condEntropy H.toSimpleGraph) t =
      ∑ p ∈ S_idx, (a p - b p) * Real.log (a p / b p) := by
    rw [(hasDerivAt_condEntropy_bipartite H ht).deriv]
    dsimp [S_idx]
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    dsimp [a, b]; rw [dif_pos he, dif_pos he]
    split_ifs with hz
    · rw [div_div_div_cancel_right₀ hn_pos.ne']; ring
    · rw [div_div_div_cancel_right₀ hn_pos.ne']
      have hsymm : ∀ x y : ℝ, (y - x) * Real.log (y / x) = (x - y) * Real.log (x / y) := fun x y => by
        rw [← inv_div x y, Real.log_inv]; ring
      rw [hsymm]; ring
  rw [hderiv_eq]
  rw [hsum_a, hsum_b] at hineq
  have hrat : M * (1 + rhoQuarter H t) / (M * (1 - rhoQuarter H t)) =
      (1 + rhoQuarter H t) / (1 - rhoQuarter H t) :=
    mul_div_mul_left _ _ hM_pos.ne'
  rw [hrat] at hineq
  have hlhs : (M * (1 + rhoQuarter H t) - M * (1 - rhoQuarter H t)) *
      Real.log ((1 + rhoQuarter H t) / (1 - rhoQuarter H t)) =
      (K : ℝ) / 2 * phi (rhoQuarter H t) := by
    unfold phi
    have h4M : 4 * M = (K : ℝ) := by rw [hM]; ring
    rw [← h4M]; ring
  linarith

end SpinIdentities

/-! ## Section 4.2: Theorem 3 (`thm:finite-quarter`) -/

section FiniteQuarterTheorem

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {K : ℕ}

/-- Nonnegativity of conditional entropy `condEntropy G t ≥ 0` for all `t ≥ 0`. -/
lemma condEntropy_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ condEntropy G t := by
  unfold condEntropy
  rw [neg_mul, neg_nonneg]
  have hterm : ∀ w v : V,
      heatKernel G t w v * Real.log (heatKernel G t w v) ≤ 0 := fun w v => by
    have hp0 : 0 ≤ heatKernel G t w v := heatKernel_nonneg G ht w v
    have hp1 : heatKernel G t w v ≤ 1 := by
      have hrow := heatKernel_row_sum G t w
      have hle := Finset.single_le_sum (fun u _ => heatKernel_nonneg G ht w u) (Finset.mem_univ v)
      linarith
    rcases eq_or_lt_of_le hp0 with h0 | hpos
    · rw [← h0, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos hp0 (Real.log_nonpos hp0 hp1)
  have hsum : ∑ w : V, ∑ v : V, heatKernel G t w v * Real.log (heatKernel G t w v) ≤ 0 :=
    Finset.sum_nonpos fun w _ => Finset.sum_nonpos fun v _ => hterm w v
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum

/-- **Theorem 3** (`thm:finite-quarter`): Sharp non-asymptotic bound at `M = K/4`.
Every bipartite graph on `n` vertices decomposing into `K ≥ 16` edge-disjoint induced matchings
with `|E|/n = K/4` satisfies `n ≥ 2^{K/2}`, with strict inequality whenever `G` is not
`(K/2)`-regular. -/
theorem theorem_finite_quarter (H : BipartiteInducedMatchingGraph X Y K)
    [DecidableRel H.toSimpleGraph.Adj]
    (hK : 16 ≤ K) (hn : 0 < Fintype.card (X ⊕ Y))
    (hM : (H.edgeSet.card : ℝ) / (Fintype.card (X ⊕ Y) : ℝ) = (K : ℝ) / 4) :
    (2 : ℝ) ^ ((K : ℝ) / 2) ≤ (Fintype.card (X ⊕ Y) : ℝ) ∧
    ((¬ ∀ v : X ⊕ Y, (graphDeg H.toSimpleGraph v : ℝ) = (K : ℝ) / 2) →
      (2 : ℝ) ^ ((K : ℝ) / 2) < (Fintype.card (X ⊕ Y) : ℝ)) := by
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hn_pos : (0 : ℝ) < (Fintype.card (X ⊕ Y) : ℝ) := by exact_mod_cast hn
  set w : ℝ := degVarQuarter H
  have hw_nn : 0 ≤ w := by
    unfold w degVarQuarter
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => sq_nonneg _)
  haveI : Nonempty (X ⊕ Y) := Fintype.card_pos_iff.mp hn
  -- Step 1: Pointwise lower bound on H'(t) for all t > 0
  have hHprime_lb : ∀ t : ℝ, 0 < t →
      (K : ℝ) / 2 * phi (Real.exp (-2 * t)) +
        2 * w * (t * Real.exp (-2 * t) * phiDeriv (Real.exp (-2 * t)) -
          min t (1 / (K : ℝ)) * phiDeriv (Real.exp (-2 * t))) ≤
      deriv (condEntropy H.toSimpleGraph) t := by
    intro t ht
    set u : ℝ := Real.exp (-2 * t)
    have hu_pos : 0 < u := Real.exp_pos (-2 * t)
    have hu_lt1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    -- Term 1: (1/K) ∑_i ⟪f_i, P_t f_i⟫ ≥ u + (4w/K) t u
    have hterm1 : u + 4 * w / (K : ℝ) * (t * u) ≤
        (1 / (K : ℝ)) * ∑ i : Fin K, uInner (spinF H i) (heatKernel H.toSimpleGraph t *ᵥ spinF H i) := by
      let ν : Fin (Fintype.card (X ⊕ Y)) → ℝ := fun j =>
        (1 / (K : ℝ)) * (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
          ∑ i : Fin K, (∑ v : X ⊕ Y, spinF H i v * lapEigenvec H.toSimpleGraph j v) ^ 2
      have hν_nn : ∀ j ∈ (Finset.univ : Finset (Fin (Fintype.card (X ⊕ Y)))), 0 ≤ ν j := fun j _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have hν_sum : ∑ j : Fin (Fintype.card (X ⊕ Y)), ν j = 1 := by
        dsimp [ν]
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        have hf_norm : ∀ i : Fin K,
            (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
              ∑ j : Fin (Fintype.card (X ⊕ Y)),
                (∑ v : X ⊕ Y, spinF H i v * lapEigenvec H.toSimpleGraph j v) ^ 2 = 1 := fun i => by
          have h1 := uInner_spectral H.toSimpleGraph (spinF H i) (spinF H i)
          have h2 : uInner (spinF H i) (spinF H i) = 1 := by
            unfold uInner
            simp_rw [spinF_sq H i]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              one_div_mul_cancel hn_pos.ne']
          rw [h2] at h1
          simp_rw [sq]; exact h1.symm
        rw [Finset.mul_sum]
        simp_rw [hf_norm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, one_div_mul_cancel hK_pos.ne']
      have hν_mean : ∑ j : Fin (Fintype.card (X ⊕ Y)), ν j * lapEigenval H.toSimpleGraph j = 2 - 4 * w / (K : ℝ) := by
        dsimp [ν]
        have hstep : ∑ j : Fin (Fintype.card (X ⊕ Y)),
            (1 / (K : ℝ)) * (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
              (∑ i : Fin K, (∑ v : X ⊕ Y, spinF H i v * lapEigenvec H.toSimpleGraph j v) ^ 2) *
              lapEigenval H.toSimpleGraph j =
            (1 / (K : ℝ)) * ∑ i : Fin K, dirichlet H.toSimpleGraph (spinF H i) := by
          simp_rw [dirichlet_spectral]
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hstep, sum_dirichlet_spinF H hn hM]
        dsimp [w]; field_simp [hK_pos.ne']
      have hlhs_eq : (1 / (K : ℝ)) *
          ∑ i : Fin K, uInner (spinF H i) (heatKernel H.toSimpleGraph t *ᵥ spinF H i) =
          ∑ j : Fin (Fintype.card (X ⊕ Y)), ν j * Real.exp (-t * lapEigenval H.toSimpleGraph j) := by
        dsimp [ν]
        simp_rw [uInner_heatKernel_spectral]
        rw [Finset.mul_sum]
        have hstep : ∀ i : Fin K, (1 / (K : ℝ)) * ((1 / (Fintype.card (X ⊕ Y) : ℝ)) *
            ∑ j : Fin (Fintype.card (X ⊕ Y)), Real.exp (-t * lapEigenval H.toSimpleGraph j) *
              (∑ v : X ⊕ Y, spinF H i v * lapEigenvec H.toSimpleGraph j v) *
              (∑ v : X ⊕ Y, spinF H i v * lapEigenvec H.toSimpleGraph j v)) =
            ∑ j : Fin (Fintype.card (X ⊕ Y)),
              (1 / (K : ℝ)) * (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
                (∑ v : X ⊕ Y, spinF H i v * lapEigenvec H.toSimpleGraph j v) ^ 2 *
                Real.exp (-t * lapEigenval H.toSimpleGraph j) := fun i => by
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hlhs_eq]
      have hjensen := convexOn_exp.map_sum_le hν_nn hν_sum
        (fun j _ => Set.mem_univ (-t * lapEigenval H.toSimpleGraph j))
      simp only [smul_eq_mul] at hjensen
      have hsum_exp : ∑ j : Fin (Fintype.card (X ⊕ Y)), ν j * (-t * lapEigenval H.toSimpleGraph j) =
          -t * (2 - 4 * w / (K : ℝ)) := by
        have : ∀ j, ν j * (-t * lapEigenval H.toSimpleGraph j) =
            -t * (ν j * lapEigenval H.toSimpleGraph j) := fun j => by ring
        simp_rw [this, ← Finset.mul_sum, hν_mean]
      rw [hsum_exp] at hjensen
      have hexp_split : Real.exp (-t * (2 - 4 * w / (K : ℝ))) =
          u * Real.exp (4 * w / (K : ℝ) * t) := by
        dsimp [u]; rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split] at hjensen
      have hadd := Real.add_one_le_exp (4 * w / (K : ℝ) * t)
      have hmul := mul_le_mul_of_nonneg_left hadd hu_pos.le
      linarith
    -- Term 2: ⟪σ, P_t (L - K I) σ⟫ ≥ -4w min(t, 1/K)
    have hterm2 : -(4 * w * min t (1 / (K : ℝ))) ≤
        uInner bipartSpin
          (heatKernel H.toSimpleGraph t *ᵥ
            (laplacian H.toSimpleGraph *ᵥ bipartSpin - (K : ℝ) • bipartSpin)) := by
      let μ : Fin (Fintype.card (X ⊕ Y)) → ℝ := fun j =>
        (1 / (Fintype.card (X ⊕ Y) : ℝ)) *
          (∑ v : X ⊕ Y, bipartSpin v * lapEigenvec H.toSimpleGraph j v) ^ 2
      have hμ_nn : ∀ j, 0 ≤ μ j := fun j => mul_nonneg (by positivity) (sq_nonneg _)
      have hμ_mean : ∑ j : Fin (Fintype.card (X ⊕ Y)), μ j * lapEigenval H.toSimpleGraph j = (K : ℝ) := by
        have h1 : dirichlet H.toSimpleGraph bipartSpin =
            ∑ j : Fin (Fintype.card (X ⊕ Y)), μ j * lapEigenval H.toSimpleGraph j := by
          rw [dirichlet_spectral, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by dsimp [μ]; ring
        rw [← h1]
        unfold dirichlet uInner
        simp_rw [laplacian_mulVec_bipartSpin]
        have hsq : ∑ v : X ⊕ Y, bipartSpin v * (2 * (graphDeg H.toSimpleGraph v : ℝ) * bipartSpin v) =
            2 * ∑ v : X ⊕ Y, (graphDeg H.toSimpleGraph v : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by
            have := bipartSpin_sq v; nlinarith
        rw [hsq, sum_graphDeg_bipartite]
        have h4M : 4 * ((H.edgeSet.card : ℝ) / (Fintype.card (X ⊕ Y) : ℝ)) = (K : ℝ) := by
          rw [hM]; ring
        field_simp [hn_pos.ne'] at h4M ⊢; linarith
      have hμ_sum : ∑ j : Fin (Fintype.card (X ⊕ Y)), μ j = 1 := by
        have h1 := uInner_spectral H.toSimpleGraph bipartSpin bipartSpin
        have h2 : uInner (bipartSpin : X ⊕ Y → ℝ) bipartSpin = 1 := by
          unfold uInner
          simp_rw [bipartSpin_sq]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            one_div_mul_cancel hn_pos.ne']
        rw [h2] at h1
        dsimp [μ]; rw [← Finset.mul_sum]; simp_rw [sq]; exact h1.symm
      have hμ_cent : ∑ j : Fin (Fintype.card (X ⊕ Y)), μ j * (lapEigenval H.toSimpleGraph j - (K : ℝ)) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [hμ_mean, hμ_sum, one_mul, sub_self]
      have hμ_var : ∑ j : Fin (Fintype.card (X ⊕ Y)), μ j * (lapEigenval H.toSimpleGraph j - (K : ℝ)) ^ 2 = 4 * w := by
        set vec : X ⊕ Y → ℝ := laplacian H.toSimpleGraph *ᵥ bipartSpin - (K : ℝ) • bipartSpin
        have h1 : uInner vec vec = 4 * w := by
          unfold uInner w degVarQuarter
          rw [← mul_assoc, mul_comm 4 _, mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hvec : vec v = (2 * (graphDeg H.toSimpleGraph v : ℝ) - (K : ℝ)) * bipartSpin v := by
            dsimp [vec]; rw [laplacian_mulVec_bipartSpin]; ring
          rw [hvec]
          have hsq := bipartSpin_sq v
          nlinarith
        have h2 : uInner vec vec =
            ∑ j : Fin (Fintype.card (X ⊕ Y)), μ j * (lapEigenval H.toSimpleGraph j - (K : ℝ)) ^ 2 := by
          rw [uInner_spectral H.toSimpleGraph vec vec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : ∑ v : X ⊕ Y, vec v * lapEigenvec H.toSimpleGraph j v =
              (lapEigenval H.toSimpleGraph j - (K : ℝ)) *
                ∑ v : X ⊕ Y, bipartSpin v * lapEigenvec H.toSimpleGraph j v := by
            have hL : ∑ v : X ⊕ Y, (laplacian H.toSimpleGraph *ᵥ bipartSpin) v * lapEigenvec H.toSimpleGraph j v =
                lapEigenval H.toSimpleGraph j * ∑ v : X ⊕ Y, bipartSpin v * lapEigenvec H.toSimpleGraph j v := by
              have hsym : ∑ v : X ⊕ Y, lapEigenvec H.toSimpleGraph j v * (laplacian H.toSimpleGraph *ᵥ bipartSpin) v =
                  ∑ v : X ⊕ Y, (laplacian H.toSimpleGraph *ᵥ lapEigenvec H.toSimpleGraph j) v * bipartSpin v := by
                have := laplacian_dotProduct_symm H.toSimpleGraph (lapEigenvec H.toSimpleGraph j) bipartSpin
                simpa [dotProduct, mul_comm] using this.symm
              have hcomm1 : ∑ v : X ⊕ Y, (laplacian H.toSimpleGraph *ᵥ bipartSpin) v * lapEigenvec H.toSimpleGraph j v =
                  ∑ v : X ⊕ Y, lapEigenvec H.toSimpleGraph j v * (laplacian H.toSimpleGraph *ᵥ bipartSpin) v :=
                Finset.sum_congr rfl fun v _ => mul_comm _ _
              rw [hcomm1, hsym, laplacian_mulVec_eigenvec]
              simp only [Pi.smul_apply, smul_eq_mul]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => by ring
            have hsub : ∑ v : X ⊕ Y, vec v * lapEigenvec H.toSimpleGraph j v =
                (∑ v : X ⊕ Y, (laplacian H.toSimpleGraph *ᵥ bipartSpin) v * lapEigenvec H.toSimpleGraph j v) -
                (K : ℝ) * ∑ v : X ⊕ Y, bipartSpin v * lapEigenvec H.toSimpleGraph j v := by
              dsimp [vec]
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
                mul_assoc, ← Finset.mul_sum]
            rw [hsub, hL]; ring
          rw [hj]; dsimp [μ]; ring
        linarith
      -- Express ⟪σ, P_t (L - K I) σ⟫ spectrally
      have hspec : uInner bipartSpin
          (heatKernel H.toSimpleGraph t *ᵥ
            (laplacian H.toSimpleGraph *ᵥ bipartSpin - (K : ℝ) • bipartSpin)) =
          ∑ j : Fin (Fintype.card (X ⊕ Y)), μ j *
            (Real.exp (-t * lapEigenval H.toSimpleGraph j) - Real.exp (-t * (K : ℝ))) *
            (lapEigenval H.toSimpleGraph j - (K : ℝ)) := by
        have hlin : heatKernel H.toSimpleGraph t *ᵥ
            (laplacian H.toSimpleGraph *ᵥ (bipartSpin : X ⊕ Y → ℝ) - (K : ℝ) • (bipartSpin : X ⊕ Y → ℝ)) =
            heatKernel H.toSimpleGraph t *ᵥ (laplacian H.toSimpleGraph *ᵥ bipartSpin) -
            (K : ℝ) • (heatKernel H.toSimpleGraph t *ᵥ bipartSpin) := by
          ext v
          simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            mul_sub, Finset.sum_sub_distrib]
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
        rw [hlin]
        have hsub : uInner bipartSpin
            (heatKernel H.toSimpleGraph t *ᵥ (laplacian H.toSimpleGraph *ᵥ bipartSpin) -
              (K : ℝ) • (heatKernel H.toSimpleGraph t *ᵥ bipartSpin)) =
            uInner bipartSpin (heatKernel H.toSimpleGraph t *ᵥ (laplacian H.toSimpleGraph *ᵥ bipartSpin)) -
            (K : ℝ) * uInner bipartSpin (heatKernel H.toSimpleGraph t *ᵥ bipartSpin) := by
          unfold uInner
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
          have : ∑ v : X ⊕ Y, bipartSpin v * ((K : ℝ) * (heatKernel H.toSimpleGraph t *ᵥ bipartSpin) v) =
              (K : ℝ) * ∑ v : X ⊕ Y, bipartSpin v * (heatKernel H.toSimpleGraph t *ᵥ bipartSpin) v := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
          rw [this]; ring
        rw [hsub, uInner_heatKernel_laplacian_spectral, uInner_heatKernel_spectral]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        have h0 : ∑ j : Fin (Fintype.card (X ⊕ Y)), μ j * Real.exp (-t * (K : ℝ)) *
            (lapEigenval H.toSimpleGraph j - (K : ℝ)) = 0 := by
          have : ∀ j, μ j * Real.exp (-t * (K : ℝ)) * (lapEigenval H.toSimpleGraph j - (K : ℝ)) =
              Real.exp (-t * (K : ℝ)) * (μ j * (lapEigenval H.toSimpleGraph j - (K : ℝ))) := fun j => by ring
          simp_rw [this, ← Finset.mul_sum, hμ_cent, mul_zero]
        rw [← sub_zero (∑ j, _), ← h0, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by dsimp [μ]; ring
      rw [hspec]
      have hterm_ge : ∀ j : Fin (Fintype.card (X ⊕ Y)),
          -(min t (1 / (K : ℝ)) * (μ j * (lapEigenval H.toSimpleGraph j - (K : ℝ)) ^ 2)) ≤
          μ j * (Real.exp (-t * lapEigenval H.toSimpleGraph j) - Real.exp (-t * (K : ℝ))) *
            (lapEigenval H.toSimpleGraph j - (K : ℝ)) := fun j => by
        have hsec := lemma_app_finite_a (lapEigenval_nonneg H.toSimpleGraph j) ht hK_pos
        have habs : |(Real.exp (-t * lapEigenval H.toSimpleGraph j) - Real.exp (-t * (K : ℝ))) *
            (lapEigenval H.toSimpleGraph j - (K : ℝ))| ≤
            min t (1 / (K : ℝ)) * (lapEigenval H.toSimpleGraph j - (K : ℝ)) ^ 2 := by
          rw [abs_mul]
          calc |Real.exp (-t * lapEigenval H.toSimpleGraph j) - Real.exp (-t * (K : ℝ))| *
                |lapEigenval H.toSimpleGraph j - (K : ℝ)|
              ≤ (|lapEigenval H.toSimpleGraph j - (K : ℝ)| * min t (1 / (K : ℝ))) *
                |lapEigenval H.toSimpleGraph j - (K : ℝ)| :=
                mul_le_mul_of_nonneg_right hsec (abs_nonneg _)
            _ = min t (1 / (K : ℝ)) * |lapEigenval H.toSimpleGraph j - (K : ℝ)| ^ 2 := by ring
            _ = min t (1 / (K : ℝ)) * (lapEigenval H.toSimpleGraph j - (K : ℝ)) ^ 2 := by rw [sq_abs]
        have hlo := (abs_le.mp habs).1
        have hmul := mul_le_mul_of_nonneg_left hlo (hμ_nn j)
        linarith
      calc -(4 * w * min t (1 / (K : ℝ)))
          = -(min t (1 / (K : ℝ)) * (4 * w)) := by ring
        _ = -(min t (1 / (K : ℝ)) * ∑ j, μ j * (lapEigenval H.toSimpleGraph j - (K : ℝ)) ^ 2) := by
            rw [hμ_var]
        _ = ∑ j, -(min t (1 / (K : ℝ)) * (μ j * (lapEigenval H.toSimpleGraph j - (K : ℝ)) ^ 2)) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        _ ≤ ∑ j, μ j * (Real.exp (-t * lapEigenval H.toSimpleGraph j) - Real.exp (-t * (K : ℝ))) *
              (lapEigenval H.toSimpleGraph j - (K : ℝ)) :=
            Finset.sum_le_sum fun j _ => hterm_ge j
    -- Combine Term 1 + Term 2 to lower-bound ρ(t)
    have hrho_lb : u + 4 * w / (K : ℝ) * (t * u - min t (1 / (K : ℝ))) ≤ rhoQuarter H t := by
      have hKrho := K_mul_rhoQuarter H hn hK1 hM t
      have h1 : (K : ℝ) * (u + 4 * w / (K : ℝ) * (t * u)) ≤
          ∑ i : Fin K, uInner (spinF H i) (heatKernel H.toSimpleGraph t *ᵥ spinF H i) := by
        have hmul := mul_le_mul_of_nonneg_left hterm1 hK_pos.le
        have hrhs : (K : ℝ) * ((1 / (K : ℝ)) *
            ∑ i : Fin K, uInner (spinF H i) (heatKernel H.toSimpleGraph t *ᵥ spinF H i)) =
            ∑ i : Fin K, uInner (spinF H i) (heatKernel H.toSimpleGraph t *ᵥ spinF H i) := by
          field_simp [hK_pos.ne']
        linarith
      have hK_eq : (K : ℝ) * (u + 4 * w / (K : ℝ) * (t * u - min t (1 / (K : ℝ)))) =
          (K : ℝ) * (u + 4 * w / (K : ℝ) * (t * u)) - 4 * w * min t (1 / (K : ℝ)) := by
        field_simp [hK_pos.ne']; ring
      have hK_le : (K : ℝ) * (u + 4 * w / (K : ℝ) * (t * u - min t (1 / (K : ℝ)))) ≤
          (K : ℝ) * rhoQuarter H t := by linarith
      exact le_of_mul_le_mul_left hK_le hK_pos
    -- Apply supporting tangent of φ at u
    obtain ⟨hrho_lo, hrho_hi⟩ := rhoQuarter_mem_Ioo H hn hK1 hM ht
    have htang := phi_ge_tangent ⟨hrho_lo, hrho_hi⟩ ⟨by linarith, hu_lt1⟩
    have hphiDeriv_pos := (lemma_app_finite_b ht).1
    have hphi_lb : phi u + phiDeriv u * (4 * w / (K : ℝ) * (t * u - min t (1 / (K : ℝ)))) ≤
        phi (rhoQuarter H t) := by
      have h1 : phiDeriv u * (4 * w / (K : ℝ) * (t * u - min t (1 / (K : ℝ)))) ≤
          phiDeriv u * (rhoQuarter H t - u) :=
        mul_le_mul_of_nonneg_left (by linarith) hphiDeriv_pos.le
      linarith
    have hH := condEntropy_deriv_ge_phi H hn hK1 hM ht
    have hmul := mul_le_mul_of_nonneg_left hphi_lb (by positivity : (0 : ℝ) ≤ (K : ℝ) / 2)
    have hident : (K : ℝ) / 2 * (phi u + phiDeriv u * (4 * w / (K : ℝ) * (t * u - min t (1 / (K : ℝ))))) =
        (K : ℝ) / 2 * phi u + 2 * w * (t * u * phiDeriv u - min t (1 / (K : ℝ)) * phiDeriv u) := by
      field_simp [hK_pos.ne']; ring
    linarith
  -- Step 2: Integrate over (0, ∞) via compact intervals [ε, T]
  have hval1 := integral_phi_exp
  have hval2 := integral_t_exp_phiDeriv
  have hint1 : IntegrableOn (fun t : ℝ => phi (Real.exp (-2 * t))) (Set.Ioi 0) := by
    by_contra hnot
    have h0 := integral_undef hnot
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hint2 : IntegrableOn (fun t : ℝ => t * Real.exp (-2 * t) * phiDeriv (Real.exp (-2 * t))) (Set.Ioi 0) := by
    by_contra hnot
    have h0 := integral_undef hnot
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  obtain ⟨hint3, hle3_1, hle3_2, hlt3⟩ := lemma_app_finite_d hK
  let f : ℝ → ℝ := fun t =>
    (K : ℝ) / 2 * phi (Real.exp (-2 * t)) +
      2 * w * (t * Real.exp (-2 * t) * phiDeriv (Real.exp (-2 * t)) -
        min t (1 / (K : ℝ)) * phiDeriv (Real.exp (-2 * t)))
  have hint23 : IntegrableOn
      (fun t : ℝ => t * Real.exp (-2 * t) * phiDeriv (Real.exp (-2 * t)) -
        min t (1 / (K : ℝ)) * phiDeriv (Real.exp (-2 * t))) (Set.Ioi 0) :=
    hint2.sub hint3
  have hf_int : IntegrableOn f (Set.Ioi 0) :=
    (hint1.const_mul ((K : ℝ) / 2)).add (hint23.const_mul (2 * w))
  have hf_eval : ∫ t in Set.Ioi (0 : ℝ), f t =
      (K : ℝ) / 2 * Real.log 2 +
        2 * w * (Real.log 2 / 2 -
          ∫ t in Set.Ioi (0 : ℝ), min t (1 / (K : ℝ)) * phiDeriv (Real.exp (-2 * t))) := by
    dsimp [f]
    rw [integral_add (hint1.const_mul _) (hint23.const_mul _),
      integral_const_mul, integral_const_mul, integral_sub hint2 hint3, hval1, hval2]
  -- For every 0 < ε < T, ∫_{ε}^{T} f ≤ log n
  have hinterval_le : ∀ ε T : ℝ, 0 < ε → ε ≤ T →
      ∫ t in ε..T, f t ≤ Real.log (Fintype.card (X ⊕ Y) : ℝ) := by
    intro ε T hε hεT
    have hcont_H := condEntropy_bipartite_deriv_continuousOn H (a := ε) (b := T) hε
    have hFTC : ∫ t in ε..T, deriv (condEntropy H.toSimpleGraph) t =
        condEntropy H.toSimpleGraph T - condEntropy H.toSimpleGraph ε := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
        ((Set.uIcc_of_le hεT).symm ▸ hcont_H).intervalIntegrable
      intro t ht
      rw [Set.uIcc_of_le hεT] at ht
      have hd := hasDerivAt_condEntropy_bipartite H (lt_of_lt_of_le hε ht.1)
      rw [hd.deriv]; exact hd
    have hf_int_uIcc : IntervalIntegrable f volume ε T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hεT]
      exact hf_int.mono_set (fun t ht => lt_trans hε ht.1)
    have hmono : ∫ t in ε..T, f t ≤ ∫ t in ε..T, deriv (condEntropy H.toSimpleGraph) t :=
      intervalIntegral.integral_mono_on hεT hf_int_uIcc
        ((Set.uIcc_of_le hεT).symm ▸ hcont_H).intervalIntegrable
        (fun t ht => hHprime_lb t (lt_of_lt_of_le hε ht.1))
    have hH_ub := condEntropy_le_log_card H.toSimpleGraph (le_trans hε.le hεT)
    have hH_lb := condEntropy_nonneg H.toSimpleGraph hε.le
    linarith
  -- Pass to the limit T → ∞ then ε ↓ 0 to get ∫_{Ioi 0} f ≤ log n
  have hIoi_le : ∫ t in Set.Ioi (0 : ℝ), f t ≤ Real.log (Fintype.card (X ⊕ Y) : ℝ) := by
    have hIoi_eps : ∀ ε : ℝ, 0 < ε →
        ∫ t in Set.Ioi ε, f t ≤ Real.log (Fintype.card (X ⊕ Y) : ℝ) := by
      intro ε hε
      have hf_eps : IntegrableOn f (Set.Ioi ε) := hf_int.mono_set (Set.Ioi_subset_Ioi hε.le)
      have htend := intervalIntegral_tendsto_integral_Ioi ε hf_eps tendsto_id
      exact le_of_tendsto htend (eventually_atTop.mpr ⟨ε, fun T hT => hinterval_le ε T hε hT⟩)
    have htend0 : Tendsto (fun ε : ℝ => ∫ t in Set.Ioi ε, f t) (𝓝[>] 0)
        (𝓝 (∫ t in Set.Ioi (0 : ℝ), f t)) := by
      have hsplit : ∀ ε : ℝ, 0 < ε →
          ∫ t in Set.Ioi ε, f t = (∫ t in Set.Ioi (0 : ℝ), f t) - ∫ t in (0 : ℝ)..ε, f t := by
        intro ε hε
        have hu : Set.Ioi (0 : ℝ) = Set.Ioc 0 ε ∪ Set.Ioi ε := (Set.Ioc_union_Ioi_eq_Ioi hε.le).symm
        have hdisj : Disjoint (Set.Ioc (0 : ℝ) ε) (Set.Ioi ε) := Set.Ioc_disjoint_Ioi_same
        have h1 : IntegrableOn f (Set.Ioc 0 ε) := hf_int.mono_set Set.Ioc_subset_Ioi_self
        have h2 : IntegrableOn f (Set.Ioi ε) := hf_int.mono_set (Set.Ioi_subset_Ioi hε.le)
        have hsum := setIntegral_union hdisj measurableSet_Ioi h1 h2
        rw [← hu, ← intervalIntegral.integral_of_le hε.le] at hsum
        linarith
      have hcont_int : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, f t) (Set.Icc 0 1) := by
        have hint01 : IntervalIntegrable f volume 0 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
          exact hf_int.mono_set Set.Ioc_subset_Ioi_self
        have hc := intervalIntegral.continuousOn_primitive_interval' hint01
          (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1))
        rwa [Set.uIcc_of_le zero_le_one] at hc
      have hlim0 : Tendsto (fun x => ∫ t in (0 : ℝ)..x, f t) (𝓝[>] 0) (𝓝 0) := by
        have hc0 : Tendsto (fun x => ∫ t in (0 : ℝ)..x, f t) (𝓝[Set.Icc 0 1] 0)
            (𝓝 (∫ t in (0 : ℝ)..(0 : ℝ), f t)) := hcont_int 0 ⟨le_rfl, zero_le_one⟩
        rw [intervalIntegral.integral_same] at hc0
        rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
        exact hc0.mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
      have hsub : Tendsto (fun x => (∫ t in Set.Ioi (0 : ℝ), f t) - ∫ t in (0 : ℝ)..x, f t)
          (𝓝[>] 0) (𝓝 (∫ t in Set.Ioi (0 : ℝ), f t)) := by
        simpa using tendsto_const_nhds.sub hlim0
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hsplit ε (Set.mem_Ioi.mp hε)).symm
    exact le_of_tendsto htend0 (eventually_nhdsWithin_of_forall hIoi_eps)
  -- Step 3: Conclude log n ≥ (K/2) log 2, strict when w > 0
  have hmargin : 0 < Real.log 2 / 2 -
      ∫ t in Set.Ioi (0 : ℝ), min t (1 / (K : ℝ)) * phiDeriv (Real.exp (-2 * t)) := by
    linarith
  have hlog_ge : (K : ℝ) / 2 * Real.log 2 ≤ Real.log (Fintype.card (X ⊕ Y) : ℝ) := by
    have : 0 ≤ 2 * w * (Real.log 2 / 2 -
        ∫ t in Set.Ioi (0 : ℝ), min t (1 / (K : ℝ)) * phiDeriv (Real.exp (-2 * t))) := by
      positivity
    linarith [hf_eval, hIoi_le]
  have hpow_eq : (2 : ℝ) ^ ((K : ℝ) / 2) = Real.exp ((K : ℝ) / 2 * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  constructor
  · rw [hpow_eq, ← Real.exp_log hn_pos]
    exact Real.exp_le_exp.mpr hlog_ge
  · intro hnotreg
    have hw_pos : 0 < w := by
      rcases lt_or_eq_of_le hw_nn with hpos | heq
      · exact hpos
      · exfalso; apply hnotreg; intro v
        have hsum0 : ∑ u : X ⊕ Y, ((graphDeg H.toSimpleGraph u : ℝ) - (K : ℝ) / 2) ^ 2 = 0 := by
          unfold w degVarQuarter at heq
          rcases mul_eq_zero.mp heq.symm with h1 | h2
          · exfalso; exact (one_div_pos.mpr hn_pos).ne' h1
          · exact h2
        have hv0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => sq_nonneg _)).mp hsum0 v (Finset.mem_univ v)
        linarith [sq_eq_zero_iff.mp hv0]
    have hlog_gt : (K : ℝ) / 2 * Real.log 2 < Real.log (Fintype.card (X ⊕ Y) : ℝ) := by
      have : 0 < 2 * w * (Real.log 2 / 2 -
          ∫ t in Set.Ioi (0 : ℝ), min t (1 / (K : ℝ)) * phiDeriv (Real.exp (-2 * t))) := by
        positivity
      linarith [hf_eval, hIoi_le]
    rw [hpow_eq, ← Real.exp_log hn_pos]
    exact Real.exp_lt_exp.mpr hlog_gt

end FiniteQuarterTheorem

/-! ## Section 4.3: Corollary 1 (`cor:fhs`) — Sharp `(N/4, K)`-RS Graph Bound & Hypercube `Q_d` -/

/-- **Corollary 1(a)** (`cor:fhs` bipartite): Every bipartite `(N/4, K)`-RS graph on `N` vertices
with `K ≥ 16` satisfies `K ≤ 2 log₂ N`. -/
theorem corollary_fhs_bipartite {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {r K : ℕ}
    (H : BipartiteRSGraph X Y r K) (hK : 16 ≤ K)
    (hN : 0 < Fintype.card (X ⊕ Y))
    (hr : (r : ℝ) = (Fintype.card (X ⊕ Y) : ℝ) / 4) :
    (K : ℝ) ≤ 2 * (Real.log (Fintype.card (X ⊕ Y) : ℝ) / Real.log 2) := by
  classical
  have hN_pos : (0 : ℝ) < (Fintype.card (X ⊕ Y) : ℝ) := by exact_mod_cast hN
  have hM : (H.toBipartiteInducedMatchingGraph.edgeSet.card : ℝ) / (Fintype.card (X ⊕ Y) : ℝ) = (K : ℝ) / 4 := by
    have hcard : H.toBipartiteInducedMatchingGraph.edgeSet.card = K * r := by
      rw [H.toBipartiteInducedMatchingGraph.card_edgeSet]
      simp_rw [H.card_eq]
      simp
    rw [hcard, Nat.cast_mul, hr]
    field_simp [hN_pos.ne']
  have hge := (theorem_finite_quarter H.toBipartiteInducedMatchingGraph hK hN hM).1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hge
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  have h1 : (K : ℝ) * Real.log 2 ≤ 2 * Real.log (Fintype.card (X ⊕ Y) : ℝ) := by linarith
  rw [mul_div_assoc', le_div_iff₀ hlog2]
  linarith

/-- **Corollary 1(b)** (`cor:fhs` general): Every `(N/4, K)`-RS graph on `N` vertices with
`K ≥ 16` satisfies `K ≤ 2 log₂ N + 2`, without any regularity assumption. -/
theorem corollary_fhs_general {V : Type*} [Fintype V] [DecidableEq V] {r K : ℕ}
    (G : RSGraph V r K) (hK : 16 ≤ K) (hN : 0 < Fintype.card V)
    (hr : (r : ℝ) = (Fintype.card V : ℝ) / 4) :
    (K : ℝ) ≤ 2 * (Real.log (Fintype.card V : ℝ) / Real.log 2) + 2 := by
  let H := G.bipartiteDoubleCover
  have hN2 : 0 < Fintype.card (V ⊕ V) := by
    rw [Fintype.card_sum]; omega
  have hcard : (Fintype.card (V ⊕ V) : ℝ) = 2 * (Fintype.card V : ℝ) := by
    rw [Fintype.card_sum]; push_cast; ring
  have hr2 : ((2 * r : ℕ) : ℝ) = (Fintype.card (V ⊕ V) : ℝ) / 4 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, hr, hcard]; ring
  have hbip := corollary_fhs_bipartite H hK hN2 hr2
  rw [hcard] at hbip
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_mul (by norm_num) hN_pos.ne'] at hbip
  have : 2 * ((Real.log 2 + Real.log (Fintype.card V : ℝ)) / Real.log 2) =
      2 * (Real.log (Fintype.card V : ℝ) / Real.log 2) + 2 := by
    field_simp [hlog2.ne']; ring
  linarith

/-- Parity of a Boolean vector `x : Fin d → Bool`. -/
def boolParity {d : ℕ} (x : Fin d → Bool) : Bool :=
  (Finset.univ.filter fun i : Fin d => x i = true).card % 2 == 1

/-- Flipping coordinate `i` changes `boolParity`. -/
lemma boolParity_update_not {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    boolParity (Function.update x i (!x i)) = !boolParity x := by
  classical
  let S := Finset.univ.filter fun j : Fin d => x j = true
  let S' := Finset.univ.filter fun j : Fin d => Function.update x i (!x i) j = true
  have hcard : S'.card = if x i = true then S.card - 1 else S.card + 1 := by
    by_cases hxi : x i = true
    · have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩
      have hS' : S' = S.erase i := by
        ext j; simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hji : j = i
        · subst hji; simp [hxi]
        · simp [Function.update_of_ne hji, hji]
      rw [if_pos hxi, hS', Finset.card_erase_of_mem hi]
    · have hi : i ∉ S := by simp [S, hxi]
      have hS' : S' = insert i S := by
        ext j; simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hji : j = i
        · subst hji; simp [Bool.eq_false_iff.mpr hxi]
        · simp [Function.update_of_ne hji, hji]
      rw [if_neg hxi, hS', Finset.card_insert_of_notMem hi]
  unfold boolParity
  change (S'.card % 2 == 1) = !(S.card % 2 == 1)
  rw [hcard]
  by_cases hxi : x i = true
  · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩⟩
    rw [if_pos hxi]
    rcases Nat.mod_two_eq_zero_or_one S.card with h | h
    · have h1 : (S.card - 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : (S.card - 1) % 2 = 0 := by omega
      simp [h, h1]
  · rw [if_neg hxi]
    rcases Nat.mod_two_eq_zero_or_one S.card with h | h
    · have h1 : (S.card + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : (S.card + 1) % 2 = 0 := by omega
      simp [h, h1]

/-- Even-parity Boolean vectors in `{0, 1}^d`. -/
abbrev EvenCube (d : ℕ) := {x : Fin d → Bool // boolParity x = false}
/-- Odd-parity Boolean vectors in `{0, 1}^d`. -/
abbrev OddCube (d : ℕ) := {x : Fin d → Bool // boolParity x = true}

lemma card_evenCube_eq (d : ℕ) (hd : 1 ≤ d) : Fintype.card (EvenCube d) = 2 ^ (d - 1) := by
  classical
  have hbij : Fintype.card (EvenCube d) = Fintype.card (OddCube d) := by
    let i0 : Fin d := ⟨0, by omega⟩
    refine Fintype.card_congr
      { toFun := fun x => ⟨Function.update x.1 i0 (!x.1 i0), by
          rw [boolParity_update_not, x.2]; rfl⟩
        invFun := fun y => ⟨Function.update y.1 i0 (!y.1 i0), by
          rw [boolParity_update_not, y.2]; rfl⟩
        left_inv := fun x => Subtype.ext (by ext j; by_cases h : j = i0 <;> simp [Function.update, h])
        right_inv := fun y => Subtype.ext (by ext j; by_cases h : j = i0 <;> simp [Function.update, h]) }
  have hsum : Fintype.card (EvenCube d) + Fintype.card (OddCube d) = 2 ^ d := by
    have htot := Fintype.card_subtype_compl (fun x : Fin d → Bool => boolParity x = false)
    have hodd : Fintype.card {x : Fin d → Bool // ¬ boolParity x = false} = Fintype.card (OddCube d) :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun x => by cases boolParity x <;> simp)
    rw [hodd] at htot
    have hle : Fintype.card (EvenCube d) ≤ Fintype.card (Fin d → Bool) := Fintype.card_subtype_le _
    have hall : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
    dsimp only [EvenCube, OddCube] at htot hle ⊢
    omega
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  omega

lemma card_oddCube_eq (d : ℕ) (hd : 1 ≤ d) : Fintype.card (OddCube d) = 2 ^ (d - 1) := by
  classical
  have hbij : Fintype.card (EvenCube d) = Fintype.card (OddCube d) := by
    let i0 : Fin d := ⟨0, by omega⟩
    refine Fintype.card_congr
      { toFun := fun x => ⟨Function.update x.1 i0 (!x.1 i0), by
          rw [boolParity_update_not, x.2]; rfl⟩
        invFun := fun y => ⟨Function.update y.1 i0 (!y.1 i0), by
          rw [boolParity_update_not, y.2]; rfl⟩
        left_inv := fun x => Subtype.ext (by ext j; by_cases h : j = i0 <;> simp [Function.update, h])
        right_inv := fun y => Subtype.ext (by ext j; by_cases h : j = i0 <;> simp [Function.update, h]) }
  rw [← hbij, card_evenCube_eq d hd]

/-- The even-parity hypercube PDA `(2j, 2^{j-1}, 2^{j-2}, 2^{j-1})` for `j ≥ 2`
(Yan–Cheng–Tang–Chen `q = 2, m = j - 1`).
Rows are `EvenCube j`, symbols are `OddCube j`, columns are `Fin j × Bool`.
In column `(i, b)`: row `x` gets symbol `x ⊕ e_i` if `x_i = b`, and `*` otherwise. -/
noncomputable def evenParityHypercubePDA (j : ℕ) (hj : 2 ≤ j) :
    PDA (2 * j) (2 ^ (j - 1)) (2 ^ (j - 2)) (2 ^ (j - 1)) := by
  classical
  let eR : Fin (2 ^ (j - 1)) ≃ EvenCube j :=
    Fintype.equivOfCardEq (by simp [card_evenCube_eq j (by omega)])
  let eS : Fin (2 ^ (j - 1)) ≃ OddCube j :=
    Fintype.equivOfCardEq (by simp [card_oddCube_eq j (by omega)])
  let eC : Fin (2 * j) ≃ Fin j × Bool :=
    Fintype.equivOfCardEq (by simp [mul_comm])
  let flip : EvenCube j → Fin j → OddCube j := fun x i =>
    ⟨Function.update x.1 i (!x.1 i), by rw [boolParity_update_not, x.2]; rfl⟩
  let entryFun : Fin (2 ^ (j - 1)) → Fin (2 * j) → Option (Fin (2 ^ (j - 1))) := fun r c =>
    let x := eR r
    let ib := eC c
    if x.1 ib.1 = ib.2 then some (eS.symm (flip x ib.1)) else none
  have hZ_lt : 2 ^ (j - 2) < 2 ^ (j - 1) := by
    have hpow : 2 ^ (j - 1) = 2 * 2 ^ (j - 2) := by
      rw [← pow_succ', show j - 2 + 1 = j - 1 by omega]
    have hpos : 0 < 2 ^ (j - 2) := by positivity
    omega
  refine
    { hK := by omega
      hF := by positivity
      hS := by positivity
      hZ := hZ_lt
      entry := entryFun
      surj := fun s => by
        let i0 : Fin j := ⟨0, by omega⟩
        let y := eS s
        let x : EvenCube j := ⟨Function.update y.1 i0 (!y.1 i0), by
          rw [boolParity_update_not, y.2]; rfl⟩
        refine ⟨eR.symm x, eC.symm (i0, x.1 i0), ?_⟩
        simp only [entryFun, eR.apply_symm_apply, eC.apply_symm_apply, ↓reduceIte]
        congr 1
        have hfl : flip x i0 = y := by
          apply Subtype.ext; ext t
          dsimp [flip, x]
          by_cases ht : t = i0
          · subst ht; simp [Function.update]
          · simp [Function.update, ht]
        rw [hfl, eS.symm_apply_apply]
      c1 := ?_
      c2 := ?_ }
  · intro c
    set ib := eC c
    have hcard : (Finset.univ.filter fun r : Fin (2 ^ (j - 1)) => entryFun r c = none).card =
        (Finset.univ.filter fun x : EvenCube j => x.1 ib.1 ≠ ib.2).card := by
      refine Finset.card_bij (fun r _ => eR r)
        (fun r hr => by
          have h := (Finset.mem_filter.mp hr).2
          simp only [entryFun] at h
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => ?_⟩
          have h' : (eR r).1 (eC c).1 = (eC c).2 := heq
          simp [h'] at h)
        (fun r₁ _ r₂ _ h => eR.injective h)
        (fun x hx => ⟨eR.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hne := (Finset.mem_filter.mp hx).2
          simp [entryFun, ib, hne]⟩, eR.apply_symm_apply x⟩)
    rw [hcard]
    -- Bijection between {x ∈ EvenCube j | x_i ≠ b} and {x ∈ EvenCube j | x_i = b}
    -- by flipping coordinate i and another coordinate i' ≠ i!
    have hex_ne : ∃ i' : Fin j, i' ≠ ib.1 := by
      by_cases h0 : (⟨0, by omega⟩ : Fin j) = ib.1
      · exact ⟨⟨1, by omega⟩, fun h => by
          have := congrArg Fin.val (h.trans h0.symm); norm_num at this⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    obtain ⟨i', hi'⟩ := hex_ne
    let swap2 : EvenCube j → EvenCube j := fun x =>
      let x1 := Function.update x.1 ib.1 (!x.1 ib.1)
      let x2 := Function.update x1 i' (!x1 i')
      ⟨x2, by rw [boolParity_update_not, boolParity_update_not, x.2]; rfl⟩
    have hswap2_invol : ∀ x : EvenCube j, swap2 (swap2 x) = x := fun x => by
      apply Subtype.ext; ext t
      dsimp [swap2]
      by_cases ht1 : t = i'
      · subst ht1; simp [Function.update, hi']
      · by_cases ht2 : t = ib.1
        · subst ht2; simp [Function.update, Ne.symm hi']
        · simp [Function.update, ht1, ht2]
    have hswap2_flip : ∀ x : EvenCube j, (swap2 x).1 ib.1 = !x.1 ib.1 := fun x => by
      dsimp [swap2]; simp [Function.update, Ne.symm hi']
    have hhalf : (Finset.univ.filter fun x : EvenCube j => x.1 ib.1 ≠ ib.2).card =
        (Finset.univ.filter fun x : EvenCube j => x.1 ib.1 = ib.2).card := by
      refine Finset.card_bij (fun x _ => swap2 x)
        (fun x hx => by
          have hne := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hswap2_flip]
          cases hx1 : x.1 ib.1 <;> cases hb : ib.2 <;> simp_all)
        (fun x₁ _ x₂ _ h => by
          have := congrArg swap2 h; rwa [hswap2_invol, hswap2_invol] at this)
        (fun y hy => ⟨swap2 y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have heq := (Finset.mem_filter.mp hy).2
          rw [hswap2_flip, heq]; cases ib.2 <;> simp⟩, hswap2_invol y⟩)
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (EvenCube j)))
      (p := fun x : EvenCube j => x.1 ib.1 = ib.2)
    rw [Finset.card_univ, card_evenCube_eq j (by omega)] at htot
    have hpow : 2 ^ (j - 1) = 2 * 2 ^ (j - 2) := by
      rw [← pow_succ', show j - 2 + 1 = j - 1 by omega]
    have hne_eq : (Finset.univ.filter fun x : EvenCube j => ¬ x.1 ib.1 = ib.2).card =
        (Finset.univ.filter fun x : EvenCube j => x.1 ib.1 ≠ ib.2).card := rfl
    omega
  · intro r₁ c₁ r₂ c₂ s hne h1 h2
    simp only [entryFun] at h1 h2
    split_ifs at h1 with hx1
    split_ifs at h2 with hx2
    have hs1 : flip (eR r₁) (eC c₁).1 = eS s := by
      have := Option.some.inj h1; exact eS.symm.injective (this.trans (eS.symm_apply_apply s).symm)
    have hs2 : flip (eR r₂) (eC c₂).1 = eS s := by
      have := Option.some.inj h2; exact eS.symm.injective (this.trans (eS.symm_apply_apply s).symm)
    have hfl : flip (eR r₁) (eC c₁).1 = flip (eR r₂) (eC c₂).1 := hs1.trans hs2.symm
    have hc_ne : c₁ ≠ c₂ := by
      intro hceq; subst hceq
      have hr_eq : eR r₁ = eR r₂ := by
        apply Subtype.ext; ext t
        have ht := congrFun (congrArg Subtype.val hfl) t
        dsimp [flip] at ht
        by_cases hti : t = (eC c₁).1
        · subst hti; simp [Function.update] at ht
          cases h1' : (eR r₁).1 (eC c₁).1 <;> cases h2' : (eR r₂).1 (eC c₁).1 <;> simp_all
        · simp [Function.update, hti] at ht; exact ht
      exact hne (Prod.ext (eR.injective hr_eq) rfl)
    -- Compare Hamming distance: flip(x1, i1) = flip(x2, i2)
    have hi_ne : (eC c₁).1 ≠ (eC c₂).1 := by
      intro hieq
      have hbe : (eC c₁).2 ≠ (eC c₂).2 := fun hb =>
        hc_ne (eC.injective (Prod.ext hieq hb))
      have ht := congrFun (congrArg Subtype.val hfl) (eC c₁).1
      dsimp [flip] at ht
      rw [← hieq] at ht
      simp only [Function.update_self] at ht
      rw [hx1, hieq, hx2] at ht
      cases (eC c₁).2 <;> cases (eC c₂).2 <;> simp_all
    -- At coordinate i2: (eR r₁) i2 = (flip (eR r₁) i1) i2 = (flip (eR r₂) i2) i2 = !(eR r₂) i2 = !b2 ≠ b2
    have hr1_c2 : (eR r₁).1 (eC c₂).1 ≠ (eC c₂).2 := by
      have ht := congrFun (congrArg Subtype.val hfl) (eC c₂).1
      dsimp [flip] at ht
      rw [Function.update_of_ne (Ne.symm hi_ne), Function.update_self, hx2] at ht
      rw [ht]; cases (eC c₂).2 <;> simp
    have hr2_c1 : (eR r₂).1 (eC c₁).1 ≠ (eC c₁).2 := by
      have ht := congrFun (congrArg Subtype.val hfl) (eC c₁).1
      dsimp [flip] at ht
      rw [Function.update_self, Function.update_of_ne hi_ne, hx1] at ht
      rw [← ht]; cases (eC c₁).2 <;> simp
    have hr_ne : r₁ ≠ r₂ := by
      intro hreq; subst hreq; exact hr1_c2 hx2
    refine ⟨hr_ne, hc_ne, ?_, ?_⟩
    · simp [entryFun, hr1_c2]
    · simp [entryFun, hr2_c1]

/-- **Corollary 1(c)** (`cor:fhs` equality): For every `d ≥ 8`, the hypercube `Q_d`
(`N = 2^d` vertices, `K = 2d` matchings of size `2^{d-2} = N/4`) attains equality
`K = 2 log₂ N` as a bipartite `(N/4, K)`-RS graph. -/
theorem corollary_fhs_hypercube_equality (d : ℕ) (hd : 8 ≤ d) :
    ∃ (H : BipartiteRSGraph (Fin (2 ^ (d - 1))) (Fin (2 ^ (d - 1))) (2 ^ (d - 2)) (2 * d)),
      Fintype.card (Fin (2 ^ (d - 1)) ⊕ Fin (2 ^ (d - 1))) = 2 ^ d ∧
      ((2 ^ (d - 2) : ℕ) : ℝ) = (Fintype.card (Fin (2 ^ (d - 1)) ⊕ Fin (2 ^ (d - 1))) : ℝ) / 4 ∧
      ((2 * d : ℕ) : ℝ) =
        2 * (Real.log (Fintype.card (Fin (2 ^ (d - 1)) ⊕ Fin (2 ^ (d - 1))) : ℝ) / Real.log 2) := by
  let P := evenParityHypercubePDA d (by omega)
  have hFZ : 2 ^ (d - 1) - 2 ^ (d - 2) = 2 ^ (d - 2) := by
    have : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
      conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ, mul_comm]
    omega
  let H0 := P.toBipartiteRSGraph
  let H : BipartiteRSGraph (Fin (2 ^ (d - 1))) (Fin (2 ^ (d - 1))) (2 ^ (d - 2)) (2 * d) :=
    { toBipartiteInducedMatchingGraph := H0.toBipartiteInducedMatchingGraph
      hr := by positivity
      ht := by omega
      card_eq := fun i => by rw [H0.card_eq i, hFZ] }
  have hN : Fintype.card (Fin (2 ^ (d - 1)) ⊕ Fin (2 ^ (d - 1))) = 2 ^ d := by
    rw [Fintype.card_sum, Fintype.card_fin]
    conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  refine ⟨H, hN, ?_, ?_⟩
  · rw [hN]
    have hpow : (2 ^ d : ℕ) = 4 * 2 ^ (d - 2) := by
      conv_lhs => rw [show d = (d - 2) + 2 by omega]
      rw [pow_add]; ring
    rw [hpow]; push_cast; ring
  · rw [hN, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]
    push_cast; ring

/-! ## Section 4.4: Corollary 2 (`cor:exact-half`) — Exact `F^*_{1/2, 1}(K)` -/

/-- Helper: Deleting arbitrary edges from a `BipartiteInducedMatchingGraph` preserves
edge-disjointness, matching uniqueness, and inducedness. -/
noncomputable def BipartiteInducedMatchingGraph.deleteEdges {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {K : ℕ}
    (H : BipartiteInducedMatchingGraph X Y K) (E' : Finset (X × Y)) :
    BipartiteInducedMatchingGraph X Y K where
  matchings := fun i => H.matchings i ∩ E'
  disjoint := fun _ _ hij => (H.disjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left
  left_unique := fun i x y₁ y₂ h1 h2 =>
    H.left_unique i x y₁ y₂ (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
  right_unique := fun i x₁ x₂ y h1 h2 =>
    H.right_unique i x₁ x₂ y (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
  induced := fun i j x₁ y₁ x₂ y₂ h1 h2 hcross =>
    H.induced i j x₁ y₁ x₂ y₂ (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
      (Finset.mem_inter.mp hcross).1

lemma BipartiteInducedMatchingGraph.deleteEdges_edgeSet {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {K : ℕ}
    (H : BipartiteInducedMatchingGraph X Y K) (E' : Finset (X × Y)) (hE' : E' ⊆ H.edgeSet) :
    (H.deleteEdges E').edgeSet = E' := by
  ext e
  rw [BipartiteInducedMatchingGraph.mem_edgeSet]
  constructor
  · rintro ⟨i, hi⟩; exact (Finset.mem_inter.mp hi).2
  · intro he
    obtain ⟨i, hi⟩ := H.mem_edgeSet.mp (hE' he)
    exact ⟨i, Finset.mem_inter.mpr ⟨hi, he⟩⟩

/-- Helper: Padding the `Y` side of a `BipartiteInducedMatchingGraph` from `Fin S` to `Fin S'`
(with `S ≤ S'`) by isolated vertices. -/
noncomputable def BipartiteInducedMatchingGraph.padRight {K F S S' : ℕ}
    (H : BipartiteInducedMatchingGraph (Fin F) (Fin S) K) (hS : S ≤ S') :
    BipartiteInducedMatchingGraph (Fin F) (Fin S') K where
  matchings := fun i => (H.matchings i).image (fun p => (p.1, Fin.castLE hS p.2))
  disjoint := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨p1, hp1, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨p2, hp2, hEq⟩
    have hp : p1 = p2 := Prod.ext (congrArg Prod.fst hEq).symm
      (Fin.castLE_injective hS (congrArg Prod.snd hEq).symm)
    subst hp
    exact Finset.disjoint_left.mp (H.disjoint hij) hp1 hp2
  left_unique := by
    intro i x y₁ y₂ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨p1, hp1, heq1⟩
    rcases Finset.mem_image.mp h2 with ⟨p2, hp2, heq2⟩
    have hx1 : p1.1 = x := congrArg Prod.fst heq1
    have hx2 : p2.1 = x := congrArg Prod.fst heq2
    have hy1 : Fin.castLE hS p1.2 = y₁ := congrArg Prod.snd heq1
    have hy2 : Fin.castLE hS p2.2 = y₂ := congrArg Prod.snd heq2
    have hpy : p1.2 = p2.2 := H.left_unique i x p1.2 p2.2 (hx1 ▸ hp1) (hx2 ▸ hp2)
    rw [← hy1, ← hy2, hpy]
  right_unique := by
    intro i x₁ x₂ y h1 h2
    rcases Finset.mem_image.mp h1 with ⟨p1, hp1, heq1⟩
    rcases Finset.mem_image.mp h2 with ⟨p2, hp2, heq2⟩
    have hx1 : p1.1 = x₁ := congrArg Prod.fst heq1
    have hx2 : p2.1 = x₂ := congrArg Prod.fst heq2
    have hy1 : Fin.castLE hS p1.2 = y := congrArg Prod.snd heq1
    have hy2 : Fin.castLE hS p2.2 = y := congrArg Prod.snd heq2
    have hpy : p1.2 = p2.2 := Fin.castLE_injective hS (hy1.trans hy2.symm)
    have hpx : p1.1 = p2.1 := H.right_unique i p1.1 p2.1 p1.2 hp1 (hpy ▸ hp2)
    rw [← hx1, ← hx2, hpx]
  induced := by
    intro i j x₁ y₁ x₂ y₂ h1 h2 hcross
    rcases Finset.mem_image.mp h1 with ⟨p1, hp1, heq1⟩
    rcases Finset.mem_image.mp h2 with ⟨p2, hp2, heq2⟩
    rcases Finset.mem_image.mp hcross with ⟨p3, hp3, heq3⟩
    have hx1 : p1.1 = x₁ := congrArg Prod.fst heq1
    have hy1 : Fin.castLE hS p1.2 = y₁ := congrArg Prod.snd heq1
    have hx2 : p2.1 = x₂ := congrArg Prod.fst heq2
    have hy2 : Fin.castLE hS p2.2 = y₂ := congrArg Prod.snd heq2
    have hx3 : p3.1 = x₁ := congrArg Prod.fst heq3
    have hy3 : Fin.castLE hS p3.2 = y₂ := congrArg Prod.snd heq3
    have hp3_eq : p3 = (p1.1, p2.2) := Prod.ext (hx3.trans hx1.symm)
      (Fin.castLE_injective hS (hy3.trans hy2.symm))
    exact H.induced i j p1.1 p1.2 p2.1 p2.2 hp1 hp2 (hp3_eq ▸ hp3)

lemma BipartiteInducedMatchingGraph.padRight_card {K F S S' : ℕ}
    (H : BipartiteInducedMatchingGraph (Fin F) (Fin S) K) (hS : S ≤ S') :
    (H.padRight hS).edgeSet.card = H.edgeSet.card := by
  have heq : (H.padRight hS).edgeSet = H.edgeSet.image (fun p => (p.1, Fin.castLE hS p.2)) := by
    ext e
    rw [BipartiteInducedMatchingGraph.mem_edgeSet, Finset.mem_image]
    constructor
    · rintro ⟨i, hi⟩
      rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
      exact ⟨p, H.mem_edgeSet.mpr ⟨i, hp⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      rcases H.mem_edgeSet.mp hp with ⟨i, hi⟩
      exact ⟨i, Finset.mem_image.mpr ⟨p, hi, rfl⟩⟩
  rw [heq]
  refine Finset.card_image_of_injective _ fun p1 p2 h =>
    Prod.ext (Prod.mk.inj h).1 (Fin.castLE_injective hS (Prod.mk.inj h).2)

/-- Upper bound for Corollary 2: `F^*_{1/2, 1}(K) ≤ 2^{⌈K/2⌉ - 1}` for all `K ≥ 4`. -/
lemma FStar_half_one_le (K : ℕ) (hK : 4 ≤ K) :
    FStar (1 / 2) 1 K ≤ (2 ^ ((K + 1) / 2 - 1) : ℕ) := by
  set j := (K + 1) / 2
  have hj : 2 ≤ j := by omega
  have hK2j : K ≤ 2 * j := by omega
  let P0 := evenParityHypercubePDA j hj
  obtain ⟨S', hS'_le, ⟨P⟩⟩ := P0.restrictColumns (by omega) hK2j
  apply FStar_le_of_hasPDA
  refine ⟨by positivity, 2 ^ (j - 2), S', ⟨P⟩, ?_, ?_⟩
  · have hpow : (2 ^ (j - 1) : ℝ) = 2 * (2 ^ (j - 2) : ℝ) := by
      have : 2 ^ (j - 1) = 2 * 2 ^ (j - 2) := by
        conv_lhs => rw [show j - 1 = (j - 2) + 1 by omega, pow_succ, mul_comm]
      exact_mod_cast this
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (j - 2) := by positivity
    rw [div_le_iff₀ (by positivity)]
    linarith [hpow]
  · have hS'_leR : (S' : ℝ) ≤ ((2 ^ (j - 1) : ℕ) : ℝ) := by exact_mod_cast hS'_le
    exact (div_le_one (by positivity)).mpr hS'_leR

/-- Lower bound for Corollary 2 (even `K ≥ 16`): `2^{K/2 - 1} ≤ F^*_{1/2, 1}(K)`. -/
lemma FStar_half_one_ge_even {K : ℕ} (hK : 16 ≤ K) (heven : Even K) :
    ((2 ^ (K / 2 - 1) : ℕ) : ENat) ≤ FStar (1 / 2) 1 K := by
  classical
  apply le_FStar_of_forall
  intro F hHas
  rcases hHas with ⟨hF, Z, S, ⟨P⟩, hZ, hS⟩
  have hF_pos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF
  have hS_le : S ≤ F := by
    rw [div_le_one hF_pos] at hS; exact_mod_cast hS
  have h2Z : 2 * Z ≤ F := by
    rw [div_le_iff₀ hF_pos] at hZ
    have : (2 * Z : ℝ) ≤ (F : ℝ) := by linarith
    exact_mod_cast this
  let H0 := P.toBipartiteRSGraph.toBipartiteInducedMatchingGraph
  let H1 := H0.padRight hS_le
  have hE1_card : H1.edgeSet.card = K * (F - Z) := by
    rw [H0.padRight_card, H0.card_edgeSet]
    have hc : ∀ i : Fin K, (H0.matchings i).card = F - Z := P.toBipartiteRSGraph.card_eq
    simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have htarget_le : K / 2 * F ≤ H1.edgeSet.card := by
    rw [hE1_card]
    rcases heven with ⟨m, rfl⟩
    have hm : (m + m) / 2 = m := by omega
    rw [hm]
    have h2 : F ≤ 2 * (F - Z) := by omega
    calc m * F ≤ m * (2 * (F - Z)) := Nat.mul_le_mul_left m h2
      _ = (m + m) * (F - Z) := by ring
  obtain ⟨E', hE'_sub, hE'_card⟩ := Finset.exists_subset_card_eq htarget_le
  let H2 := H1.deleteEdges E'
  have hn : 0 < Fintype.card (Fin F ⊕ Fin F) := by rw [Fintype.card_sum, Fintype.card_fin]; omega
  have hM : (H2.edgeSet.card : ℝ) / (Fintype.card (Fin F ⊕ Fin F) : ℝ) = (K : ℝ) / 4 := by
    have hcard_E2 : H2.edgeSet.card = K / 2 * F := by
      rw [H1.deleteEdges_edgeSet E' hE'_sub]; exact hE'_card
    rw [hcard_E2, Fintype.card_sum, Fintype.card_fin]
    rcases heven with ⟨m, rfl⟩
    have hm : (m + m) / 2 = m := by omega
    rw [hm]; push_cast
    field_simp [hF_pos.ne']; ring
  have hthm := (theorem_finite_quarter H2 hK hn hM).1
  rw [Fintype.card_sum, Fintype.card_fin] at hthm
  rcases heven with ⟨m, rfl⟩
  have hm : (m + m) / 2 = m := by omega
  have hpow : (2 : ℝ) ^ (((m + m : ℕ) : ℝ) / 2) = 2 * ((2 ^ (m - 1) : ℕ) : ℝ) := by
    have h1 : (((m + m : ℕ) : ℝ) / 2) = (m : ℝ) := by push_cast; ring
    rw [h1, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow] at hthm
  have hF_ge : ((2 ^ (m - 1) : ℕ) : ℝ) ≤ (F : ℝ) := by
    have h2F : ((F + F : ℕ) : ℝ) = 2 * (F : ℝ) := by push_cast; ring
    linarith
  have hF_ge_nat : 2 ^ (m - 1) ≤ F := by exact_mod_cast hF_ge
  rw [hm]
  exact ENat.natCast_le_natCast.mpr hF_ge_nat

/-- **Corollary 2(a)** (`cor:exact-half` even): For every even integer `K ≥ 16`,
`F^*_{1/2, 1}(K) = 2^{K/2 - 1}`. -/
theorem corollary_exact_half_even {K : ℕ} (hK : 16 ≤ K) (heven : Even K) :
    FStar (1 / 2) 1 K = ((2 ^ (K / 2 - 1) : ℕ) : ENat) := by
  apply le_antisymm
  · have h1 := FStar_half_one_le K (by omega)
    rcases heven with ⟨m, rfl⟩
    have h2 : (m + m + 1) / 2 = (m + m) / 2 := by omega
    rwa [h2] at h1
  · exact FStar_half_one_ge_even hK heven

/-- **Corollary 2(b)** (`cor:exact-half` odd): For every odd integer `K ≥ 17`,
`2^{K/2 - 1} - 1 ≤ F^*_{1/2, 1}(K) ≤ 2^{(K - 1)/2}`. -/
theorem corollary_exact_half_odd {K : ℕ} (hK : 17 ≤ K) (hodd : Odd K) :
    (∀ F : ℕ, HasPDA (1 / 2) 1 K F → (2 : ℝ) ^ ((K : ℝ) / 2 - 1) - 1 ≤ (F : ℝ)) ∧
    FStar (1 / 2) 1 K ≤ ((2 ^ ((K - 1) / 2) : ℕ) : ENat) := by
  classical
  constructor
  · intro F hHas
    rcases hHas with ⟨hF, Z, S, ⟨P⟩, hZ, hS⟩
    have hF_pos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF
    have hS_le : S ≤ F := by
      rw [div_le_one hF_pos] at hS; exact_mod_cast hS
    have h2Z : 2 * Z ≤ F := by
      rw [div_le_iff₀ hF_pos] at hZ
      have : (2 * Z : ℝ) ≤ (F : ℝ) := by linarith
      exact_mod_cast this
    let H0 := P.toBipartiteRSGraph.toBipartiteInducedMatchingGraph
    have hE0_card : H0.edgeSet.card = K * (F - Z) := by
      rw [H0.card_edgeSet]
      have hc : ∀ i : Fin K, (H0.matchings i).card = F - Z := P.toBipartiteRSGraph.card_eq
      simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    by_cases hFeven : Even F
    · -- Even F: pad Y to F, delete edges to K * (F / 2)
      let H1 := H0.padRight hS_le
      have htarget_le : K * (F / 2) ≤ H1.edgeSet.card := by
        rw [H0.padRight_card, hE0_card]
        rcases hFeven with ⟨m, rfl⟩
        have hm : (m + m) / 2 = m := by omega
        rw [hm]
        exact Nat.mul_le_mul_left K (by omega)
      obtain ⟨E', hE'_sub, hE'_card⟩ := Finset.exists_subset_card_eq htarget_le
      let H2 := H1.deleteEdges E'
      have hn : 0 < Fintype.card (Fin F ⊕ Fin F) := by rw [Fintype.card_sum, Fintype.card_fin]; omega
      have hM : (H2.edgeSet.card : ℝ) / (Fintype.card (Fin F ⊕ Fin F) : ℝ) = (K : ℝ) / 4 := by
        rw [show H2.edgeSet.card = K * (F / 2) from by rw [H1.deleteEdges_edgeSet E' hE'_sub]; exact hE'_card,
          Fintype.card_sum, Fintype.card_fin]
        rcases hFeven with ⟨m, rfl⟩
        have hm : (m + m) / 2 = m := by omega
        rw [hm]; push_cast
        have hm_pos : (0 : ℝ) < (m : ℝ) := by
          have : 0 < m := by omega
          exact_mod_cast this
        field_simp [hm_pos.ne']; ring
      have hthm := (theorem_finite_quarter H2 (by omega) hn hM).1
      rw [Fintype.card_sum, Fintype.card_fin] at hthm
      have hpow : (2 : ℝ) ^ ((K : ℝ) / 2) = 2 * (2 : ℝ) ^ ((K : ℝ) / 2 - 1) := by
        conv_lhs => rw [show (K : ℝ) / 2 = ((K : ℝ) / 2 - 1) + 1 by ring]
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
      rw [hpow] at hthm
      push_cast at hthm; linarith
    · -- Odd F: pad Y to F + 2, delete edges to K * ((F + 1) / 2)
      have hFodd : F % 2 = 1 := by
        rcases Nat.even_or_odd F with he | ⟨m, rfl⟩
        · exact False.elim (hFeven he)
        · omega
      have hS_le2 : S ≤ F + 2 := by omega
      let H1 := H0.padRight hS_le2
      have htarget_le : K * ((F + 1) / 2) ≤ H1.edgeSet.card := by
        rw [H0.padRight_card, hE0_card]
        exact Nat.mul_le_mul_left K (by omega)
      obtain ⟨E', hE'_sub, hE'_card⟩ := Finset.exists_subset_card_eq htarget_le
      let H2 := H1.deleteEdges E'
      have hn : 0 < Fintype.card (Fin F ⊕ Fin (F + 2)) := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
      have hM : (H2.edgeSet.card : ℝ) / (Fintype.card (Fin F ⊕ Fin (F + 2)) : ℝ) = (K : ℝ) / 4 := by
        rw [show H2.edgeSet.card = K * ((F + 1) / 2) from by rw [H1.deleteEdges_edgeSet E' hE'_sub]; exact hE'_card,
          Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
        have hF1 : 2 * ((F + 1) / 2) = F + 1 := by omega
        have hF1R : 2 * (((F + 1) / 2 : ℕ) : ℝ) = (F : ℝ) + 1 := by exact_mod_cast hF1
        push_cast
        have hden : (F : ℝ) + ((F : ℝ) + 2) ≠ 0 := by linarith
        field_simp [hden]
        linarith
      have hthm := (theorem_finite_quarter H2 (by omega) hn hM).1
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hthm
      have hpow : (2 : ℝ) ^ ((K : ℝ) / 2) = 2 * (2 : ℝ) ^ ((K : ℝ) / 2 - 1) := by
        conv_lhs => rw [show (K : ℝ) / 2 = ((K : ℝ) / 2 - 1) + 1 by ring]
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
      rw [hpow] at hthm
      push_cast at hthm; linarith
  · have h1 := FStar_half_one_le K (by omega)
    rcases hodd with ⟨m, rfl⟩
    have h2 : (2 * m + 1 + 1) / 2 - 1 = (2 * m + 1 - 1) / 2 := by omega
    rwa [h2] at h1

end InfoTheory.PaperProofs.CodedCachingSubpacketizationBounds
