import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.Definitions
import InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCyclesSupport.HierarchyDuality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Lemma 3, Theorem 2, and Corollary 1: Operator Exclusivity & Linear-POVM Bounds on `\beta_*(G)`

Formalizes:
- `lemma_excl` (Lemma 3, Cabello–Severini–Winter operator exclusivity):
  `\sum_{x \in V} P_x \preceq \vartheta(G) I_d`.
- `theorem_linear_povm` (Theorem 2):
  Clique-complement linear-POVM bound on `\beta_*(G)`.
- `lovaszTheta_srg`: Lovász's Hoffman equality `\vartheta(G) = -v s / (k - s)` for strongly regular graphs.
- `corollary_beta_families_a`–`d` (Corollary 1):
  Exact `\beta_*(\overline{C_{2k+1}}) = 2 < \vartheta(\overline{C_{2k+1}})`,
  `\beta_*(\overline{\mathrm{Pet}}) \le 30/13 < 5/2`,
  `\beta_*(Q^-(5,q)) \le q^2(q+1)(q^3+1)/(q^3+q^2+q-1) < q^3+1`,
  and `\beta_*(\mathrm{McL}) \le 825/16 < 55`.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles

open InfoTheory

/-! ## Lemma 3: Cabello–Severini–Winter Operator Exclusivity -/

/-- Lemma 3 (Cabello–Severini–Winter): If `{P_x}_{x ∈ V}` are orthogonal projections on `ℂ^d`
    with `P_x P_y = 0` for all `{x,y} ∈ E(G)`, then `∑_x P_x ⪯ ϑ(G) I_d`. -/
theorem lemma_excl {V : Type*} [Fintype V] {d : ℕ} (G : SimpleGraph V)
    (P : V → Matrix (Fin d) (Fin d) ℂ)
    (hH : ∀ x, (P x).IsHermitian)
    (hI : ∀ x, P x * P x = P x)
    (hO : ∀ x y, G.Adj x y → P x * P y = 0) :
    (((lovaszTheta G : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ x : V, P x).PosSemidef := by
  by_cases hne : Nonempty V
  · have hHerm : (((lovaszTheta G : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ x : V, P x).IsHermitian := by
      refine Matrix.IsHermitian.sub ?_ (isHermitian_sum Finset.univ P (fun x _ => hH x))
      change (((lovaszTheta G : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun v => ?_⟩
    have him_0 : (star v ⬝ᵥ ((((lovaszTheta G : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        ∑ x : V, P x).mulVec v)).im = 0 := by
      let M := ((lovaszTheta G : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ x : V, P x
      change M.IsHermitian at hHerm
      have hstar : star (star v ⬝ᵥ M.mulVec v) = star v ⬝ᵥ M.mulVec v := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        have hMji : star (M j i) = M i j := by
          have := congrFun (congrFun hHerm.eq i) j
          simpa [Matrix.conjTranspose_apply] using this
        rw [hMji]; ring
      have h := congrArg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    rw [Complex.le_def]
    refine ⟨?_, by rw [Complex.zero_im, him_0]⟩
    have hre : (star v ⬝ᵥ ((((lovaszTheta G : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        ∑ x : V, P x).mulVec v)).re =
        lovaszTheta G * (∑ i : Fin d, ‖v i‖ ^ 2) - ∑ x : V, (star v ⬝ᵥ (P x).mulVec v).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      congr 1; congr 1
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      congr 1; funext i
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [Complex.zero_re, hre, sub_nonneg]
    -- Show `∑_x Re ⟨v | P_x | v⟩ ≤ t * ‖v‖^2` for every feasible `t` of `lovaszTheta G`
    have hbound : ∀ t ∈ { t : ℝ | ∃ (r : ℕ) (u : V → Fin r → ℝ) (c : Fin r → ℝ),
        IsOrthonormalRep G r u ∧ (∑ i : Fin r, (c i) ^ 2 = 1) ∧
        (∀ x : V, (∑ i : Fin r, c i * u x i) ≠ 0 ∧ 1 / (∑ i : Fin r, c i * u x i) ^ 2 ≤ t) },
        ∑ x : V, (star v ⬝ᵥ (P x).mulVec v).re ≤ t * (∑ i : Fin d, ‖v i‖ ^ 2) := by
      rintro t ⟨r, u, c, hu, hc, ht⟩
      obtain ⟨v0⟩ := hne
      have ht_pos : 0 < t := lt_of_lt_of_le (div_pos one_pos (sq_pos_of_ne_zero (ht v0).1)) (ht v0).2
      let Q : V → Matrix (Fin (r * d)) (Fin (r * d)) ℂ := fun x => rankOneKron (u x) (P x)
      have hQ_herm : ∀ x, (Q x).IsHermitian := fun x =>
        (rankOneKron_posSemidef (u x) (posSemidef_of_herm_idemp (hH x) (hI x))).isHermitian
      have hQ_idemp : ∀ x, Q x * Q x = Q x := fun x => by
        simp only [Q, rankOneKron_mul_rankOneKron]
        have hsq : ∑ k : Fin r, u x k * u x k = 1 := by
          simpa [sq] using hu.1 x
        rw [hsq, Complex.ofReal_one, one_smul, hI x]
        rfl
      have hQ_ortho : ∀ x y : V, x ≠ y → Q x * Q y = 0 := fun x y hxy => by
        simp only [Q, rankOneKron_mul_rankOneKron]
        by_cases hadj : G.Adj x y
        · rw [hO x y hadj]; ext a b; simp
        · rw [hu.2 x y hxy hadj]; simp
      have hQ_le : (1 - ∑ x : V, Q x).PosSemidef :=
        sum_ortho_proj_le_one Finset.univ Q (fun x _ => hQ_herm x) (fun x _ => hQ_idemp x)
          (fun x _ y _ hxy => hQ_ortho x y hxy)
      let w : Fin (r * d) → ℂ := fun a =>
        let p := finProdFinEquiv.symm a
        (c p.1 : ℂ) * v p.2
      have hw_le := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ_le).2 w)).1
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
        Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] at hw_le
      have hww : (star w ⬝ᵥ w).re = ∑ i : Fin d, ‖v i‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, w, Complex.re_sum]
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
        have h1 : ∀ k : Fin r, ∑ i : Fin d, (((c k : ℂ) * (starRingEnd ℂ) (v i)) * ((c k : ℂ) * v i)).re =
            (c k) ^ 2 * ∑ i : Fin d, ‖v i‖ ^ 2 := by
          intro k
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          have h2 : ((c k : ℂ) * (starRingEnd ℂ) (v i)) * ((c k : ℂ) * v i) =
              (((c k) ^ 2 : ℝ) : ℂ) * (v i * (starRingEnd ℂ) (v i)) := by
            push_cast [sq]; ring
          rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        simp_rw [h1, ← Finset.sum_mul, hc, one_mul]
      have hQw : ∀ x : V, (star w ⬝ᵥ (Q x).mulVec w).re =
          (∑ k : Fin r, c k * u x k) ^ 2 * (star v ⬝ᵥ (P x).mulVec v).re := by
        intro x
        have h1 : star w ⬝ᵥ (Q x).mulVec w =
            (((∑ k : Fin r, c k * u x k) ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (P x).mulVec v) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, w, Q, rankOneKron, Matrix.of_apply]
          rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
          simp only [Equiv.symm_apply_apply]
          have hinner : ∀ (k : Fin r) (i : Fin d),
              ∑ b : Fin (r * d), ((u x k * u x (finProdFinEquiv.symm b).1 : ℝ) : ℂ) *
                P x i (finProdFinEquiv.symm b).2 *
                ((c (finProdFinEquiv.symm b).1 : ℂ) * v (finProdFinEquiv.symm b).2) =
              ((u x k * ∑ l : Fin r, c l * u x l : ℝ) : ℂ) * ∑ j : Fin d, P x i j * v j := by
            intro k i
            rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
            simp only [Equiv.symm_apply_apply, Complex.ofReal_mul, Complex.ofReal_sum,
              Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro l _
            ring
          simp_rw [hinner, star_mul', Complex.star_def, Complex.conj_ofReal]
          have houter : ∑ k : Fin r, ∑ i : Fin d,
              ((c k : ℂ) * (starRingEnd ℂ) (v i)) *
                (((u x k * ∑ l : Fin r, c l * u x l : ℝ) : ℂ) * ∑ j : Fin d, P x i j * v j) =
              (((∑ k : Fin r, c k * u x k) ^ 2 : ℝ) : ℂ) *
                ∑ i : Fin d, (starRingEnd ℂ) (v i) * ∑ j : Fin d, P x i j * v j := by
            rw [Finset.sum_comm, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [sq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro k _
            simp only [Complex.ofReal_mul, Complex.ofReal_sum]
            ring
          exact houter
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [Complex.zero_re, hww] at hw_le
      simp_rw [hQw] at hw_le
      have hdiv : ∑ x : V, (star v ⬝ᵥ (P x).mulVec v).re / t ≤ ∑ i : Fin d, ‖v i‖ ^ 2 := by
        calc ∑ x : V, (star v ⬝ᵥ (P x).mulVec v).re / t
            ≤ ∑ x : V, (∑ k : Fin r, c k * u x k) ^ 2 * (star v ⬝ᵥ (P x).mulVec v).re := by
              apply Finset.sum_le_sum; intro x _
              have hnn : 0 ≤ (star v ⬝ᵥ (P x).mulVec v).re :=
                (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
                  (posSemidef_of_herm_idemp (hH x) (hI x))).2 v)).1
              have hcu : 1 / t ≤ (∑ k : Fin r, c k * u x k) ^ 2 := by
                have h1 := (ht x).2
                have h2 : 0 < (∑ k : Fin r, c k * u x k) ^ 2 := sq_pos_of_ne_zero (ht x).1
                rw [div_le_iff₀ h2] at h1
                rw [div_le_iff₀ ht_pos]; linarith
              calc (star v ⬝ᵥ (P x).mulVec v).re / t
                  = (1 / t) * (star v ⬝ᵥ (P x).mulVec v).re := by ring
                _ ≤ (∑ k : Fin r, c k * u x k) ^ 2 * (star v ⬝ᵥ (P x).mulVec v).re :=
                    mul_le_mul_of_nonneg_right hcu hnn
          _ ≤ ∑ i : Fin d, ‖v i‖ ^ 2 := by linarith
      rw [← Finset.sum_div, div_le_iff₀ ht_pos] at hdiv
      linarith
    by_cases hv0 : ∑ i : Fin d, ‖v i‖ ^ 2 = 0
    · have hv_zero : v = 0 := by
        ext i
        have hi : ‖v i‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hv0 i (Finset.mem_univ i)
        simpa using hi
      simp [hv_zero]
    · have hv_pos : 0 < ∑ i : Fin d, ‖v i‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hv0)
      rw [← div_le_iff₀ hv_pos]
      apply le_csInf (Known.lovaszTheta_set_nonempty G)
      intro t ht
      rw [div_le_iff₀ hv_pos]
      exact hbound t ht
  · haveI : IsEmpty V := not_nonempty_iff.mp hne
    rw [Known.lovaszTheta_of_isEmpty G]
    simp [Matrix.PosSemidef.zero]

/-! ## Theorem 2: Clique-Complement Linear-POVM Bound on `\beta_*(G)` -/

/-- Theorem 2: If an `n`-vertex graph `G` admits a collection `K : Fin m → Finset V` of `ω`-cliques
    (`0 < ω < n`) covering every vertex `r ≥ 1` times, and `θ_max ≥ ϑ(G[N^c(x)])` for all `x`,
    then whenever `ω + 1 - (ω / (n - ω)) * θ_max > 0`,
    `\beta_*(G) ≤ n / (ω + 1 - (ω / (n - ω)) * θ_max)`. -/
theorem theorem_linear_povm {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m ω r : ℕ} (K : Fin m → Finset V)
    (hω_pos : 0 < ω) (hω_lt : ω < Fintype.card V) (hr_pos : 0 < r)
    (hK_clique : ∀ j, G.IsClique (K j : Set V))
    (hK_card : ∀ j, (K j).card = ω)
    (hK_cover : ∀ x : V, (Finset.univ.filter (fun j : Fin m => x ∈ K j)).card = r)
    (θ_max : ℝ) (hθ : ∀ x : V, lovaszTheta (nonNeighborSubgraph G x) ≤ θ_max)
    (hdenom : 0 < (ω : ℝ) + 1 - ((ω : ℝ) / ((Fintype.card V : ℝ) - (ω : ℝ))) * θ_max) :
    betaStar G ≤ (Fintype.card V : ℝ) /
      ((ω : ℝ) + 1 - ((ω : ℝ) / ((Fintype.card V : ℝ) - (ω : ℝ))) * θ_max) := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hω_r : (0 : ℝ) < ω := Nat.cast_pos.mpr hω_pos
  have hr_r : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hnm_pos : (0 : ℝ) < (n : ℝ) - (ω : ℝ) := by
    have : (ω : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hω_lt
    linarith
  -- Double counting: `m * ω = n * r`
  have hdouble : m * ω = n * r := by
    have h1 : ∑ j : Fin m, (K j).card = ∑ x : V, (Finset.univ.filter (fun j : Fin m => x ∈ K j)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_filter]
      simp [Finset.filter_mem_eq_inter]
    simp only [hK_card, hK_cover, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h1
    exact h1
  have hdouble_r : (m : ℝ) * (ω : ℝ) = (n : ℝ) * (r : ℝ) := by exact_mod_cast hdouble
  -- Each vertex `x` avoids `m - r` cliques, and `(m - r : ℝ) = (n - ω) * r / ω`
  have havoid_card : ∀ x : V, (Finset.univ.filter (fun j : Fin m => x ∉ K j)).card = m - r := by
    intro x
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun j => x ∈ K j)
    rw [hK_cover x, Finset.card_univ, Fintype.card_fin] at hsplit
    omega
  have hr_le_m : r ≤ m := by
    have h1 : r * ω ≤ m * ω := by
      rw [hdouble]; exact Nat.mul_le_mul_right r (Nat.le_of_lt hω_lt) |>.trans' (by rw [mul_comm])
    exact Nat.le_of_mul_le_mul_right h1 hω_pos
  have havoid_r : ((m - r : ℕ) : ℝ) = ((n : ℝ) - (ω : ℝ)) * (r : ℝ) / (ω : ℝ) := by
    rw [Nat.cast_sub hr_le_m]
    field_simp [ne_of_gt hω_r]
    linarith
  -- Nonempty set for `betaStar G`
  have hne_swp : { val : ℝ | ∃ (d : ℕ) (C : StateWeightedPacking G d),
      val = (∑ x : V, (C.M x).trace.re) / C.H.trace.re }.Nonempty := by
    let C0 : StateWeightedPacking G 1 :=
      { hd := Nat.one_pos, M := fun _ => 0, H := 1,
        pos := fun _ => Matrix.PosSemidef.zero,
        le_H := fun _ => by simp [Matrix.PosSemidef.one],
        trace_H_pos := by simp, ortho := fun _ _ _ => by simp }
    exact ⟨_, 1, C0, rfl⟩
  apply csSup_le hne_swp
  rintro val ⟨d, C, rfl⟩
  -- Define `P_x := suppProj (C.pos x)`
  let P : V → Matrix (Fin d) (Fin d) ℂ := fun x => suppProj (C.pos x)
  have hP_herm : ∀ x, (P x).IsHermitian := fun x => suppProj_isHermitian (C.pos x)
  have hP_idemp : ∀ x, P x * P x = P x := fun x => suppProj_idemp (C.pos x)
  have hP_ortho : ∀ x y, G.Adj x y → P x * P y = 0 := fun x y hxy =>
    suppProj_mul_suppProj_eq_zero (C.pos x) (C.pos y) (C.ortho x y hxy)
  -- Construct the clique-complement POVM `{Y_x}`
  let c1 : ℝ := (ω : ℝ) / (n : ℝ)
  let c2 : ℝ := (ω : ℝ) / ((n : ℝ) * (r : ℝ) * ((n : ℝ) - (ω : ℝ)))
  have hc1_nn : 0 ≤ c1 := by positivity
  have hc2_nn : 0 ≤ c2 := by positivity
  let Y : V → Matrix (Fin d) (Fin d) ℂ := fun x =>
    ((c1 : ℂ) • P x) +
    ((c2 : ℂ) • ∑ j ∈ Finset.univ.filter (fun j : Fin m => x ∉ K j), (1 - ∑ u ∈ K j, P u))
  -- 1. Positivity of `Y_x`
  have hY_pos : ∀ x : V, (Y x).PosSemidef := by
    intro x
    refine Matrix.PosSemidef.add (posSemidef_smul_real (suppProj_posSemidef (C.pos x)) hc1_nn) ?_
    refine posSemidef_smul_real ?_ hc2_nn
    refine posSemidef_sum _ _ (fun j _ => ?_)
    exact sum_ortho_proj_le_one (K j) P (fun u _ => hP_herm u) (fun u _ => hP_idemp u)
      (fun u hu v hv huv => hP_ortho u v (hK_clique j hu hv huv))
  -- 2. Completeness `∑_x Y_x = 1`
  have hY_sum : ∑ x : V, Y x = 1 := by
    simp only [Y, Finset.sum_add_distrib, ← Finset.smul_sum]
    have hsplit : ∑ x : V, ∑ j ∈ Finset.univ.filter (fun j : Fin m => x ∉ K j),
        ((1 : Matrix (Fin d) (Fin d) ℂ) - ∑ u ∈ K j, P u) =
        ∑ x : V, ∑ j ∈ Finset.univ.filter (fun j : Fin m => x ∉ K j), (1 : Matrix (Fin d) (Fin d) ℂ) -
        ∑ x : V, ∑ j ∈ Finset.univ.filter (fun j : Fin m => x ∉ K j), ∑ u ∈ K j, P u := by
      simp_rw [Finset.sum_sub_distrib]
    rw [hsplit]
    have hterm1 : ∑ x : V, ∑ _j ∈ Finset.univ.filter (fun j : Fin m => x ∉ K j),
        (1 : Matrix (Fin d) (Fin d) ℂ) =
        ((((n : ℝ) * ((m - r : ℕ) : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      simp only [Finset.sum_const, havoid_card, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 1
      push_cast; rfl
    have hterm2 : ∑ x : V, ∑ j ∈ Finset.univ.filter (fun j : Fin m => x ∉ K j), ∑ u ∈ K j, P u =
        ((((r : ℝ) * ((n : ℝ) - (ω : ℝ)) : ℝ) : ℂ) • ∑ u : V, P u) := by
      have h1 : ∑ x : V, ∑ j ∈ Finset.univ.filter (fun j : Fin m => x ∉ K j), ∑ u ∈ K j, P u =
          ∑ j : Fin m, ∑ x ∈ Finset.univ.filter (fun x : V => x ∉ K j), ∑ u ∈ K j, P u := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
      rw [h1]
      have hcard_not : ∀ j : Fin m, (Finset.univ.filter (fun x : V => x ∉ K j)).card = n - ω := by
        intro j
        have hsp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
          (p := fun x => x ∈ K j)
        have hmem_card : (Finset.univ.filter (fun x : V => x ∈ K j)).card = ω := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hK_card j]
        rw [hmem_card, Finset.card_univ] at hsp
        omega
      simp only [Finset.sum_const, hcard_not, ← Nat.cast_smul_eq_nsmul ℂ]
      have hswap : ∑ j : Fin m, ∑ u ∈ K j, P u = ∑ u : V, (r : ℂ) • P u := by
        have hs : ∑ j : Fin m, ∑ u ∈ K j, P u =
            ∑ u : V, ∑ _j ∈ Finset.univ.filter (fun j : Fin m => u ∈ K j), P u := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hs]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_const, hK_cover u, ← Nat.cast_smul_eq_nsmul ℂ]
      rw [← Finset.smul_sum, hswap, ← Finset.smul_sum, smul_smul]
      congr 1
      rw [Nat.cast_sub (Nat.le_of_lt hω_lt)]
      push_cast; ring
    rw [hterm1, hterm2, smul_sub, smul_smul, smul_smul]
    have hcoeff1 : (c2 : ℂ) * (((n : ℝ) * ((m - r : ℕ) : ℝ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, havoid_r]
      have h1 : c2 * ((n : ℝ) * (((n : ℝ) - (ω : ℝ)) * (r : ℝ) / (ω : ℝ))) = 1 := by
        simp only [c2]
        field_simp [ne_of_gt hn_pos, ne_of_gt hω_r, ne_of_gt hr_r, ne_of_gt hnm_pos]
      rw [h1, Complex.ofReal_one]
    have hcoeff2 : (c2 : ℂ) * (((r : ℝ) * ((n : ℝ) - (ω : ℝ)) : ℝ) : ℂ) = (c1 : ℂ) := by
      rw [← Complex.ofReal_mul]
      have h1 : c2 * ((r : ℝ) * ((n : ℝ) - (ω : ℝ))) = c1 := by
        simp only [c1, c2]
        field_simp [ne_of_gt hn_pos, ne_of_gt hω_r, ne_of_gt hr_r, ne_of_gt hnm_pos]
      rw [h1]
    rw [hcoeff1, hcoeff2, one_smul]
    abel
  -- 3. Lower bound on `Re Tr(Y_x M_x)` for each `x`
  have hY_lower : ∀ x : V,
      (1 / (n : ℝ)) * ((ω : ℝ) + 1 - ((ω : ℝ) / ((n : ℝ) - (ω : ℝ))) * θ_max) * (C.M x).trace.re ≤
        (Y x * C.M x).trace.re := by
    intro x
    have hPM_diag : (P x * C.M x).trace.re = (C.M x).trace.re := by
      rw [suppProj_mul_self (C.pos x)]
    have hPM_adj : ∀ y : V, G.Adj x y → (P y * C.M x).trace.re = 0 := by
      intro y hxy
      have h0 : P y * C.M x = 0 :=
        suppProj_mul_eq_zero_of_mul_eq_zero (C.pos y) (C.ortho y x hxy.symm)
      rw [h0]; simp
    -- For every `u ∈ N^c(x)`, every clique `K j` containing `u` avoids `x`!
    have hcliques_avoid : ∀ u : V, u ≠ x → ¬ G.Adj u x →
        ∀ j : Fin m, u ∈ K j → x ∉ K j := by
      intro u hux hnadj j hu hx
      exact hnadj (hK_clique j hu hx hux)
    have hsum_P : (∑ j ∈ Finset.univ.filter (fun j : Fin m => x ∉ K j),
        (∑ u ∈ K j, P u) * C.M x).trace.re =
        (r : ℝ) * ((∑ u ∈ Finset.univ.filter (fun u : V => u ≠ x ∧ ¬ G.Adj u x), P u) * C.M x).trace.re := by
      have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin m => x ∉ K j),
          (∑ u ∈ K j, P u) * C.M x).trace.re =
          ∑ u : V, ((Finset.univ.filter (fun j : Fin m => x ∉ K j ∧ u ∈ K j)).card : ℝ) *
            (P u * C.M x).trace.re := by
        simp only [Matrix.trace_sum, Complex.re_sum, Finset.sum_mul]
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => x ∉ K j),
            ∑ u ∈ K j, (P u * C.M x).trace.re =
            ∑ u : V, ∑ _j ∈ Finset.univ.filter (fun j : Fin m => x ∉ K j ∧ u ∈ K j),
              (P u * C.M x).trace.re := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          by_cases hj : x ∉ K j
          · simp [hj, Finset.sum_filter]
          · simp [hj]
        rw [h2]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [h1]
      have h2 : ∑ u : V, ((Finset.univ.filter (fun j : Fin m => x ∉ K j ∧ u ∈ K j)).card : ℝ) *
          (P u * C.M x).trace.re =
          ∑ u ∈ Finset.univ.filter (fun u : V => u ≠ x ∧ ¬ G.Adj u x),
            (r : ℝ) * (P u * C.M x).trace.re := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        by_cases hux : u = x
        · subst hux
          have hempty : Finset.univ.filter (fun j : Fin m => u ∉ K j ∧ u ∈ K j) = ∅ := by
            ext j; simp
          simp [hempty]
        · by_cases hadj : G.Adj u x
          · simp [hux, hadj, hPM_adj u hadj.symm]
          · simp only [hux, hadj, not_false_eq_true, and_self, ↓reduceIte]
            have heq : Finset.univ.filter (fun j : Fin m => x ∉ K j ∧ u ∈ K j) =
                Finset.univ.filter (fun j : Fin m => u ∈ K j) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h => h.2, fun hu => ⟨hcliques_avoid u hux hadj j hu, hu⟩⟩
            rw [heq, hK_cover u]
            simp [hux]
      rw [h2, ← Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    -- Apply Lemma 3 (`lemma_excl`) to `G[N^c(x)]`
    let subV := { u : V // u ≠ x ∧ ¬ G.Adj u x }
    let Psub : subV → Matrix (Fin d) (Fin d) ℂ := fun u => P u.1
    have hexcl := lemma_excl (nonNeighborSubgraph G x) Psub
      (fun u => hP_herm u.1) (fun u => hP_idemp u.1)
      (fun u v huv => hP_ortho u.1 v.1 huv)
    have hsum_sub : ∑ u : subV, Psub u =
        ∑ u ∈ Finset.univ.filter (fun u : V => u ≠ x ∧ ¬ G.Adj u x), P u := by
      simp only [Psub]
      exact (Finset.sum_subtype (Finset.univ.filter (fun u : V => u ≠ x ∧ ¬ G.Adj u x))
        (p := fun u : V => u ≠ x ∧ ¬ G.Adj u x) (fun u => by simp) P).symm
    rw [hsum_sub] at hexcl
    have htr_excl : ((∑ u ∈ Finset.univ.filter (fun u : V => u ≠ x ∧ ¬ G.Adj u x), P u) * C.M x).trace.re ≤
        θ_max * (C.M x).trace.re := by
      have h1 := trace_mul_le_of_le_left hexcl (C.pos x)
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hθ x) (trace_re_nonneg_of_posSemidef (C.pos x)))
    -- Combine everything for `Re Tr(Y_x M_x)`
    have hYxM : (Y x * C.M x).trace.re =
        c1 * (C.M x).trace.re +
        c2 * (((m - r : ℕ) : ℝ) * (C.M x).trace.re -
          (r : ℝ) * ((∑ u ∈ Finset.univ.filter (fun u : V => u ≠ x ∧ ¬ G.Adj u x), P u) * C.M x).trace.re) := by
      simp only [Y, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hPM_diag]
      congr 2
      rw [Finset.sum_mul]
      simp_rw [Matrix.sub_mul, Matrix.one_mul]
      rw [Finset.sum_sub_distrib, Matrix.trace_sub, Complex.sub_re, hsum_P]
      congr 1
      rw [Finset.sum_const, havoid_card x, ← Nat.cast_smul_eq_nsmul ℂ, Matrix.trace_smul, smul_eq_mul]
      simp
    rw [hYxM, havoid_r]
    have hstep : c1 * (C.M x).trace.re +
        c2 * ((((n : ℝ) - (ω : ℝ)) * (r : ℝ) / (ω : ℝ)) * (C.M x).trace.re -
          (r : ℝ) * (θ_max * (C.M x).trace.re)) ≤
        c1 * (C.M x).trace.re +
        c2 * ((((n : ℝ) - (ω : ℝ)) * (r : ℝ) / (ω : ℝ)) * (C.M x).trace.re -
          (r : ℝ) * ((∑ u ∈ Finset.univ.filter (fun u : V => u ≠ x ∧ ¬ G.Adj u x), P u) * C.M x).trace.re) := by
      have h1 : (r : ℝ) * ((∑ u ∈ Finset.univ.filter (fun u : V => u ≠ x ∧ ¬ G.Adj u x), P u) * C.M x).trace.re ≤
          (r : ℝ) * (θ_max * (C.M x).trace.re) :=
        mul_le_mul_of_nonneg_left htr_excl (le_of_lt hr_r)
      nlinarith [hc2_nn]
    have hcoeff : c1 * (C.M x).trace.re +
        c2 * ((((n : ℝ) - (ω : ℝ)) * (r : ℝ) / (ω : ℝ)) * (C.M x).trace.re -
          (r : ℝ) * (θ_max * (C.M x).trace.re)) =
        (1 / (n : ℝ)) * ((ω : ℝ) + 1 - ((ω : ℝ) / ((n : ℝ) - (ω : ℝ))) * θ_max) * (C.M x).trace.re := by
      simp only [c1, c2]
      field_simp [ne_of_gt hn_pos, ne_of_gt hω_r, ne_of_gt hr_r, ne_of_gt hnm_pos]
      ring
    linarith
  -- Sum over `x ∈ V` using weak duality `∑_x Re Tr(Y_x M_x) ≤ Re Tr(H)`
  have hweak := discrim_weak_duality ⟨hY_pos, hY_sum⟩ C.le_H
  have hsum_le : (1 / (n : ℝ)) * ((ω : ℝ) + 1 - ((ω : ℝ) / ((n : ℝ) - (ω : ℝ))) * θ_max) *
      ∑ x : V, (C.M x).trace.re ≤ C.H.trace.re := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun x _ => hY_lower x)).trans hweak
  rw [div_le_iff₀ C.trace_H_pos, div_mul_eq_mul_div, le_div_iff₀ hdenom]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hn_pos)
  have hsimp : (n : ℝ) * ((1 / (n : ℝ)) * ((ω : ℝ) + 1 - ((ω : ℝ) / ((n : ℝ) - (ω : ℝ))) * θ_max) *
      ∑ x : V, (C.M x).trace.re) =
      (∑ x : V, (C.M x).trace.re) * ((ω : ℝ) + 1 - ((ω : ℝ) / ((n : ℝ) - (ω : ℝ))) * θ_max) := by
    field_simp [ne_of_gt hn_pos]
  linarith

/-! ## Strongly Regular Graphs and Hoffman Equality for `\vartheta(G)` -/

instance instDecidableRelNonNeighborSubgraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) : DecidableRel (nonNeighborSubgraph G x).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u.1 v.1))

/-- Strongly regular graph `srg(v, k, λ, μ)`. -/
structure IsSRG {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v k lam mu : ℕ) : Prop where
  card_eq : Fintype.card V = v
  regular : ∀ x : V, (Finset.univ.filter (fun y => G.Adj x y)).card = k
  common_adj : ∀ x y : V, G.Adj x y →
    (Finset.univ.filter (fun z => G.Adj x z ∧ G.Adj y z)).card = lam
  common_nonadj : ∀ x y : V, x ≠ y → ¬ G.Adj x y →
    (Finset.univ.filter (fun z => G.Adj x z ∧ G.Adj y z)).card = mu

/-- Adjacency matrix identity for an SRG:
    `A^2 = (k - μ) I + (λ - μ) A + μ J`. -/
lemma srg_adj_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsSRG G v k lam mu) :
    let A : Matrix V V ℝ := G.adjMatrix ℝ
    let J : Matrix V V ℝ := Matrix.of fun _ _ => (1 : ℝ)
    A * A = (((k : ℝ) - (mu : ℝ)) • (1 : Matrix V V ℝ)) +
      (((lam : ℝ) - (mu : ℝ)) • A) + ((mu : ℝ) • J) := by
  intro A J
  ext x y
  simp only [A, J, Matrix.mul_apply, SimpleGraph.adjMatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  have hsum : ∑ z : V, (if G.Adj x z then (1 : ℝ) else 0) * (if G.Adj z y then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun z : V => G.Adj x z ∧ G.Adj y z)).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro z _
    by_cases h1 : G.Adj x z <;> by_cases h2 : G.Adj y z
    · simp [h1, h2, h2.symm]
    · have h2' : ¬ G.Adj z y := fun h => h2 h.symm
      simp [h1, h2, h2']
    · simp [h1, h2]
    · simp [h1, h2]
  rw [hsum]
  by_cases hxy : x = y
  · subst hxy
    have hfilt : Finset.univ.filter (fun z : V => G.Adj x z ∧ G.Adj x z) =
        Finset.univ.filter (fun z : V => G.Adj x z) := by ext z; simp
    rw [hfilt, hG.regular x]
    simp [G.irrefl]
  · by_cases hadj : G.Adj x y
    · rw [hG.common_adj x y hadj]
      simp [hxy, hadj]
    · rw [hG.common_nonadj x y hxy hadj]
      simp [hxy, hadj]

/-- Lovász's Hoffman equality for any strongly regular graph `srg(v, k, λ, μ)` with eigenvalues
    `r ≥ 0` and `s < 0` satisfying `r + s = λ - μ` and `r * s = -(k - μ)` (and `k > 0`, `μ > 0`):
    `\vartheta(G) = -v * s / (k - s)`. -/
theorem lovaszTheta_srg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsSRG G v k lam mu) (hk_pos : 0 < k) (hmu_pos : 0 < mu)
    {r s : ℝ} (hr_nn : 0 ≤ r) (hs_neg : s < 0)
    (hsum_rs : r + s = (lam : ℝ) - (mu : ℝ))
    (hprod_rs : r * s = -((k : ℝ) - (mu : ℝ))) :
    lovaszTheta G = -(v : ℝ) * s / ((k : ℝ) - s) := by
  have hv_pos : (0 : ℝ) < v := by rw [← hG.card_eq]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hmu_r : (0 : ℝ) < mu := Nat.cast_pos.mpr hmu_pos
  have hks_pos : 0 < (k : ℝ) - s := by linarith
  have hrs_pos : 0 < r - s := by linarith
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  let J : Matrix V V ℝ := Matrix.of fun _ _ => (1 : ℝ)
  have hA_sq : A * A = (((k : ℝ) - (mu : ℝ)) • (1 : Matrix V V ℝ)) +
      (((lam : ℝ) - (mu : ℝ)) • A) + ((mu : ℝ) • J) := srg_adj_sq G hG
  have hAJ : A * J = (k : ℝ) • J := by
    ext x y
    simp only [A, J, Matrix.mul_apply, SimpleGraph.adjMatrix_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, mul_one]
    rw [← Finset.sum_filter, Finset.sum_const, hG.regular x, nsmul_eq_mul, mul_one]
  have hJA : J * A = (k : ℝ) • J := by
    ext x y
    simp only [A, J, Matrix.mul_apply, SimpleGraph.adjMatrix_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, one_mul]
    have hsym : ∑ z : V, (if G.Adj z y then (1 : ℝ) else 0) =
        ∑ z : V, (if G.Adj y z then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl; intro z _
      by_cases h : G.Adj y z
      · simp [h, h.symm]
      · have h' : ¬ G.Adj z y := fun h0 => h h0.symm
        simp [h, h']
    rw [hsym, ← Finset.sum_filter, Finset.sum_const, hG.regular y, nsmul_eq_mul, mul_one]
  have hJJ : J * J = (v : ℝ) • J := by
    ext x y
    simp only [J, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, hG.card_eq, nsmul_eq_mul]
  -- SRG counting identity: `k * (k - lam - 1) = mu * (v - k - 1)`
  have hcount : (k : ℝ) * ((k : ℝ) - (lam : ℝ) - 1) = (mu : ℝ) * ((v : ℝ) - (k : ℝ) - 1) := by
    have h1 : (A * A * J) = ((k : ℝ) * (k : ℝ)) • J := by
      rw [Matrix.mul_assoc, hAJ, Matrix.mul_smul, hAJ, smul_smul]
    have h2 : (A * A * J) = (((k : ℝ) - (mu : ℝ)) + ((lam : ℝ) - (mu : ℝ)) * (k : ℝ) +
        (mu : ℝ) * (v : ℝ)) • J := by
      rw [hA_sq, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mul, hAJ, Matrix.smul_mul, hJJ, smul_smul, smul_smul, ← add_smul, ← add_smul]
    obtain ⟨x0⟩ := ‹Nonempty V›
    have heq := congrFun (congrFun (h1.symm.trans h2) x0) x0
    simp only [J, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one] at heq
    linarith
  -- Eigenprojections `P0, Pr, Ps`
  let P0 : Matrix V V ℝ := ((v : ℝ)⁻¹) • J
  let Pr : Matrix V V ℝ := ((r - s)⁻¹) • (A - s • (1 : Matrix V V ℝ) - ((k : ℝ) - s) • P0)
  let Ps : Matrix V V ℝ := ((r - s)⁻¹) • (r • (1 : Matrix V V ℝ) - A + ((k : ℝ) - r) • P0)
  have hP0_sq : P0 * P0 = P0 := by
    simp only [P0, Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul]
    congr 1; field_simp [ne_of_gt hv_pos]
  have hA_P0 : A * P0 = (k : ℝ) • P0 := by
    simp only [P0, Matrix.mul_smul, hAJ, smul_smul]; ring_nf
  have hP0_A : P0 * A = (k : ℝ) • P0 := by
    simp only [P0, Matrix.smul_mul, hJA, smul_smul]; ring_nf
  -- Check `Pr * Pr = Pr` and `Ps * Ps = Ps`
  have hPr_sq : Pr * Pr = Pr := by
    have hB : (A - s • (1 : Matrix V V ℝ) - ((k : ℝ) - s) • P0) *
        (A - s • (1 : Matrix V V ℝ) - ((k : ℝ) - s) • P0) =
        (r - s) • (A - s • (1 : Matrix V V ℝ) - ((k : ℝ) - s) • P0) := by
      have hmu_v : (mu : ℝ) * (v : ℝ) = ((k : ℝ) - r) * ((k : ℝ) - s) := by
        nlinarith [hcount, hsum_rs, hprod_rs]
      have hJ_P0 : J = (v : ℝ) • P0 := by
        simp only [P0, smul_smul, mul_inv_cancel₀ (ne_of_gt hv_pos), one_smul]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hA_sq, hA_P0, hP0_A, hP0_sq, hJ_P0, smul_smul]
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (P0 x y) * hmu_v - (A x y) * hsum_rs + ((1 : Matrix V V ℝ) x y) * hprod_rs
    simp only [Pr, Matrix.smul_mul, Matrix.mul_smul, hB, smul_smul]
    congr 1; field_simp [ne_of_gt hrs_pos]
  have hPs_sq : Ps * Ps = Ps := by
    have hB : (r • (1 : Matrix V V ℝ) - A + ((k : ℝ) - r) • P0) *
        (r • (1 : Matrix V V ℝ) - A + ((k : ℝ) - r) • P0) =
        (r - s) • (r • (1 : Matrix V V ℝ) - A + ((k : ℝ) - r) • P0) := by
      have hmu_v : (mu : ℝ) * (v : ℝ) = ((k : ℝ) - r) * ((k : ℝ) - s) := by
        nlinarith [hcount, hsum_rs, hprod_rs]
      have hJ_P0 : J = (v : ℝ) • P0 := by
        simp only [P0, smul_smul, mul_inv_cancel₀ (ne_of_gt hv_pos), one_smul]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        hA_sq, hA_P0, hP0_A, hP0_sq, hJ_P0, smul_smul]
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (P0 x y) * hmu_v - (A x y) * hsum_rs + ((1 : Matrix V V ℝ) x y) * hprod_rs
    simp only [Ps, Matrix.smul_mul, Matrix.mul_smul, hB, smul_smul]
    congr 1; field_simp [ne_of_gt hrs_pos]
  have hA_symm : Aᵀ = A := G.isSymm_adjMatrix
  have hP0_symm : P0ᵀ = P0 := by ext x y; simp [P0, J]
  have hPr_symm : Prᵀ = Pr := by
    simp only [Pr, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, hA_symm, hP0_symm]
  have hPs_symm : Psᵀ = Ps := by
    simp only [Ps, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
      Matrix.transpose_one, hA_symm, hP0_symm]
  apply le_antisymm
  · -- Upper bound: construct orthonormal rep in `ℝ^(1 + v)` using `P0` and `Pr`
    let e := Fintype.equivFin V
    let α0 : ℝ := Real.sqrt (((k : ℝ) - s) / (-(v : ℝ) * s))
    let αr : ℝ := Real.sqrt ((r - s) / (-s))
    let u : V → Fin (Fintype.card V + 1) → ℝ := fun x i =>
      if h : i.1 = 0 then α0 else αr * Pr x (e.symm ⟨i.1 - 1, by omega⟩)
    let c : Fin (Fintype.card V + 1) → ℝ := fun i => if i.1 = 0 then 1 else 0
    have hdot_u : ∀ x y : V, ∑ i : Fin (Fintype.card V + 1), u x i * u y i =
        ((k : ℝ) - s) / (-(v : ℝ) * s) + ((r - s) / (-s)) * Pr x y := by
      intro x y
      rw [Fin.sum_univ_succ]
      simp only [u, Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
      have h1 : α0 * α0 = ((k : ℝ) - s) / (-(v : ℝ) * s) :=
        Real.mul_self_sqrt (div_nonneg (le_of_lt hks_pos) (by nlinarith))
      have h2 : ∑ j : Fin (Fintype.card V), (αr * Pr x (e.symm j)) * (αr * Pr y (e.symm j)) =
          ((r - s) / (-s)) * Pr x y := by
        have hPr_xy : ∑ j : Fin (Fintype.card V), Pr x (e.symm j) * Pr y (e.symm j) = Pr x y := by
          rw [e.symm.sum_comp (fun z => Pr x z * Pr y z)]
          have h3 : ∑ z : V, Pr x z * Pr y z = (Pr * Prᵀ) x y := by
            simp [Matrix.mul_apply]
          rw [h3, hPr_symm, hPr_sq]
        have hαr2 : αr * αr = (r - s) / (-s) :=
          Real.mul_self_sqrt (div_nonneg (le_of_lt hrs_pos) (by linarith))
        calc ∑ j : Fin (Fintype.card V), (αr * Pr x (e.symm j)) * (αr * Pr y (e.symm j))
            = (αr * αr) * ∑ j : Fin (Fintype.card V), Pr x (e.symm j) * Pr y (e.symm j) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
          _ = ((r - s) / (-s)) * Pr x y := by rw [hαr2, hPr_xy]
      rw [h1, h2]
    have hPr_entry : ∀ x y : V, ((k : ℝ) - s) / (-(v : ℝ) * s) + ((r - s) / (-s)) * Pr x y =
        (A x y - s * (1 : Matrix V V ℝ) x y) / (-s) := by
      intro x y
      simp only [Pr, P0, J, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul]
      field_simp [ne_of_gt hv_pos, ne_of_gt hrs_pos, ne_of_lt hs_neg]
      ring
    have hu_rep : IsOrthonormalRep G (Fintype.card V + 1) u := by
      refine ⟨fun x => ?_, fun x y hxy hnadj => ?_⟩
      · have h1 := hdot_u x x
        rw [hPr_entry x x] at h1
        simp only [sq]
        rw [h1]
        have hAx : A x x = 0 := by simp [A, SimpleGraph.adjMatrix_apply]
        rw [hAx, Matrix.one_apply_eq]
        field_simp [ne_of_lt hs_neg]; ring
      · rw [hdot_u x y, hPr_entry x y]
        have hAxy : A x y = 0 := by simp [A, SimpleGraph.adjMatrix_apply, hnadj]
        rw [hAxy, Matrix.one_apply_ne hxy]
        simp
    have hc_norm : ∑ i : Fin (Fintype.card V + 1), (c i) ^ 2 = 1 := by
      rw [Fin.sum_univ_succ]; simp [c]
    have hcu : ∀ x : V, ∑ i : Fin (Fintype.card V + 1), c i * u x i = α0 := by
      intro x
      rw [Fin.sum_univ_succ]; simp [c, u]
    have hα0_pos : 0 < α0 := Real.sqrt_pos.mpr (div_pos hks_pos (by nlinarith))
    have hα0_sq : α0 ^ 2 = ((k : ℝ) - s) / (-(v : ℝ) * s) :=
      Real.sq_sqrt (div_nonneg (le_of_lt hks_pos) (by nlinarith))
    apply csInf_le (Known.lovaszTheta_set_bddBelow G)
    refine ⟨Fintype.card V + 1, u, c, hu_rep, hc_norm, fun x => ?_⟩
    rw [hcu x]
    refine ⟨ne_of_gt hα0_pos, ?_⟩
    rw [hα0_sq, one_div_div]
  · -- Lower bound: dual matrix `X = α P0 + β Ps` with `α = -s / (k - s)`, `β = (r - s) / (v * (r + 1))`
    apply le_csInf (Known.lovaszTheta_set_nonempty G)
    rintro t ⟨d, u, c, hu, hc, ht⟩
    let α : ℝ := -s / ((k : ℝ) - s)
    let β : ℝ := (r - s) / ((v : ℝ) * (r + 1))
    have hα_pos : 0 < α := div_pos (by linarith) hks_pos
    have hβ_pos : 0 < β := div_pos hrs_pos (by positivity)
    let X : Matrix V V ℝ := α • P0 + β • Ps
    -- Key algebraic relation from `hcount`: `v - k + r = -v * s * (r + 1) / (k - s)`
    have hX_entry : ∀ x y : V,
        X x y = (if x = y then (1 : ℝ) / (v : ℝ) else 0) +
          (if G.Adj x y then 0 else if x = y then 0 else X x y) := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, ite_self, add_zero]
        have hAx : A x x = 0 := by simp [A, SimpleGraph.adjMatrix_apply]
        simp only [X, P0, Ps, J, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.of_apply, Matrix.one_apply_eq, hAx, smul_eq_mul, α, β]
        have hrel : ((v : ℝ) - (k : ℝ) + r) * ((k : ℝ) - s) = -(v : ℝ) * s * (r + 1) := by
          nlinarith [hcount, hsum_rs, hprod_rs]
        field_simp [ne_of_gt hv_pos, ne_of_gt hks_pos, ne_of_gt hrs_pos, (by linarith : r + 1 ≠ 0)]
        linear_combination -hrel
      · by_cases hadj : G.Adj x y
        · simp only [hxy, hadj, ↓reduceIte, add_zero]
          have hAxy : A x y = 1 := by simp [A, SimpleGraph.adjMatrix_apply, hadj]
          simp only [X, P0, Ps, J, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
            Matrix.of_apply, Matrix.one_apply_ne hxy, hAxy, smul_eq_mul, α, β]
          have hrel : ((v : ℝ) - (k : ℝ) + r) * ((k : ℝ) - s) = -(v : ℝ) * s * (r + 1) := by
            nlinarith [hcount, hsum_rs, hprod_rs]
          field_simp [ne_of_gt hv_pos, ne_of_gt hks_pos, ne_of_gt hrs_pos, (by linarith : r + 1 ≠ 0)]
          linear_combination -hrel
        · simp [hxy, hadj]
    have hX_diag : ∀ x : V, X x x = 1 / (v : ℝ) := fun x => by
      have h := hX_entry x x; simpa using h
    have hX_adj : ∀ x y : V, G.Adj x y → X x y = 0 := fun x y hadj => by
      have h := hX_entry x y; simpa [G.ne_of_adj hadj, hadj] using h
    -- `∑_{x,y} X x y = -v * s / (k - s)`
    have hX_sum : ∑ x : V, ∑ y : V, X x y = -(v : ℝ) * s / ((k : ℝ) - s) := by
      have hP0_sum : ∑ x : V, ∑ y : V, P0 x y = (v : ℝ) := by
        simp [P0, J, hG.card_eq]
        field_simp [ne_of_gt hv_pos]
      have hPs_sum : ∑ x : V, ∑ y : V, Ps x y = 0 := by
        have h1 : Ps * J = 0 := by
          simp only [Ps, P0, Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
            hAJ, hJJ, smul_smul]
          ext x y
          simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, J, Matrix.of_apply,
            Matrix.zero_apply, smul_eq_mul]
          field_simp [ne_of_gt hv_pos, ne_of_gt hrs_pos]
          ring
        have h2 : ∑ x : V, ∑ y : V, Ps x y = ∑ x : V, (Ps * J) x x := by
          apply Finset.sum_congr rfl; intro x _
          simp [J, Matrix.mul_apply]
        rw [h2, h1]; simp
      simp only [X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hP0_sum, hPs_sum, mul_zero, add_zero, α]
      ring
    -- Pairing `X ⪰ 0` with the PSD Gram matrix `M_{xy} = ⟨u_x / ⟨c, u_x⟩ - c, u_y / ⟨c, u_y⟩ - c⟩`
    let w : V → Fin d → ℝ := fun x i => u x i / (∑ j : Fin d, c j * u x j) - c i
    have hPSD_pair : 0 ≤ ∑ x : V, ∑ y : V, X x y * (∑ i : Fin d, w x i * w y i) := by
      have hsplit : ∑ x : V, ∑ y : V, X x y * (∑ i : Fin d, w x i * w y i) =
          α * (∑ i : Fin d, ∑ z : V, (∑ x : V, P0 x z * w x i) ^ 2) +
          β * (∑ i : Fin d, ∑ z : V, (∑ x : V, Ps x z * w x i) ^ 2) := by
        have hsq : ∀ (M : Matrix V V ℝ), Mᵀ = M → M * M = M →
            ∑ x : V, ∑ y : V, M x y * (∑ i : Fin d, w x i * w y i) =
              ∑ i : Fin d, ∑ z : V, (∑ x : V, M x z * w x i) ^ 2 := by
          intro M hMsym hMsq
          have h1 : ∀ i : Fin d, ∑ z : V, (∑ x : V, M x z * w x i) ^ 2 =
              ∑ x : V, ∑ y : V, M x y * (w x i * w y i) := by
            intro i
            simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro y _
            have hMxy : M x y = ∑ z : V, M x z * M y z := by
              have := congrFun (congrFun hMsq x) y
              rw [← this, Matrix.mul_apply]
              apply Finset.sum_congr rfl; intro z _
              have hsym : M z y = M y z := by simpa using congrFun (congrFun hMsym y) z
              rw [hsym]
            rw [hMxy, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro z _; ring
          symm
          simp_rw [h1]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro y _
          rw [Finset.mul_sum]
        simp only [X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hsq P0 hP0_symm hP0_sq, hsq Ps hPs_symm hPs_sq]
      rw [hsplit]
      exact add_nonneg
        (mul_nonneg (le_of_lt hα_pos) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun z _ => sq_nonneg _))
        (mul_nonneg (le_of_lt hβ_pos) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun z _ => sq_nonneg _))
    have hw_dot : ∀ x y : V, ∑ i : Fin d, w x i * w y i =
        (∑ i : Fin d, u x i * u y i) / ((∑ j : Fin d, c j * u x j) * (∑ j : Fin d, c j * u y j)) - 1 := by
      intro x y
      set cx := ∑ j : Fin d, c j * u x j
      set cy := ∑ j : Fin d, c j * u y j
      have hcx : cx ≠ 0 := (ht x).1
      have hcy : cy ≠ 0 := (ht y).1
      simp only [w]
      have hexp : ∑ i : Fin d, (u x i / cx - c i) * (u y i / cy - c i) =
          (∑ i : Fin d, u x i * u y i) / (cx * cy) -
          (∑ i : Fin d, c i * u x i) / cx -
          (∑ i : Fin d, c i * u y i) / cy +
          ∑ i : Fin d, (c i) ^ 2 := by
        simp_rw [Finset.sum_div, sq]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        field_simp [hcx, hcy]; ring
      rw [hexp, div_self hcx, div_self hcy, hc]
      ring
    have hX_upper : ∑ x : V, ∑ y : V, X x y *
        ((∑ i : Fin d, u x i * u y i) / ((∑ j : Fin d, c j * u x j) * (∑ j : Fin d, c j * u y j))) ≤ t := by
      have hdiag_only : ∑ x : V, ∑ y : V, X x y *
          ((∑ i : Fin d, u x i * u y i) / ((∑ j : Fin d, c j * u x j) * (∑ j : Fin d, c j * u y j))) =
          ∑ x : V, (1 / (v : ℝ)) * (1 / (∑ j : Fin d, c j * u x j) ^ 2) := by
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_eq_single x]
        · rw [hX_diag x]
          have hu1 : ∑ i : Fin d, u x i * u x i = 1 := by simpa [sq] using hu.1 x
          rw [hu1, sq]
        · intro y _ hyx
          by_cases hadj : G.Adj x y
          · rw [hX_adj x y hadj, zero_mul]
          · rw [hu.2 x y hyx.symm hadj, zero_div, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdiag_only]
      calc ∑ x : V, (1 / (v : ℝ)) * (1 / (∑ j : Fin d, c j * u x j) ^ 2)
          ≤ ∑ _x : V, (1 / (v : ℝ)) * t :=
            Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ht x).2 (by positivity))
        _ = t := by
            rw [Finset.sum_const, Finset.card_univ, hG.card_eq, nsmul_eq_mul]
            field_simp [ne_of_gt hv_pos]
    simp_rw [hw_dot, mul_sub, mul_one, Finset.sum_sub_distrib] at hPSD_pair
    linarith [hX_sum, hX_upper, hPSD_pair]

/-! ## Corollary 1(a): Odd-Cycle Complements `\overline{C_{2k+1}}` -/

/-- Exact Lovász theta of the odd-cycle complement `\overline{C_n}` (`n = 2k+1 ≥ 3`):
    `\vartheta(\overline{C_n}) = 1 + 1 / \cos(\pi / n)`. -/
theorem lovaszTheta_cycleGraph_compl (k : ℕ) (hk : 1 ≤ k) :
    let n := 2 * k + 1
    lovaszTheta (cycleGraph n)ᶜ = 1 + 1 / Real.cos (Real.pi / (n : ℝ)) := by
  intro n
  have hn3 : 3 ≤ n := by omega
  haveI : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcos_pos : 0 < Real.cos (Real.pi / (n : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos, div_pos Real.pi_pos hn_pos]
    · have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
      exact (div_lt_div_iff_of_pos_left Real.pi_pos hn_pos (by norm_num)).mpr this
  have hcos_lt_one : Real.cos (Real.pi / (n : ℝ)) < 1 := by
    have hpi_n_pos : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hn_pos
    have hpi_n_lt : Real.pi / (n : ℝ) < Real.pi :=
      div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n))
    have h1 := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
      ⟨le_of_lt hpi_n_pos, le_of_lt hpi_n_lt⟩ hpi_n_pos
    simpa [Real.cos_zero] using h1
  set c_val := Real.cos (Real.pi / (n : ℝ))
  apply le_antisymm
  · -- Upper bound via 3D umbrella vectors for `\overline{C_n}`:
    -- `u_x = (a, b cos(2π k x / n), b sin(2π k x / n))` with `a^2 + b^2 = 1`, `a^2 - b^2 cos(π/n) = 0`.
    let a : ℝ := Real.sqrt (c_val / (1 + c_val))
    let b : ℝ := Real.sqrt (1 / (1 + c_val))
    have ha2 : a ^ 2 = c_val / (1 + c_val) := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = 1 / (1 + c_val) := Real.sq_sqrt (by positivity)
    let θ : ZMod n → ℝ := fun x => 2 * Real.pi * (k : ℝ) * (x.val : ℝ) / (n : ℝ)
    let u : ZMod n → Fin 3 → ℝ := fun x i =>
      match i with
      | ⟨0, _⟩ => a
      | ⟨1, _⟩ => b * Real.cos (θ x)
      | ⟨2, _⟩ => b * Real.sin (θ x)
    let c : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
    have hdot : ∀ x y : ZMod n, ∑ i : Fin 3, u x i * u y i =
        a ^ 2 + b ^ 2 * Real.cos (θ x - θ y) := by
      intro x y
      rw [Fin.sum_univ_three]
      simp only [u, Real.cos_sub]
      ring
    have hu_rep : IsOrthonormalRep (cycleGraph n)ᶜ 3 u := by
      refine ⟨fun x => ?_, fun x y hxy hnadj => ?_⟩
      · have h := hdot x x
        simp only [sq]
        rw [h, sub_self, Real.cos_zero, mul_one, ha2, hb2]
        field_simp [(by linarith : 1 + c_val ≠ 0)]; ring
      · -- `¬ (cycleGraph n)ᶜ.Adj x y` with `x ≠ y` means `(cycleGraph n).Adj x y`, so `x - y = ±1`
        have hadj : (cycleGraph n).Adj x y := by
          by_contra h
          exact hnadj ⟨hxy, h⟩
        rw [hdot x y]
        have hcos_xy : Real.cos (θ x - θ y) = -c_val := by
          -- `x - y = 1` or `y - x = 1` in `ZMod n`
          have hstep : ∀ p q : ZMod n, p - q = 1 → Real.cos (θ p - θ q) = -c_val := by
            intro p q hpq
            have hval : (p.val : ℤ) - (q.val : ℤ) = 1 ∨ (p.val : ℤ) - (q.val : ℤ) = 1 - (n : ℤ) := by
              have h1 : ((p.val : ℤ) : ZMod n) - ((q.val : ℤ) : ZMod n) = (1 : ZMod n) := by
                simpa using hpq
              have h2 : (((p.val : ℤ) - (q.val : ℤ) - 1 : ℤ) : ZMod n) = 0 := by
                push_cast; rw [sub_eq_zero]; exact h1
              rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
              obtain ⟨m, hm⟩ := h2
              have hp_lt : (p.val : ℤ) < (n : ℤ) := by exact_mod_cast ZMod.val_lt p
              have hq_lt : (q.val : ℤ) < (n : ℤ) := by exact_mod_cast ZMod.val_lt q
              have hm_cases : m = 0 ∨ m = -1 := by
                have hge : -1 ≤ m := by nlinarith
                have hle : m ≤ 0 := by nlinarith
                omega
              rcases hm_cases with rfl | rfl
              · left; omega
              · right; omega
            rcases hval with h1 | h2
            · have hdiff : θ p - θ q = Real.pi - Real.pi / (n : ℝ) := by
                have hcast : (p.val : ℝ) - (q.val : ℝ) = 1 := by exact_mod_cast h1
                have hn_eq : (2 * (k : ℝ) : ℝ) = (n : ℝ) - 1 := by
                  have : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (rfl : n = 2 * k + 1)
                  linarith
                simp only [θ]
                calc 2 * Real.pi * (k : ℝ) * (p.val : ℝ) / (n : ℝ) -
                      2 * Real.pi * (k : ℝ) * (q.val : ℝ) / (n : ℝ)
                    = (2 * (k : ℝ)) * Real.pi * ((p.val : ℝ) - (q.val : ℝ)) / (n : ℝ) := by ring
                  _ = ((n : ℝ) - 1) * Real.pi * 1 / (n : ℝ) := by rw [hn_eq, hcast]
                  _ = Real.pi - Real.pi / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
              rw [hdiff, Real.cos_pi_sub]
            · have hdiff : θ p - θ q = Real.pi - Real.pi / (n : ℝ) - 2 * Real.pi * (k : ℝ) := by
                have hcast : (p.val : ℝ) - (q.val : ℝ) = 1 - (n : ℝ) := by exact_mod_cast h2
                have hn_eq : (2 * (k : ℝ) : ℝ) = (n : ℝ) - 1 := by
                  have : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (rfl : n = 2 * k + 1)
                  linarith
                simp only [θ]
                calc 2 * Real.pi * (k : ℝ) * (p.val : ℝ) / (n : ℝ) -
                      2 * Real.pi * (k : ℝ) * (q.val : ℝ) / (n : ℝ)
                    = 2 * Real.pi * (k : ℝ) * ((p.val : ℝ) - (q.val : ℝ)) / (n : ℝ) := by ring
                  _ = 2 * Real.pi * (k : ℝ) * (1 - (n : ℝ)) / (n : ℝ) := by rw [hcast]
                  _ = (2 * (k : ℝ)) * Real.pi / (n : ℝ) - 2 * Real.pi * (k : ℝ) := by
                      field_simp [ne_of_gt hn_pos]
                  _ = ((n : ℝ) - 1) * Real.pi / (n : ℝ) - 2 * Real.pi * (k : ℝ) := by rw [hn_eq]
                  _ = Real.pi - Real.pi / (n : ℝ) - 2 * Real.pi * (k : ℝ) := by
                      field_simp [ne_of_gt hn_pos]
              rw [hdiff]
              have hper : Real.cos (Real.pi - Real.pi / (n : ℝ) - 2 * Real.pi * (k : ℝ)) =
                  Real.cos (Real.pi - Real.pi / (n : ℝ)) := by
                have heq : Real.pi - Real.pi / (n : ℝ) - 2 * Real.pi * (k : ℝ) =
                    (Real.pi - Real.pi / (n : ℝ)) + (-(k : ℤ) : ℤ) * (2 * Real.pi) := by
                  push_cast; ring
                rw [heq, Real.cos_add_int_mul_two_pi]
              rw [hper, Real.cos_pi_sub]
          rcases hadj.2 with h1 | h2
          · exact hstep x y h1
          · rw [← Real.cos_neg, neg_sub]
            exact hstep y x h2
        rw [hcos_xy, ha2, hb2]
        field_simp [(by linarith : 1 + c_val ≠ 0)]
        ring
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
    apply csInf_le (Known.lovaszTheta_set_bddBelow (cycleGraph n)ᶜ)
    refine ⟨3, u, c, hu_rep, by rw [Fin.sum_univ_three]; simp [c], fun x => ?_⟩
    have hcu : ∑ i : Fin 3, c i * u x i = a := by rw [Fin.sum_univ_three]; simp [c, u]
    rw [hcu]
    refine ⟨ne_of_gt ha_pos, ?_⟩
    rw [ha2]
    have heq : 1 / (c_val / (1 + c_val)) = 1 + 1 / c_val := by
      field_simp [ne_of_gt hcos_pos, (by linarith : 1 + c_val ≠ 0)]
      ring
    rw [heq]
  · -- Lower bound via dual matrix `X = (1 / (n * (1 + 2h))) (I + h A_{C_n})`?
    -- Wait: for `\overline{C_n}`, edges are non-edges of `C_n`, so `X` must vanish on non-edges of `C_n`,
    -- i.e. `X` is supported ONLY on `I` and `A_{C_n}`!
    -- Take `X = (1/n) * (I + h A_{C_n})` where `h = 1 / (2 cos(π/n))`!
    -- Clearly `X_{xx} = 1/n`, `X_{xy} = 0` on edges of `\overline{C_n}`, `⟨J, X⟩ = 1 + 2h = 1 + 1/cos(π/n)`!
    -- And `X ⪰ 0` because for any `w : ZMod n → ℝ`,
    -- `∑_{x,y} (I + h A)_{xy} w_x w_y = (1/n) ∑_{j=0}^{n-1} (1 + 2 h cos(2π j/n)) |w_hat(j)|^2 ≥ 0`!
    apply le_csInf (Known.lovaszTheta_set_nonempty (cycleGraph n)ᶜ)
    rintro t ⟨d, u, c, hu, hc, ht⟩
    let h : ℝ := 1 / (2 * c_val)
    have hh_pos : 0 < h := by positivity
    -- Show `I + h A_{C_n}` is PSD via DFT: for any `f : ZMod n → ℝ`,
    -- `∑_x f_x^2 + 2 h ∑_x f_x f_{x+1} ≥ 0`.
    have hDFT_psd : ∀ f : ZMod n → ℝ,
        0 ≤ ∑ x : ZMod n, (f x) ^ 2 + 2 * h * ∑ x : ZMod n, f x * f (x + 1) := by
      intro f
      -- Expand `f` in the complex DFT basis `e_j(x) = exp(2π i j x / n)`:
      -- `∑_j (1 + 2 h cos(2π j / n)) ‖∑_x f(x) exp(-2π i j x / n)‖^2 = n (∑_x f_x^2 + 2 h ∑_x f_x f_{x+1})`.
      let ζ : ℕ → ZMod n → ℂ := fun j x =>
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x.val : ℂ) / (n : ℂ))
      have horth : ∀ x y : ZMod n,
          ∑ j : Fin n, ζ j.1 x * star (ζ j.1 y) = if x = y then (n : ℂ) else 0 := by
        intro x y
        by_cases hxy : x = y
        · subst hxy
          simp only [↓reduceIte]
          have hterm : ∀ j : Fin n, ζ j.1 x * star (ζ j.1 x) = 1 := by
            intro j
            simp only [ζ, Complex.star_def, ← Complex.exp_conj]
            rw [← Complex.exp_add]
            have h0 : 2 * Real.pi * Complex.I * (j.1 : ℂ) * (x.val : ℂ) / (n : ℂ) +
                (starRingEnd ℂ) (2 * Real.pi * Complex.I * (j.1 : ℂ) * (x.val : ℂ) / (n : ℂ)) = 0 := by
              simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast,
                map_ofNat]; ring
            rw [h0, Complex.exp_zero]
          simp_rw [hterm]; simp
        · simp only [hxy, ↓reduceIte]
          let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) - (y.val : ℂ)) / (n : ℂ))
          have hterm : ∀ j : Fin n, ζ j.1 x * star (ζ j.1 y) = ω ^ j.1 := by
            intro j
            simp only [ζ, ω, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
              ← Complex.exp_nat_mul]
            congr 1
            simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast,
              map_ofNat]
            ring
          simp_rw [hterm]
          have hω_ne : ω ≠ 1 := by
            intro h1
            rw [Complex.exp_eq_one_iff] at h1
            obtain ⟨m, hm⟩ := h1
            have hre : ((x.val : ℝ) - (y.val : ℝ)) / (n : ℝ) = (m : ℝ) := by
              have hc_eq : (((2 * Real.pi * ((x.val : ℝ) - (y.val : ℝ)) / (n : ℝ) : ℝ) : ℂ)) * Complex.I =
                  (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
                have hlhs : 2 * Real.pi * Complex.I * ((x.val : ℂ) - (y.val : ℂ)) / (n : ℂ) =
                    (((2 * Real.pi * ((x.val : ℝ) - (y.val : ℝ)) / (n : ℝ) : ℝ) : ℂ)) * Complex.I := by
                  push_cast; ring
                have hrhs : (m : ℂ) * (2 * Real.pi * Complex.I) =
                    (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                rw [← hlhs, ← hrhs]; exact hm
              have h2 : 2 * Real.pi * ((x.val : ℝ) - (y.val : ℝ)) / (n : ℝ) =
                  (m : ℝ) * (2 * Real.pi) := by
                exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hc_eq)
              have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
              apply mul_left_cancel₀ hpi
              rw [← mul_div_assoc]
              linarith
            have hdiv : ((x.val : ℤ) - (y.val : ℤ)) = m * (n : ℤ) := by
              have : ((x.val : ℝ) - (y.val : ℝ)) = (m : ℝ) * (n : ℝ) := by
                rwa [div_eq_iff (ne_of_gt hn_pos)] at hre
              exact_mod_cast this
            have hx_lt : x.val < n := ZMod.val_lt x
            have hy_lt : y.val < n := ZMod.val_lt y
            have hm0 : m = 0 := by nlinarith
            subst hm0
            have hval_eq : x.val = y.val := by omega
            exact hxy (ZMod.val_injective n hval_eq)
          have hω_pow : ω ^ n = 1 := by
            simp only [ω, ← Complex.exp_nat_mul]
            rw [Complex.exp_eq_one_iff]
            refine ⟨(x.val : ℤ) - (y.val : ℤ), ?_⟩
            have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            push_cast; field_simp [hn_ne]
          have hgeom := geom_sum_eq hω_ne n
          rw [Fin.sum_univ_eq_sum_range (fun j => ω ^ j), hgeom, hω_pow, sub_self, zero_div]
      -- Each Fourier mode has `1 + 2 h cos(2π j / n) ≥ 0`
      have hmode_nn : ∀ j : Fin n, 0 ≤ 1 + 2 * h * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)) := by
        intro j
        have hcos_ge : -c_val ≤ Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)) := by
          -- `|2π j / n - π| ≥ π / n` since `n = 2k+1` is odd, so `cos(2π j / n) ≥ cos(π - π/n) = -c_val`
          by_cases hj : j.1 ≤ k
          · have h1 : 2 * Real.pi * (j.1 : ℝ) / (n : ℝ) ≤ Real.pi - Real.pi / (n : ℝ) := by
              have hjk : (2 * (j.1 : ℝ) : ℝ) ≤ (n : ℝ) - 1 := by
                have : 2 * j.1 ≤ 2 * k := by omega
                have hn_eq : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (rfl : n = 2 * k + 1)
                have : (2 * (j.1 : ℝ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast this
                linarith
              have hdiv : 2 * Real.pi * (j.1 : ℝ) / (n : ℝ) ≤ ((n : ℝ) - 1) * Real.pi / (n : ℝ) := by
                have : 2 * Real.pi * (j.1 : ℝ) ≤ ((n : ℝ) - 1) * Real.pi := by nlinarith [Real.pi_pos]
                exact div_le_div_of_nonneg_right this (le_of_lt hn_pos)
              calc 2 * Real.pi * (j.1 : ℝ) / (n : ℝ) ≤ ((n : ℝ) - 1) * Real.pi / (n : ℝ) := hdiv
                _ = Real.pi - Real.pi / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
            have hanti := Real.strictAntiOn_cos.antitoneOn
              ⟨by positivity, by linarith [div_pos Real.pi_pos hn_pos]⟩
              ⟨by linarith [div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)],
               by linarith [div_pos Real.pi_pos hn_pos]⟩ h1
            rwa [Real.cos_pi_sub] at hanti
          · have hj' : k + 1 ≤ j.1 := by omega
            have hsym : Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)) =
                Real.cos (2 * Real.pi * ((n - j.1 : ℕ) : ℝ) / (n : ℝ)) := by
              have harg : 2 * Real.pi * ((n - j.1 : ℕ) : ℝ) / (n : ℝ) =
                  2 * Real.pi - 2 * Real.pi * (j.1 : ℝ) / (n : ℝ) := by
                rw [Nat.cast_sub (Nat.le_of_lt j.2)]
                field_simp [ne_of_gt hn_pos]
              rw [harg, Real.cos_two_pi_sub]
            rw [hsym]
            have h1 : 2 * Real.pi * ((n - j.1 : ℕ) : ℝ) / (n : ℝ) ≤ Real.pi - Real.pi / (n : ℝ) := by
              have hjk : 2 * (n - j.1) ≤ 2 * k := by omega
              have hjk_r : (2 * ((n - j.1 : ℕ) : ℝ) : ℝ) ≤ (n : ℝ) - 1 := by
                have hn_eq : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (rfl : n = 2 * k + 1)
                have : (2 * ((n - j.1 : ℕ) : ℝ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hjk
                linarith
              have hdiv : 2 * Real.pi * ((n - j.1 : ℕ) : ℝ) / (n : ℝ) ≤ ((n : ℝ) - 1) * Real.pi / (n : ℝ) := by
                have : 2 * Real.pi * ((n - j.1 : ℕ) : ℝ) ≤ ((n : ℝ) - 1) * Real.pi := by
                  nlinarith [Real.pi_pos]
                exact div_le_div_of_nonneg_right this (le_of_lt hn_pos)
              calc 2 * Real.pi * ((n - j.1 : ℕ) : ℝ) / (n : ℝ) ≤ ((n : ℝ) - 1) * Real.pi / (n : ℝ) := hdiv
                _ = Real.pi - Real.pi / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
            have hanti := Real.strictAntiOn_cos.antitoneOn
              ⟨by positivity, by linarith [div_pos Real.pi_pos hn_pos]⟩
              ⟨by linarith [div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)],
               by linarith [div_pos Real.pi_pos hn_pos]⟩ h1
            rwa [Real.cos_pi_sub] at hanti
        have hmul : 2 * h * (-c_val) = -1 := by
          simp only [h]; field_simp [ne_of_gt hcos_pos]
        nlinarith [mul_le_mul_of_nonneg_left hcos_ge (by positivity : 0 ≤ 2 * h)]
      -- Parseval identity
      have hparseval : (n : ℝ) * (∑ x : ZMod n, (f x) ^ 2 + 2 * h * ∑ x : ZMod n, f x * f (x + 1)) =
          ∑ j : Fin n, (1 + 2 * h * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ))) *
            ‖∑ x : ZMod n, (f x : ℂ) * ζ j.1 x‖ ^ 2 := by
        have hterm_re : ∀ j : Fin n,
            ‖∑ x : ZMod n, (f x : ℂ) * ζ j.1 x‖ ^ 2 =
            (∑ x : ZMod n, ∑ y : ZMod n, (f x : ℂ) * (f y : ℂ) * (ζ j.1 x * star (ζ j.1 y))).re := by
          intro j
          have h1 : ((‖∑ x : ZMod n, (f x : ℂ) * ζ j.1 x‖ ^ 2 : ℝ) : ℂ) =
              (∑ x : ZMod n, (f x : ℂ) * ζ j.1 x) * star (∑ y : ZMod n, (f y : ℂ) * ζ j.1 y) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have h2 := congrArg Complex.re h1
          rw [Complex.ofReal_re] at h2
          rw [h2, star_sum, Finset.sum_mul]
          congr 1; apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _
          simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
          ring
        have hstep_cos : ∀ (j : Fin n) (x : ZMod n),
            (2 * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)) : ℂ) * ζ j.1 x =
            ζ j.1 (x + 1) + ζ j.1 (x - 1) := by
          intro j x
          have hshift : ∀ (s : ℤ) (y : ZMod n), ((y.val : ℤ) - (x.val : ℤ)) % (n : ℤ) = s % (n : ℤ) →
              ζ j.1 y = ζ j.1 x * Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) * (s : ℂ) / (n : ℂ)) := by
            intro s y hmod
            have hdvd : (n : ℤ) ∣ ((y.val : ℤ) - (x.val : ℤ) - s) :=
              Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
            obtain ⟨q, hq⟩ := hdvd
            simp only [ζ, ← Complex.exp_add]
            rw [Complex.exp_eq_exp_iff_exists_int]
            refine ⟨(j.1 : ℤ) * q, ?_⟩
            have hq_c : (y.val : ℂ) = (x.val : ℂ) + (s : ℂ) + (n : ℂ) * (q : ℂ) := by
              have : (y.val : ℤ) = (x.val : ℤ) + s + (n : ℤ) * q := by linarith
              exact_mod_cast this
            rw [hq_c]
            have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            push_cast; field_simp [hn_ne]
          have hplus : ζ j.1 (x + 1) = ζ j.1 x * Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ)) := by
            have h := hshift 1 (x + 1) (by
              have h1 : (((x + 1).val : ℤ) : ZMod n) - ((x.val : ℤ) : ZMod n) = (1 : ZMod n) := by simp
              have h2 : ((((x + 1).val : ℤ) - (x.val : ℤ) - 1 : ℤ) : ZMod n) = 0 := by
                push_cast; rw [sub_eq_zero]; exact h1
              exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
                (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2)))
            simpa using h
          have hminus : ζ j.1 (x - 1) = ζ j.1 x * Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ))) := by
            have h := hshift (-1) (x - 1) (by
              have h1 : (((x - 1).val : ℤ) : ZMod n) - ((x.val : ℤ) : ZMod n) = (-1 : ZMod n) := by simp
              have h2 : ((((x - 1).val : ℤ) - (x.val : ℤ) - (-1) : ℤ) : ZMod n) = 0 := by
                push_cast at h1 ⊢; linear_combination h1
              exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
                (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2)))
            simpa [neg_div, mul_neg] using h
          rw [hplus, hminus, ← mul_add]
          have hcos_exp : (2 * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)) : ℂ) =
              Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ)) +
              Complex.exp (-(2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ))) := by
            rw [Complex.ofReal_cos, Complex.cos]
            have h1 : ((2 * Real.pi * (j.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I =
                2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ) := by push_cast; ring
            have h2 : -((2 * Real.pi * (j.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I =
                -(2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ)) := by push_cast; ring
            rw [h1, h2]
            ring
          rw [hcos_exp, mul_comm]
        -- Now sum over `j`
        have hsum1 : ∑ j : Fin n, ‖∑ x : ZMod n, (f x : ℂ) * ζ j.1 x‖ ^ 2 =
            (n : ℝ) * ∑ x : ZMod n, (f x) ^ 2 := by
          simp_rw [hterm_re]
          rw [← Complex.re_sum, Finset.sum_comm]
          have hswap : ∑ x : ZMod n, ∑ j : Fin n, ∑ y : ZMod n,
              (f x : ℂ) * (f y : ℂ) * (ζ j.1 x * star (ζ j.1 y)) =
              ∑ x : ZMod n, (f x : ℂ) * (f x : ℂ) * (n : ℂ) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            rw [Finset.sum_eq_single x]
            · rw [← Finset.mul_sum, horth x x]; simp
            · intro y _ hyx; rw [← Finset.mul_sum, horth x y]; simp [Ne.symm hyx]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hswap, Complex.re_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _
          simp only [← Complex.ofReal_mul, ← Complex.ofReal_natCast, Complex.ofReal_re, sq]
          ring
        have hsum2 : ∑ j : Fin n, 2 * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)) *
            ‖∑ x : ZMod n, (f x : ℂ) * ζ j.1 x‖ ^ 2 =
            (n : ℝ) * (2 * ∑ x : ZMod n, f x * f (x + 1)) := by
          have hstep2 : ∀ j : Fin n,
              2 * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)) *
                ‖∑ x : ZMod n, (f x : ℂ) * ζ j.1 x‖ ^ 2 =
              (∑ x : ZMod n, ∑ y : ZMod n,
                (f x : ℂ) * (f y : ℂ) * ((ζ j.1 (x + 1) + ζ j.1 (x - 1)) * star (ζ j.1 y))).re := by
            intro j
            rw [hterm_re j]
            have h1 : ((2 * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
                (∑ x : ZMod n, ∑ y : ZMod n, (f x : ℂ) * (f y : ℂ) * (ζ j.1 x * star (ζ j.1 y))) =
                ∑ x : ZMod n, ∑ y : ZMod n,
                  (f x : ℂ) * (f y : ℂ) * ((ζ j.1 (x + 1) + ζ j.1 (x - 1)) * star (ζ j.1 y)) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
              rw [← hstep_cos j x]; push_cast; ring
            have h2 := congrArg Complex.re h1
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h2
            exact h2
          simp_rw [hstep2]
          rw [← Complex.re_sum, Finset.sum_comm]
          have hswap : ∑ x : ZMod n, ∑ j : Fin n, ∑ y : ZMod n,
              (f x : ℂ) * (f y : ℂ) * ((ζ j.1 (x + 1) + ζ j.1 (x - 1)) * star (ζ j.1 y)) =
              ∑ x : ZMod n, (f x : ℂ) * ((f (x + 1) : ℂ) + (f (x - 1) : ℂ)) * (n : ℂ) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            have hsplit_y : ∀ y : ZMod n,
                ∑ j : Fin n, (f x : ℂ) * (f y : ℂ) * ((ζ j.1 (x + 1) + ζ j.1 (x - 1)) * star (ζ j.1 y)) =
                (f x : ℂ) * (f y : ℂ) * ((if x + 1 = y then (n : ℂ) else 0) +
                  (if x - 1 = y then (n : ℂ) else 0)) := by
              intro y
              rw [← Finset.mul_sum]
              congr 1
              simp_rw [add_mul, Finset.sum_add_distrib, horth]
            simp_rw [hsplit_y, mul_add, Finset.sum_add_distrib]
            have hs1 : ∑ y : ZMod n, (f x : ℂ) * (f y : ℂ) * (if x + 1 = y then (n : ℂ) else 0) =
                (f x : ℂ) * (f (x + 1) : ℂ) * (n : ℂ) := by
              rw [Finset.sum_eq_single (x + 1)]
              · simp
              · intro y _ hy; simp [Ne.symm hy]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hs2 : ∑ y : ZMod n, (f x : ℂ) * (f y : ℂ) * (if x - 1 = y then (n : ℂ) else 0) =
                (f x : ℂ) * (f (x - 1) : ℂ) * (n : ℂ) := by
              rw [Finset.sum_eq_single (x - 1)]
              · simp
              · intro y _ hy; simp [Ne.symm hy]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hs1, hs2]; ring
          rw [hswap, Complex.re_sum]
          have hre_sum : ∑ x : ZMod n, ((f x : ℂ) * ((f (x + 1) : ℂ) + (f (x - 1) : ℂ)) * (n : ℂ)).re =
              (n : ℝ) * (∑ x : ZMod n, f x * f (x + 1) + ∑ x : ZMod n, f x * f (x - 1)) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _
            rw [← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
              ← Complex.ofReal_mul, Complex.ofReal_re]
            ring
          have hshift_eq : ∑ x : ZMod n, f x * f (x - 1) = ∑ x : ZMod n, f x * f (x + 1) := by
            rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun x => f x * f (x - 1))]
            apply Finset.sum_congr rfl; intro x _
            simp [mul_comm]
          rw [hre_sum, hshift_eq]; ring
        have hcomb : ∑ j : Fin n, (1 + 2 * h * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ))) *
            ‖∑ x : ZMod n, (f x : ℂ) * ζ j.1 x‖ ^ 2 =
            ∑ j : Fin n, ‖∑ x : ZMod n, (f x : ℂ) * ζ j.1 x‖ ^ 2 +
            h * ∑ j : Fin n, 2 * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ)) *
              ‖∑ x : ZMod n, (f x : ℂ) * ζ j.1 x‖ ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [hcomb, hsum1, hsum2]; ring
      have hnn : 0 ≤ ∑ j : Fin n, (1 + 2 * h * Real.cos (2 * Real.pi * (j.1 : ℝ) / (n : ℝ))) *
          ‖∑ x : ZMod n, (f x : ℂ) * ζ j.1 x‖ ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hmode_nn j) (sq_nonneg _)
      rw [← hparseval] at hnn
      nlinarith [hn_pos]
    -- Apply `hDFT_psd` to each coordinate `i : Fin d` of `w_x = u_x / ⟨c, u_x⟩ - c`
    let w : ZMod n → Fin d → ℝ := fun x i => u x i / (∑ j : Fin d, c j * u x j) - c i
    have hsum_psd : 0 ≤ ∑ i : Fin d,
        (∑ x : ZMod n, (w x i) ^ 2 + 2 * h * ∑ x : ZMod n, w x i * w (x + 1) i) :=
      Finset.sum_nonneg fun i _ => hDFT_psd (fun x => w x i)
    have hw_diag : ∀ x : ZMod n, ∑ i : Fin d, (w x i) ^ 2 = 1 / (∑ j : Fin d, c j * u x j) ^ 2 - 1 := by
      intro x
      set cx := ∑ j : Fin d, c j * u x j
      have hcx : cx ≠ 0 := (ht x).1
      have h1 : ∑ i : Fin d, (u x i / cx - c i) ^ 2 =
          (∑ i : Fin d, (u x i) ^ 2) / cx ^ 2 - 2 * ((∑ i : Fin d, c i * u x i) / cx) +
          ∑ i : Fin d, (c i) ^ 2 := by
        simp_rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; field_simp [hcx]; ring
      simp only [w]
      rw [h1, hu.1 x, hc, div_self hcx]; ring
    have hw_adj : ∀ x : ZMod n, ∑ i : Fin d, w x i * w (x + 1) i = -1 := by
      intro x
      set cx := ∑ j : Fin d, c j * u x j
      set cy := ∑ j : Fin d, c j * u (x + 1) j
      have hcx : cx ≠ 0 := (ht x).1
      have hcy : cy ≠ 0 := (ht (x + 1)).1
      have hne_x : x ≠ x + 1 := by
        intro heq
        have h1 : (1 : ZMod n) = 0 := by linear_combination -heq
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_one'' (by omega), ZMod.val_zero] at h2; omega
      have hnadj : ¬ (cycleGraph n)ᶜ.Adj x (x + 1) := by
        intro h; exact h.2 ⟨hne_x, Or.inr (by ring)⟩
      have hu0 : ∑ i : Fin d, u x i * u (x + 1) i = 0 := hu.2 x (x + 1) hne_x hnadj
      have h1 : ∑ i : Fin d, (u x i / cx - c i) * (u (x + 1) i / cy - c i) =
          (∑ i : Fin d, u x i * u (x + 1) i) / (cx * cy) -
          (∑ i : Fin d, c i * u x i) / cx -
          (∑ i : Fin d, c i * u (x + 1) i) / cy +
          ∑ i : Fin d, (c i) ^ 2 := by
        simp_rw [Finset.sum_div, sq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; field_simp [hcx, hcy]; ring
      simp only [w]
      rw [h1, hu0, zero_div, div_self hcx, div_self hcy, hc]; ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (f := fun i x => w x i * w (x + 1) i)] at hsum_psd
    simp_rw [hw_diag, hw_adj] at hsum_psd
    have hupper : ∑ x : ZMod n, (1 / (∑ j : Fin d, c j * u x j) ^ 2 - 1) ≤ (n : ℝ) * (t - 1) := by
      calc ∑ x : ZMod n, (1 / (∑ j : Fin d, c j * u x j) ^ 2 - 1)
          ≤ ∑ _x : ZMod n, (t - 1) := Finset.sum_le_sum (fun x _ => by linarith [(ht x).2])
        _ = (n : ℝ) * (t - 1) := by simp [ZMod.card, nsmul_eq_mul]; ring
    have hsum_neg : ∑ _x : ZMod n, (-1 : ℝ) = -(n : ℝ) := by simp [ZMod.card]
    rw [hsum_neg] at hsum_psd
    have h2h : 2 * h = 1 / c_val := by simp only [h]; field_simp [ne_of_gt hcos_pos]
    nlinarith [hn_pos, h2h, hupper, hsum_psd]

/-- Corollary 1(a): For every odd `n = 2k+1 ≥ 5`, `\beta_*(\overline{C_n}) = 2 < 1 + 1/\cos(\pi/n) = \vartheta(\overline{C_n})`. -/
theorem corollary_beta_families_a (k : ℕ) (hk : 2 ≤ k) :
    let n := 2 * k + 1
    betaStar (cycleGraph n)ᶜ = 2 ∧
    (2 : ℝ) < 1 + 1 / Real.cos (Real.pi / (n : ℝ)) ∧
    1 + 1 / Real.cos (Real.pi / (n : ℝ)) = lovaszTheta (cycleGraph n)ᶜ := by
  intro n
  have hn5 : 5 ≤ n := by omega
  haveI : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcos_pos : 0 < Real.cos (Real.pi / (n : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos, div_pos Real.pi_pos hn_pos]
    · have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
      exact (div_lt_div_iff_of_pos_left Real.pi_pos hn_pos (by norm_num)).mpr this
  have hcos_lt_one : Real.cos (Real.pi / (n : ℝ)) < 1 := by
    have hpi_n_pos : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hn_pos
    have hpi_n_lt : Real.pi / (n : ℝ) < Real.pi :=
      div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n))
    have h1 := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
      ⟨le_of_lt hpi_n_pos, le_of_lt hpi_n_lt⟩ hpi_n_pos
    simpa [Real.cos_zero] using h1
  refine ⟨?_, ?_, (lovaszTheta_cycleGraph_compl k (by omega)).symm⟩
  · apply le_antisymm
    · -- Upper bound `\beta_*(\overline{C_n}) ≤ 2` via the localized 2-clique POVM
      have hne_swp : { val : ℝ | ∃ (d : ℕ) (C : StateWeightedPacking (cycleGraph n)ᶜ d),
          val = (∑ x : ZMod n, (C.M x).trace.re) / C.H.trace.re }.Nonempty := by
        let C0 : StateWeightedPacking (cycleGraph n)ᶜ 1 :=
          { hd := Nat.one_pos, M := fun _ => 0, H := 1,
            pos := fun _ => Matrix.PosSemidef.zero,
            le_H := fun _ => by simp [Matrix.PosSemidef.one],
            trace_H_pos := by simp, ortho := fun _ _ _ => by simp }
        exact ⟨_, 1, C0, rfl⟩
      apply csSup_le hne_swp
      rintro val ⟨d, C, rfl⟩
      let P : ZMod n → Matrix (Fin d) (Fin d) ℂ := fun x => suppProj (C.pos x)
      have hP_herm : ∀ x, (P x).IsHermitian := fun x => suppProj_isHermitian (C.pos x)
      have hP_idemp : ∀ x, P x * P x = P x := fun x => suppProj_idemp (C.pos x)
      have hP_ortho : ∀ x y, (cycleGraph n)ᶜ.Adj x y → P x * P y = 0 := fun x y hxy =>
        suppProj_mul_suppProj_eq_zero (C.pos x) (C.pos y) (C.ortho x y hxy)
      -- Define `K_plus x = { x + (2j + 1) | j < k }` and `K_minus x = { x + (2j + 2) | j < k }`
      let Kp : ZMod n → Finset (ZMod n) := fun x =>
        Finset.univ.image (fun j : Fin k => x + ((2 * j.1 + 1 : ℕ) : ZMod n))
      let Km : ZMod n → Finset (ZMod n) := fun x =>
        Finset.univ.image (fun j : Fin k => x + ((2 * j.1 + 2 : ℕ) : ZMod n))
      have hKp_clique : ∀ x, (cycleGraph n)ᶜ.IsClique (Kp x : Set (ZMod n)) := by
        intro x u hu v hv huv
        simp only [Kp, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
        obtain ⟨j1, rfl⟩ := hu
        obtain ⟨j2, rfl⟩ := hv
        refine ⟨huv, fun hadj => ?_⟩
        -- `(2 j1 + 1) - (2 j2 + 1) = ±1` in `ZMod (2k+1)` is impossible for `j1, j2 < k`!
        have hdiff_ne : ∀ a b : Fin k, ((2 * a.1 + 1 : ℕ) : ZMod n) - ((2 * b.1 + 1 : ℕ) : ZMod n) ≠ 1 := by
          intro a b heq
          have h1 : (((2 * (a.1 : ℤ) - 2 * (b.1 : ℤ) - 1 : ℤ) : ZMod n)) = 0 := by
            push_cast at heq ⊢; linear_combination heq
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
          obtain ⟨q, hq⟩ := h1
          have ha : (a.1 : ℤ) < (k : ℤ) := by exact_mod_cast a.2
          have hb : (b.1 : ℤ) < (k : ℤ) := by exact_mod_cast b.2
          have hn_z : (n : ℤ) = 2 * (k : ℤ) + 1 := by omega
          have hq0 : q = 0 := by nlinarith
          subst hq0; omega
        rcases hadj.2 with h1 | h2
        · exact hdiff_ne j1 j2 (by linear_combination h1)
        · exact hdiff_ne j2 j1 (by linear_combination h2)
      have hKm_clique : ∀ x, (cycleGraph n)ᶜ.IsClique (Km x : Set (ZMod n)) := by
        intro x u hu v hv huv
        simp only [Km, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
        obtain ⟨j1, rfl⟩ := hu
        obtain ⟨j2, rfl⟩ := hv
        refine ⟨huv, fun hadj => ?_⟩
        have hdiff_ne : ∀ a b : Fin k, ((2 * a.1 + 2 : ℕ) : ZMod n) - ((2 * b.1 + 2 : ℕ) : ZMod n) ≠ 1 := by
          intro a b heq
          have h1 : (((2 * (a.1 : ℤ) - 2 * (b.1 : ℤ) - 1 : ℤ) : ZMod n)) = 0 := by
            push_cast at heq ⊢; linear_combination heq
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
          obtain ⟨q, hq⟩ := h1
          have ha : (a.1 : ℤ) < (k : ℤ) := by exact_mod_cast a.2
          have hb : (b.1 : ℤ) < (k : ℤ) := by exact_mod_cast b.2
          have hn_z : (n : ℤ) = 2 * (k : ℤ) + 1 := by omega
          have hq0 : q = 0 := by nlinarith
          subst hq0; omega
        rcases hadj.2 with h1 | h2
        · exact hdiff_ne j1 j2 (by linear_combination h1)
        · exact hdiff_ne j2 j1 (by linear_combination h2)
      let Y : ZMod n → Matrix (Fin d) (Fin d) ℂ := fun x =>
        (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) • P x +
        (((1 : ℝ) / (2 * (n : ℝ)) : ℝ) : ℂ) • (1 - ∑ u ∈ Kp x, P u) +
        (((1 : ℝ) / (2 * (n : ℝ)) : ℝ) : ℂ) • (1 - ∑ u ∈ Km x, P u)
      have hY_pos : ∀ x, (Y x).PosSemidef := fun x =>
        ((posSemidef_smul_real (suppProj_posSemidef (C.pos x)) (by positivity)).add
          (posSemidef_smul_real (sum_ortho_proj_le_one (Kp x) P (fun u _ => hP_herm u)
            (fun u _ => hP_idemp u) (fun u hu v hv huv => hP_ortho u v (hKp_clique x hu hv huv)))
            (by positivity))).add
          (posSemidef_smul_real (sum_ortho_proj_le_one (Km x) P (fun u _ => hP_herm u)
            (fun u _ => hP_idemp u) (fun u hu v hv huv => hP_ortho u v (hKm_clique x hu hv huv)))
            (by positivity))
      -- Completeness `∑_x Y_x = 1`
      have hKp_inj : ∀ x, Function.Injective (fun j : Fin k => x + ((2 * j.1 + 1 : ℕ) : ZMod n)) := by
        intro x j1 j2 heq
        have h1 : (((2 * (j1.1 : ℤ) - 2 * (j2.1 : ℤ) : ℤ) : ZMod n)) = 0 := by
          push_cast at heq ⊢; linear_combination heq
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
        obtain ⟨q, hq⟩ := h1
        have hj1 : (j1.1 : ℤ) < (k : ℤ) := by exact_mod_cast j1.2
        have hj2 : (j2.1 : ℤ) < (k : ℤ) := by exact_mod_cast j2.2
        have hn_z : (n : ℤ) = 2 * (k : ℤ) + 1 := by omega
        have hq0 : q = 0 := by nlinarith
        subst hq0; exact Fin.ext (by omega)
      have hKm_inj : ∀ x, Function.Injective (fun j : Fin k => x + ((2 * j.1 + 2 : ℕ) : ZMod n)) := by
        intro x j1 j2 heq
        have h1 : (((2 * (j1.1 : ℤ) - 2 * (j2.1 : ℤ) : ℤ) : ZMod n)) = 0 := by
          push_cast at heq ⊢; linear_combination heq
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
        obtain ⟨q, hq⟩ := h1
        have hj1 : (j1.1 : ℤ) < (k : ℤ) := by exact_mod_cast j1.2
        have hj2 : (j2.1 : ℤ) < (k : ℤ) := by exact_mod_cast j2.2
        have hn_z : (n : ℤ) = 2 * (k : ℤ) + 1 := by omega
        have hq0 : q = 0 := by nlinarith
        subst hq0; exact Fin.ext (by omega)
      have hsum_Kp : ∑ x : ZMod n, ∑ u ∈ Kp x, P u = (k : ℂ) • ∑ u : ZMod n, P u := by
        have h1 : ∀ x, ∑ u ∈ Kp x, P u = ∑ j : Fin k, P (x + ((2 * j.1 + 1 : ℕ) : ZMod n)) :=
          fun x => Finset.sum_image (fun a _ b _ h => hKp_inj x h)
        simp_rw [h1]
        rw [Finset.sum_comm]
        have h2 : ∀ j : Fin k, ∑ x : ZMod n, P (x + ((2 * j.1 + 1 : ℕ) : ZMod n)) = ∑ u : ZMod n, P u :=
          fun j => Equiv.sum_comp (Equiv.addRight ((2 * j.1 + 1 : ℕ) : ZMod n)) P
        simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
      have hsum_Km : ∑ x : ZMod n, ∑ u ∈ Km x, P u = (k : ℂ) • ∑ u : ZMod n, P u := by
        have h1 : ∀ x, ∑ u ∈ Km x, P u = ∑ j : Fin k, P (x + ((2 * j.1 + 2 : ℕ) : ZMod n)) :=
          fun x => Finset.sum_image (fun a _ b _ h => hKm_inj x h)
        simp_rw [h1]
        rw [Finset.sum_comm]
        have h2 : ∀ j : Fin k, ∑ x : ZMod n, P (x + ((2 * j.1 + 2 : ℕ) : ZMod n)) = ∑ u : ZMod n, P u :=
          fun j => Equiv.sum_comp (Equiv.addRight ((2 * j.1 + 2 : ℕ) : ZMod n)) P
        simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
      have hY_sum : ∑ x : ZMod n, Y x = 1 := by
        simp only [Y, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ, hsum_Kp, hsum_Km]
        simp only [smul_sub, smul_smul]
        ext a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hn_c]; ring
      -- Lower bound `Re Tr(Y_x M_x) ≥ (1/2) Re Tr(M_x)`
      have hY_lower : ∀ x : ZMod n, (1 / 2 : ℝ) * (C.M x).trace.re ≤ (Y x * C.M x).trace.re := by
        intro x
        have hKp_M : (∑ u ∈ Kp x, P u) * C.M x = P (x + 1) * C.M x := by
          rw [Finset.sum_mul, Finset.sum_eq_single (x + 1)]
          · intro u hu hux1
            simp only [Kp, Finset.mem_image, Finset.mem_univ, true_and] at hu
            obtain ⟨j, rfl⟩ := hu
            apply suppProj_mul_eq_zero_of_mul_eq_zero (C.pos _) (C.ortho _ x ?_)
            refine ⟨by
              intro heq
              have h1 : ((2 * j.1 + 1 : ℕ) : ZMod n) = 0 := by linear_combination heq
              have h2 := congrArg ZMod.val h1
              rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h2; omega, fun hadj => ?_⟩
            rcases hadj.2 with h1 | h2
            · exact hux1 (by linear_combination h1)
            · have h3 : ((2 * j.1 + 2 : ℕ) : ZMod n) = 0 := by
                push_cast at h2 ⊢; linear_combination -h2
              have h4 := congrArg ZMod.val h3
              rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h4; omega
          · intro hmem
            exfalso; apply hmem
            simp only [Kp, Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨⟨0, by omega⟩, by simp⟩
        have hKm_M : (∑ u ∈ Km x, P u) * C.M x = P (x - 1) * C.M x := by
          rw [Finset.sum_mul, Finset.sum_eq_single (x - 1)]
          · intro u hu hux1
            simp only [Km, Finset.mem_image, Finset.mem_univ, true_and] at hu
            obtain ⟨j, rfl⟩ := hu
            apply suppProj_mul_eq_zero_of_mul_eq_zero (C.pos _) (C.ortho _ x ?_)
            refine ⟨by
              intro heq
              have h1 : ((2 * j.1 + 2 : ℕ) : ZMod n) = 0 := by linear_combination heq
              have h2 := congrArg ZMod.val h1
              rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h2; omega, fun hadj => ?_⟩
            rcases hadj.2 with h1 | h2
            · have h3 : ((2 * j.1 + 1 : ℕ) : ZMod n) = 0 := by
                push_cast at h1 ⊢; linear_combination h1
              have h4 := congrArg ZMod.val h3
              rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h4; omega
            · apply hux1
              have h3 : ((2 * j.1 + 2 : ℕ) : ZMod n) = -1 := by linear_combination -h2
              rw [h3]; ring
          · intro hmem
            exfalso; apply hmem
            simp only [Km, Finset.mem_image, Finset.mem_univ, true_and]
            refine ⟨⟨k - 1, by omega⟩, ?_⟩
            have h1 : (2 * (k - 1) + 2 : ℕ) = n - 1 := by omega
            rw [h1]
            have h2 : ((n - 1 : ℕ) : ZMod n) = -1 := by
              have : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
                norm_cast; rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]; exact ZMod.natCast_self n
              linear_combination this
            rw [h2]; ring
        -- `x + 1` and `x - 1` are adjacent in `\overline{C_n}` (since `n ≥ 5`)
        have hadj_pm : (cycleGraph n)ᶜ.Adj (x + 1) (x - 1) := by
          refine ⟨by
            intro heq
            have h1 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination heq
            have h2 := congrArg ZMod.val h1
            rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h2; omega, fun hadj => ?_⟩
          rcases hadj.2 with h1 | h2
          · have h3 : ((1 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination h1
            have h4 := congrArg ZMod.val h3
            rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h4; omega
          · have h3 : ((3 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -h2
            have h4 := congrArg ZMod.val h3
            rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at h4; omega
        have hPpm_le : (1 - (P (x + 1) + P (x - 1))).PosSemidef := by
          have hpair := sum_ortho_proj_le_one ({x + 1, x - 1} : Finset (ZMod n)) P
            (fun u _ => hP_herm u) (fun u _ => hP_idemp u)
            (fun u hu v hv huv => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
              · exact absurd rfl huv
              · exact hP_ortho _ _ hadj_pm
              · exact hP_ortho _ _ hadj_pm.symm
              · exact absurd rfl huv)
          have hne_pm : x + 1 ≠ x - 1 := (cycleGraph n)ᶜ.ne_of_adj hadj_pm
          rwa [Finset.sum_pair hne_pm] at hpair
        have htr_pm : ((P (x + 1) + P (x - 1)) * C.M x).trace.re ≤ (C.M x).trace.re := by
          have h := trace_mul_le_of_le_left hPpm_le (C.pos x)
          simpa using h
        have hPxM : P x * C.M x = C.M x := suppProj_mul_self (C.pos x)
        have hYx_tr : (Y x * C.M x).trace.re =
            ((k : ℝ) + 1) / (n : ℝ) * (C.M x).trace.re -
            (1 / (2 * (n : ℝ))) * ((P (x + 1) + P (x - 1)) * C.M x).trace.re := by
          simp only [Y, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
            hKp_M, hKm_M, hPxM, Matrix.trace_add, Matrix.trace_smul,
            Matrix.trace_sub, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.sub_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          ring
        rw [hYx_tr]
        have hn_eq : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (rfl : n = 2 * k + 1)
        have hstep : (1 / (2 * (n : ℝ))) * ((P (x + 1) + P (x - 1)) * C.M x).trace.re ≤
            (1 / (2 * (n : ℝ))) * (C.M x).trace.re :=
          mul_le_mul_of_nonneg_left htr_pm (by positivity)
        have hval : ((k : ℝ) + 1) / (n : ℝ) * (C.M x).trace.re -
            (1 / (2 * (n : ℝ))) * (C.M x).trace.re = (1 / 2 : ℝ) * (C.M x).trace.re := by
          rw [hn_eq]; field_simp [(by positivity : (2 * (k : ℝ) + 1) ≠ 0)]; ring
        linarith
      have hweak := discrim_weak_duality ⟨hY_pos, hY_sum⟩ C.le_H
      have hsum := (Finset.sum_le_sum (fun x _ => hY_lower x)).trans hweak
      rw [← Finset.mul_sum] at hsum
      rw [div_le_iff₀ C.trace_H_pos]
      linarith
    · -- Lower bound `2 ≤ \beta_*(\overline{C_n})` from the independent set `{0, 1}` in `\overline{C_n}`
      have h2_le_indep : 2 ≤ indepNumber (cycleGraph n)ᶜ := by
        refine Known.le_indepNumber_iff.mpr ⟨{0, 1}, ?_, ?_⟩
        · intro u hu v hv hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact hadj.1 rfl
          · exact hadj.2 ⟨hadj.1, Or.inr (by ring)⟩
          · exact hadj.2 ⟨hadj.1, Or.inl (by ring)⟩
          · exact hadj.1 rfl
        · have h01 : (0 : ZMod n) ≠ 1 := by
            intro h
            have h1 := congrArg ZMod.val h
            rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at h1; omega
          rw [Finset.card_pair h01]
      have hhier := (prop_hierarchy_a (cycleGraph n)ᶜ).1
      have h2_r : (2 : ℝ) ≤ (indepNumber (cycleGraph n)ᶜ : ℝ) := by exact_mod_cast h2_le_indep
      linarith [hhier.1, hhier.2.1, hhier.2.2.1]
  · -- `2 < 1 + 1 / cos(π / n)` since `0 < cos(π / n) < 1`
    have h1 : 1 < 1 / Real.cos (Real.pi / (n : ℝ)) := (one_lt_div hcos_pos).mpr hcos_lt_one
    linarith

/-! ## Corollary 1(b): Co-Petersen Graph `\overline{\mathrm{Pet}}` -/

/-- The 10-vertex co-Petersen graph `\overline{\mathrm{Pet}}` on 2-element subsets of `Fin 5`,
    adjacent iff distinct and intersecting. -/
def coPetersenGraph : SimpleGraph { s : Finset (Fin 5) // s.card = 2 } where
  Adj x y := x ≠ y ∧ (x.1 ∩ y.1).Nonempty
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by rwa [Finset.inter_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel coPetersenGraph.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (x.1 ∩ y.1).Nonempty))

/-- Corollary 1(b): `\beta_*(\overline{\mathrm{Pet}}) ≤ 30/13 < 5/2 = \vartheta(\overline{\mathrm{Pet}})`. -/
theorem corollary_beta_families_b :
    betaStar coPetersenGraph ≤ 30 / 13 ∧
    (30 / 13 : ℝ) < 5 / 2 ∧
    lovaszTheta coPetersenGraph = 5 / 2 := by
  have hcard : Fintype.card { s : Finset (Fin 5) // s.card = 2 } = 10 := by decide
  haveI : Nonempty { s : Finset (Fin 5) // s.card = 2 } :=
    Fintype.card_pos_iff.mp (by omega)
  -- `coPetersenGraph` is `srg(10, 6, 3, 4)` with `r = 1, s = -2`
  have hsrg : IsSRG coPetersenGraph 10 6 3 4 := by
    refine ⟨hcard, ?_, ?_, ?_⟩ <;> decide
  have htheta : lovaszTheta coPetersenGraph = 5 / 2 := by
    have h := lovaszTheta_srg coPetersenGraph hsrg (by norm_num) (by norm_num)
      (r := 1) (s := -2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  refine ⟨?_, by norm_num, htheta⟩
  -- 5 star 4-cliques covering each vertex `r = 2` times
  let K : Fin 5 → Finset { s : Finset (Fin 5) // s.card = 2 } :=
    fun e => Finset.univ.filter (fun x => e ∈ x.1)
  have hK_clique : ∀ e : Fin 5, coPetersenGraph.IsClique (K e : Set _) := by
    intro e x hx y hy hxy
    simp only [K, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact ⟨hxy, ⟨e, Finset.mem_inter.mpr ⟨hx, hy⟩⟩⟩
  have hK_card : ∀ e : Fin 5, (K e).card = 4 := by decide
  have hK_cover : ∀ x : { s : Finset (Fin 5) // s.card = 2 },
      (Finset.univ.filter (fun e : Fin 5 => x ∈ K e)).card = 2 := by decide
  -- For every `x`, `coPetersenGraph[N^c(x)]` is a complete graph `K_3` (`ϑ ≤ 1`)
  have hθ_nc : ∀ x : { s : Finset (Fin 5) // s.card = 2 },
      lovaszTheta (nonNeighborSubgraph coPetersenGraph x) ≤ 1 := by
    intro x
    -- Constant unit vector `u_y = (1)`, `c = (1)` is an orthonormal rep of a complete graph!
    have hcomplete : ∀ u v : { u : { s : Finset (Fin 5) // s.card = 2 } // u ≠ x ∧ ¬ coPetersenGraph.Adj u x },
        u ≠ v → (nonNeighborSubgraph coPetersenGraph x).Adj u v := by
      have hall : ∀ (a b c : { s : Finset (Fin 5) // s.card = 2 }),
          b ≠ a → ¬ coPetersenGraph.Adj b a → c ≠ a → ¬ coPetersenGraph.Adj c a →
          b ≠ c → coPetersenGraph.Adj b c := by decide
      intro u v huv
      exact hall x u.1 v.1 u.2.1 u.2.2 v.2.1 v.2.2 (Subtype.coe_ne_coe.mpr huv)
    have hne_sub : Nonempty { u : { s : Finset (Fin 5) // s.card = 2 } // u ≠ x ∧ ¬ coPetersenGraph.Adj u x } :=
      Fintype.card_pos_iff.mp (by revert x; decide)
    apply csInf_le (Known.lovaszTheta_set_bddBelow (nonNeighborSubgraph coPetersenGraph x))
    refine ⟨1, fun _ _ => 1, fun _ => 1, ⟨fun _ => by simp, fun u v huv hnadj =>
      absurd (hcomplete u v huv) hnadj⟩, by simp, fun _ => by simp⟩
  have hlin := theorem_linear_povm coPetersenGraph K (ω := 4) (r := 2)
    (by norm_num) (by omega) (by norm_num) hK_clique hK_card hK_cover 1 hθ_nc
    (by rw [hcard]; norm_num)
  rw [hcard] at hlin
  norm_num at hlin
  exact hlin

/-! ## Corollary 1(c)–(d): Classical Generalized Quadrangles `Q^-(5,q)` and McLaughlin Graph `McL` -/

/-- Corollary 1(c): For any collinearity graph `G_q` of `Q^-(5,q)` (`q ≥ 2`), i.e.,
    an `srg((q+1)(q^3+1), q(q^2+1), q-1, q^2+1)` whose lines form `(q+1)`-cliques covering
    each vertex `q^2+1` times and whose second subconstituents `G_q[N^c(x)]` are
    `srg(q^4, (q-1)(q^2+1), q-2, q(q-1))`,
    `\beta_*(G_q) ≤ q^2(q+1)(q^3+1)/(q^3+q^2+q-1) < q^3+1 = \vartheta(G_q)`. -/
theorem corollary_beta_families_c {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (hq : 2 ≤ q)
    (hsrg : IsSRG G ((q + 1) * (q ^ 3 + 1)) (q * (q ^ 2 + 1)) (q - 1) (q ^ 2 + 1))
    {m : ℕ} (K : Fin m → Finset V)
    (hK_clique : ∀ j, G.IsClique (K j : Set V))
    (hK_card : ∀ j, (K j).card = q + 1)
    (hK_cover : ∀ x : V, (Finset.univ.filter (fun j : Fin m => x ∈ K j)).card = q ^ 2 + 1)
    (hsub : ∀ x : V,
      IsSRG (nonNeighborSubgraph G x) (q ^ 4) ((q - 1) * (q ^ 2 + 1)) (q - 2) (q * (q - 1))) :
    betaStar G ≤ ((q : ℝ) ^ 2 * ((q : ℝ) + 1) * ((q : ℝ) ^ 3 + 1)) /
      ((q : ℝ) ^ 3 + (q : ℝ) ^ 2 + (q : ℝ) - 1) ∧
    ((q : ℝ) ^ 2 * ((q : ℝ) + 1) * ((q : ℝ) ^ 3 + 1)) /
      ((q : ℝ) ^ 3 + (q : ℝ) ^ 2 + (q : ℝ) - 1) < (q : ℝ) ^ 3 + 1 ∧
    lovaszTheta G = (q : ℝ) ^ 3 + 1 := by
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℕ) ≤ q := by omega
  have hq2 : (2 : ℕ) ≤ q := hq
  -- Lovász theta of `G` via `lovaszTheta_srg` with `r = q - 1`, `s = -(q^2 + 1)`
  have htheta_G : lovaszTheta G = (q : ℝ) ^ 3 + 1 := by
    have h := lovaszTheta_srg G hsrg (by positivity) (by positivity)
      (r := (q : ℝ) - 1) (s := -((q : ℝ) ^ 2 + 1))
      (by linarith) (by nlinarith)
      (by rw [Nat.cast_sub hq1]; push_cast; ring)
      (by push_cast; ring)
    rw [h]
    push_cast
    have hden : (q : ℝ) * ((q : ℝ) ^ 2 + 1) - -((q : ℝ) ^ 2 + 1) ≠ 0 := by nlinarith
    field_simp [hden]
    ring
  -- Lovász theta of `G[N^c(x)]` via `lovaszTheta_srg` with `r2 = q - 1`, `s2 = -(q^2 - q + 1)`
  have htheta_sub : ∀ x : V,
      lovaszTheta (nonNeighborSubgraph G x) ≤ (q : ℝ) ^ 3 - (q : ℝ) ^ 2 + (q : ℝ) := by
    intro x
    haveI : Nonempty { u : V // u ≠ x ∧ ¬ G.Adj u x } :=
      Fintype.card_pos_iff.mp (by rw [(hsub x).card_eq]; positivity)
    have h := lovaszTheta_srg (nonNeighborSubgraph G x) (hsub x)
      (by exact Nat.mul_pos (by omega) (by positivity))
      (by exact Nat.mul_pos (by omega) (by omega))
      (r := (q : ℝ) - 1) (s := -((q : ℝ) ^ 2 - (q : ℝ) + 1))
      (by linarith) (by nlinarith)
      (by rw [Nat.cast_sub hq2, Nat.cast_mul, Nat.cast_sub hq1]; push_cast; ring)
      (by rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq1]; push_cast; ring)
    rw [h]
    apply le_of_eq
    rw [Nat.cast_mul, Nat.cast_sub hq1]; push_cast
    have hden : ((q : ℝ) - 1) * ((q : ℝ) ^ 2 + 1) - -((q : ℝ) ^ 2 - (q : ℝ) + 1) ≠ 0 := by nlinarith
    rw [div_eq_iff hden]
    ring
  have hq2_r : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hq3_r : (8 : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith
  have hdenom_eq : ((q + 1 : ℕ) : ℝ) + 1 -
      (((q + 1 : ℕ) : ℝ) / ((Fintype.card V : ℝ) - ((q + 1 : ℕ) : ℝ))) *
        ((q : ℝ) ^ 3 - (q : ℝ) ^ 2 + (q : ℝ)) =
      ((q : ℝ) ^ 3 + (q : ℝ) ^ 2 + (q : ℝ) - 1) / (q : ℝ) ^ 2 := by
    rw [hsrg.card_eq]
    push_cast
    have hden1 : ((q : ℝ) + 1) * ((q : ℝ) ^ 3 + 1) - ((q : ℝ) + 1) ≠ 0 := by nlinarith
    have hden2 : (q : ℝ) ^ 2 ≠ 0 := by nlinarith
    field_simp [hden1, hden2]
    ring
  have hdenom_pos : 0 < ((q + 1 : ℕ) : ℝ) + 1 -
      (((q + 1 : ℕ) : ℝ) / ((Fintype.card V : ℝ) - ((q + 1 : ℕ) : ℝ))) *
        ((q : ℝ) ^ 3 - (q : ℝ) ^ 2 + (q : ℝ)) := by
    rw [hdenom_eq]
    exact div_pos (by nlinarith) (by nlinarith)
  have hω_lt : q + 1 < Fintype.card V := by
    rw [hsrg.card_eq]
    have h1 : 1 < q ^ 3 + 1 := by
      have : 0 < q ^ 3 := Nat.pow_pos (by omega)
      omega
    nlinarith
  have hlin := theorem_linear_povm G K (ω := q + 1) (r := q ^ 2 + 1)
    (by omega) hω_lt (by positivity) hK_clique hK_card hK_cover
    ((q : ℝ) ^ 3 - (q : ℝ) ^ 2 + (q : ℝ)) htheta_sub hdenom_pos
  rw [hdenom_eq, hsrg.card_eq] at hlin
  have hsimp : (((q + 1) * (q ^ 3 + 1) : ℕ) : ℝ) /
      (((q : ℝ) ^ 3 + (q : ℝ) ^ 2 + (q : ℝ) - 1) / (q : ℝ) ^ 2) =
      ((q : ℝ) ^ 2 * ((q : ℝ) + 1) * ((q : ℝ) ^ 3 + 1)) /
        ((q : ℝ) ^ 3 + (q : ℝ) ^ 2 + (q : ℝ) - 1) := by
    push_cast
    have h1 : (q : ℝ) ^ 3 + (q : ℝ) ^ 2 + (q : ℝ) - 1 ≠ 0 := by nlinarith
    have h2 : (q : ℝ) ^ 2 ≠ 0 := by nlinarith
    field_simp [h1, h2]
  rw [hsimp] at hlin
  refine ⟨hlin, ?_, htheta_G⟩
  rw [div_lt_iff₀ (by nlinarith : 0 < (q : ℝ) ^ 3 + (q : ℝ) ^ 2 + (q : ℝ) - 1)]
  have hdiff : ((q : ℝ) ^ 3 + 1) * ((q : ℝ) ^ 3 + (q : ℝ) ^ 2 + (q : ℝ) - 1) -
      (q : ℝ) ^ 2 * ((q : ℝ) + 1) * ((q : ℝ) ^ 3 + 1) =
      ((q : ℝ) ^ 3 + 1) * ((q : ℝ) - 1) := by ring
  nlinarith

/-- Corollary 1(d): For the 275-vertex McLaughlin graph `McL = srg(275, 112, 30, 56)`
    whose 5-cliques cover each vertex `r = 280` times and whose second subconstituents are
    `srg(162, 56, 10, 24)`, `\beta_*(McL) ≤ 825/16 < 55 = \vartheta(McL)`. -/
theorem corollary_beta_families_d {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsrg : IsSRG G 275 112 30 56)
    {m : ℕ} (K : Fin m → Finset V)
    (hK_clique : ∀ j, G.IsClique (K j : Set V))
    (hK_card : ∀ j, (K j).card = 5)
    (hK_cover : ∀ x : V, (Finset.univ.filter (fun j : Fin m => x ∈ K j)).card = 280)
    (hsub : ∀ x : V, IsSRG (nonNeighborSubgraph G x) 162 56 10 24) :
    betaStar G ≤ 825 / 16 ∧ (825 / 16 : ℝ) < 55 ∧ lovaszTheta G = 55 := by
  have htheta_G : lovaszTheta G = 55 := by
    have h := lovaszTheta_srg G hsrg (by norm_num) (by norm_num)
      (r := 2) (s := -28) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have htheta_sub : ∀ x : V, lovaszTheta (nonNeighborSubgraph G x) ≤ 36 := by
    intro x
    haveI : Nonempty { u : V // u ≠ x ∧ ¬ G.Adj u x } :=
      Fintype.card_pos_iff.mp (by rw [(hsub x).card_eq]; norm_num)
    have h := lovaszTheta_srg (nonNeighborSubgraph G x) (hsub x) (by norm_num) (by norm_num)
      (r := 2) (s := -16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h
    exact le_of_eq h
  have hlin := theorem_linear_povm G K (ω := 5) (r := 280)
    (by norm_num) (by rw [hsrg.card_eq]; norm_num) (by norm_num)
    hK_clique hK_card hK_cover 36 htheta_sub (by rw [hsrg.card_eq]; norm_num)
  rw [hsrg.card_eq] at hlin
  norm_num at hlin
  exact ⟨hlin, by norm_num, htheta_G⟩

end InfoTheory.PaperProofs.EntanglementAssistedZeroErrorOddCycles
