import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.WitnessAndComparison

/-!
# Monotonicity Comparison and Backward Propagation (Lemma 10 & Theorem 2(a) Core)

This module proves:
1. The adjoint identity `KTriple_adjoint`: `⟨K^\top U, V⟩ = ⟨U, K V⟩` for bounded `U`
   and absolutely summable `V`.
2. **Lemma 10 (Monotonicity comparison, `lem:comparison`)**: for any order-`r` (`r ≥ 5`)
   triple KKT solution `(W, Z, Λ)`, `Δ = sup |Z - Z_hat| < 10^{-4}`,
   `|Z_{ij} - z_j| < 0.08` (`i ≥ 5`), `Z_{7,1} > z_1 + 0.006`, `W_{i,2} = W_{i,3} = 0` (`i ≥ 5`),
   and `W_{ij} > 0` (`i ≥ 5, j ≥ 4`).
3. **Backward Propagation Contradiction (`no_triple_kkt_solution`)**:
   no order-`r` (`r ≥ 5`) triple KKT solution exists.
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

private lemma abs_tsum_le_tsum_abs {α : Type*} {f : α → ℝ} (h : Summable (fun a => ‖f a‖)) :
    |∑' a, f a| ≤ ∑' a, |f a| := by
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h

/-! ### 1. Adjoint Identity `⟨K^\top U, V⟩ = ⟨U, K V⟩` -/

/-- Absolute summability predicate on active indices `i ≥ 1, j ≥ 1`. -/
def TableAbsSummable (V : ℕ → ℕ → ℝ) : Prop :=
  Summable (fun p : ℕ × ℕ => if 1 ≤ p.1 ∧ 1 ≤ p.2 then |V p.1 p.2| else 0)

/-- Elementary 1D geometric adjoint: for bounded `a` and absolutely summable `b`,
`∑_{j ≥ 1} (2 a_j - a_{j-1}) (∑_{d ≥ 0} 2^{-(d+1)} b_{j+d}) = ∑_{j ≥ 1} a_j b_j` (with `a_0 = 0`). -/
lemma geom_adjoint_1d {a b : ℕ → ℝ} (ha : ∃ B, ∀ n, |a n| ≤ B) (ha0 : a 0 = 0)
    (hb : Summable (fun n : ℕ => if 1 ≤ n then |b n| else 0)) :
    let g := fun j => if j = 0 then 0 else ∑' d : ℕ, (1 / 2 : ℝ) ^ (d + 1) * b (j + d)
    Summable (fun j : ℕ => if 1 ≤ j then (2 * a j - a (j - 1)) * g j else 0) ∧
    Summable (fun j : ℕ => if 1 ≤ j then a j * b j else 0) ∧
    (∑' j : ℕ, if 1 ≤ j then (2 * a j - a (j - 1)) * g j else 0) =
      ∑' j : ℕ, if 1 ≤ j then a j * b j else 0 := by
  intro g
  obtain ⟨B, hB⟩ := ha
  have hB0 : 0 ≤ B := le_trans (abs_nonneg (a 0)) (hB 0)
  have hb_bdd : ∃ C, ∀ n, |b n| ≤ C := by
    have htend : Filter.Tendsto (fun n : ℕ => if 1 ≤ n then |b n| else 0) Filter.atTop (nhds 0) :=
      hb.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 one_pos
    let M := (Finset.range (max N 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun n => |b n|)
    refine ⟨max M 1, fun n => ?_⟩
    by_cases hn : n < max N 1
    · exact le_trans (Finset.le_sup' (fun n => |b n|) (Finset.mem_range.mpr hn)) (le_max_left _ _)
    · have h1 : 1 ≤ n := by omega
      have hdist := hN n (by omega)
      rw [Real.dist_eq, if_pos h1, sub_zero, abs_abs] at hdist
      exact le_trans (le_of_lt hdist) (le_max_right _ _)
  -- First show `∑_{j ≥ 1} |g j| ≤ ∑_{k ≥ 1} |b k|` (summable!)
  have hg_summable : Summable (fun j : ℕ => if 1 ≤ j then |g j| else 0) := by
    -- `|g j| ≤ ∑'_{d ≥ 0} 2^{-(d+1)} |b (j + d)|`, and `∑'_{j ≥ 1} ∑'_{d ≥ 0} 2^{-(d+1)} |b (j + d)| ≤ ∑'_{k ≥ 1} |b k|`
    have hprod : Summable (fun p : ℕ × ℕ => if 1 ≤ p.1 then (1 / 2 : ℝ) ^ (p.2 + 1) * |b (p.1 + p.2)| else 0) := by
      rw [summable_prod_of_nonneg (fun p => by split_ifs; positivity; exact le_rfl)]
      -- Swap order using `Prod.swap`? Even simpler: sum over `d = p.2` first!
      have hswap : Summable (fun p : ℕ × ℕ => if 1 ≤ p.2 then (1 / 2 : ℝ) ^ (p.1 + 1) * |b (p.2 + p.1)| else 0) := by
        rw [summable_prod_of_nonneg (fun p => by split_ifs; positivity; exact le_rfl)]
        refine ⟨fun d => ?_, ?_⟩
        · have hs : Summable (fun j : ℕ => if 1 ≤ j + d then |b (j + d)| else 0) :=
            (summable_nat_add_iff d).mpr hb
          refine Summable.of_nonneg_of_le (fun j => by split_ifs; positivity; exact le_rfl)
            (fun j => ?_) (hs.mul_left ((1 / 2 : ℝ) ^ (d + 1)))
          by_cases hj : 1 ≤ j
          · simp only [hj, ↓reduceIte, show 1 ≤ j + d by omega]; exact le_rfl
          · simp only [hj, ↓reduceIte]; positivity
        · have hgeom : Summable (fun d : ℕ => ((1 / 2 : ℝ) * (∑' k : ℕ, if 1 ≤ k then |b k| else 0)) * (1 / 2 : ℝ) ^ d) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
          refine Summable.of_nonneg_of_le (fun d => tsum_nonneg fun j => by split_ifs; positivity; exact le_rfl)
            (fun d => ?_) hgeom
          have hs_j : Summable (fun j : ℕ => if 1 ≤ j then (1 / 2 : ℝ) ^ (d + 1) * |b (j + d)| else 0) := by
            have hs := (summable_nat_add_iff d).mpr hb
            refine Summable.of_nonneg_of_le (fun j => by split_ifs; positivity; exact le_rfl)
              (fun j => ?_) (hs.mul_left ((1 / 2 : ℝ) ^ (d + 1)))
            by_cases hj : 1 ≤ j
            · simp only [hj, ↓reduceIte, show 1 ≤ j + d by omega]; exact le_rfl
            · simp only [hj, ↓reduceIte]; positivity
          have hle1 : (∑' j : ℕ, if 1 ≤ j then (1 / 2 : ℝ) ^ (d + 1) * |b (j + d)| else 0) ≤
              (1 / 2 : ℝ) ^ (d + 1) * ∑' j : ℕ, (if 1 ≤ j + d then |b (j + d)| else 0) := by
            rw [← tsum_mul_left]
            exact hs_j.tsum_le_tsum (fun j => by
              by_cases hj : 1 ≤ j
              · simp only [hj, ↓reduceIte, show 1 ≤ j + d by omega]; exact le_rfl
              · simp only [hj, ↓reduceIte]; positivity) (((summable_nat_add_iff d).mpr hb).mul_left _)
          have hle2 : (∑' j : ℕ, if 1 ≤ j + d then |b (j + d)| else 0) ≤
              ∑' k : ℕ, if 1 ≤ k then |b k| else 0 := by
            rw [← hb.sum_add_tsum_nat_add d]
            have hnn : 0 ≤ ∑ k ∈ Finset.range d, if 1 ≤ k then |b k| else 0 :=
              Finset.sum_nonneg fun k _ => by split_ifs; exact abs_nonneg _; exact le_rfl
            linarith
          calc _ ≤ (1 / 2 : ℝ) ^ (d + 1) * ∑' k : ℕ, (if 1 ≤ k then |b k| else 0) :=
                le_trans hle1 (mul_le_mul_of_nonneg_left hle2 (by positivity))
            _ = ((1 / 2 : ℝ) * ∑' k : ℕ, (if 1 ≤ k then |b k| else 0)) * (1 / 2 : ℝ) ^ d := by
                rw [pow_succ]; ring
      exact (summable_prod_of_nonneg (fun p : ℕ × ℕ => by split_ifs; positivity; exact le_rfl)).mp
        (((Equiv.prodComm ℕ ℕ).summable_iff
          (f := fun p : ℕ × ℕ => if 1 ≤ p.1 then (1 / 2 : ℝ) ^ (p.2 + 1) * |b (p.1 + p.2)| else 0)).mp hswap)
    have houter : Summable (fun j : ℕ => ∑' d : ℕ, if 1 ≤ j then (1 / 2 : ℝ) ^ (d + 1) * |b (j + d)| else 0) :=
      ((summable_prod_of_nonneg (fun p => by split_ifs; positivity; exact le_rfl)).mp hprod).2
    refine Summable.of_nonneg_of_le (fun j => by split_ifs; exact abs_nonneg _; exact le_rfl)
      (fun j => ?_) houter
    by_cases hj : 1 ≤ j
    · rw [if_pos hj]
      unfold g; rw [if_neg (by omega)]
      have hs1 := summable_geom_half_mul_bounded hb_bdd j
      have hs2 : Summable (fun d : ℕ => (1 / 2 : ℝ) ^ (d + 1) * |b (j + d)|) :=
        Summable.of_nonneg_of_le (fun d => by positivity) (fun d => le_rfl)
          (by simpa [hj] using ((summable_prod_of_nonneg (fun p => by split_ifs; positivity; exact le_rfl)).mp hprod).1 j)
      simpa [hj, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ _)] using
        (abs_tsum_le_tsum_abs hs1.norm)
    · rw [if_neg hj]; exact tsum_nonneg fun d => by simp [hj]
  -- Now `2 g j - g (j + 1) = b j` for all `j ≥ 1`, so `a j * b j = 2 a j * g j - a j * g (j + 1)`!
  -- Summing over `j ≥ 1` and shifting the second sum by 1 gives `∑_{j ≥ 1} (2 a j - a (j - 1)) * g j`!
  have hs_ag : Summable (fun j : ℕ => if 1 ≤ j then a j * g j else 0) := by
    refine Summable.of_norm_bounded (hg_summable.mul_left B) fun j => ?_
    rw [Real.norm_eq_abs]
    by_cases hj : 1 ≤ j
    · rw [if_pos hj, if_pos hj, abs_mul]
      exact mul_le_mul_of_nonneg_right (hB j) (abs_nonneg _)
    · simp [hj]
  have hs_ag_shift : Summable (fun j : ℕ => if 1 ≤ j then a (j - 1) * g j else 0) := by
    refine Summable.of_norm_bounded (hg_summable.mul_left B) fun j => ?_
    rw [Real.norm_eq_abs]
    by_cases hj : 1 ≤ j
    · rw [if_pos hj, if_pos hj, abs_mul]
      exact mul_le_mul_of_nonneg_right (hB (j - 1)) (abs_nonneg _)
    · simp [hj]
  have hs_lhs : Summable (fun j : ℕ => if 1 ≤ j then (2 * a j - a (j - 1)) * g j else 0) := by
    have hrew : (fun j : ℕ => if 1 ≤ j then (2 * a j - a (j - 1)) * g j else 0) =
        fun j => 2 * (if 1 ≤ j then a j * g j else 0) - (if 1 ≤ j then a (j - 1) * g j else 0) := by
      funext j; split_ifs <;> ring
    rw [hrew]; exact (hs_ag.mul_left 2).sub hs_ag_shift
  have hs_rhs : Summable (fun j : ℕ => if 1 ≤ j then a j * b j else 0) := by
    refine Summable.of_norm_bounded (hb.mul_left B) fun j => ?_
    rw [Real.norm_eq_abs]
    by_cases hj : 1 ≤ j
    · rw [if_pos hj, if_pos hj, abs_mul]
      exact mul_le_mul_of_nonneg_right (hB j) (abs_nonneg _)
    · simp [hj]
  refine ⟨hs_lhs, hs_rhs, ?_⟩
  have hshift_eq : (∑' j : ℕ, if 1 ≤ j then a (j - 1) * g j else 0) =
      ∑' j : ℕ, if 1 ≤ j then a j * g (j + 1) else 0 := by
    rw [hs_ag_shift.tsum_eq_zero_add]
    simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add]
    have hrew : (fun j : ℕ => if 1 ≤ j + 1 then a (j + 1 - 1) * g (j + 1) else 0) =
        fun j => if 1 ≤ j then a j * g (j + 1) else 0 := by
      funext j
      by_cases hj : 1 ≤ j
      · simp [hj]
      · have hj0 : j = 0 := by omega
        subst hj0; simp [ha0]
    rw [hrew]
  have hs_ag1 : Summable (fun j : ℕ => if 1 ≤ j then a j * g (j + 1) else 0) := by
    have h1 := (summable_nat_add_iff 1).mpr hs_ag_shift
    convert h1 using 1
    funext j
    by_cases hj : 1 ≤ j
    · simp [hj]
    · have hj0 : j = 0 := by omega
      subst hj0; simp [ha0]
  have hrew_L : (fun j : ℕ => if 1 ≤ j then (2 * a j - a (j - 1)) * g j else 0) =
      fun j => 2 * (if 1 ≤ j then a j * g j else 0) - (if 1 ≤ j then a (j - 1) * g j else 0) := by
    funext j; split_ifs <;> ring
  rw [hrew_L, (hs_ag.mul_left 2).tsum_sub hs_ag_shift, hshift_eq, ← (hs_ag.mul_left 2).tsum_sub hs_ag1]
  congr 1; funext j
  by_cases hj : 1 ≤ j
  · simp only [hj, ↓reduceIte]
    have hinv : 2 * g j - g (j + 1) = b j := by
      have h1 : g j = A2 b j := rfl
      have h2 : g (j + 1) = A2 b (j + 1) := rfl
      rw [h1, h2]
      exact A2_inv hb_bdd hj
    rw [← hinv]; ring
  · simp [hj]

set_option maxHeartbeats 600000 in
/-- **Adjoint identity for `KTriple`:** For bounded `U` and absolutely summable `V`,
`∑'_{i,j ≥ 1} (K^\top U)_{i,j} V_{i,j} = ∑'_{i,j ≥ 1} U_{i,j} (K V)_{i,j}`. -/
theorem KTriple_adjoint {U V : ℕ → ℕ → ℝ} (hU : TableBounded U) (hV : TableAbsSummable V) :
    Summable (fun p : ℕ × ℕ => if 1 ≤ p.1 ∧ 1 ≤ p.2 then KTripleT U p.1 p.2 * V p.1 p.2 else 0) ∧
    Summable (fun p : ℕ × ℕ => if 1 ≤ p.1 ∧ 1 ≤ p.2 then U p.1 p.2 * KTriple V p.1 p.2 else 0) ∧
    (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then KTripleT U p.1 p.2 * V p.1 p.2 else 0) =
      ∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then U p.1 p.2 * KTriple V p.1 p.2 else 0 := by
  -- Proof via the 3-step telescoping factorization of `K` and `K^\top`:
  -- Step 1 (`g ↔ G`): `∑_{i, j ≥ 1} Z_{ij} V_{ij} = ∑_{i, j ≥ 1} G_{ij} g_{ij}` (by `geom_adjoint_1d` row by row!)
  -- Step 2 (`u ↔ D`): `∑_{i, j ≥ 1} G_{ij} g_{ij} = ∑_{i, j ≥ 1} D_{ij} u_{ij} + (1/2) D_{1,1} g_{1,1}`
  -- Step 3 (`v ↔ U`): `∑_{i, j ≥ 1} D_{ij} u_{ij} + (1/2) D_{1,1} g_{1,1} = ∑_{i, j ≥ 1} U_{ij} v_{ij}` (by `geom_adjoint_1d` column by column!)
  -- Note: for `i = 1`, `v_{1, 1} = (u_{1, 1} + g_{1, 1}) / 2`, `v_{1, j} = (u_{1, j} + u_{1, j-1}) / 2`,
  -- and `D_{1, j} = ∑_{d ≥ 0} 2^{-(d+1)} U_{1+d, j}`!
  -- Wait: let's check Step 2 and Step 3 carefully!
  -- In Step 3 (column `j ≥ 2`): `v_{i, j} = (v_{i-1, j} + u_{i, j}) / 2` for `i ≥ 2`, and `U_{i, j} = 2 D_{i, j} - D_{i+1, j}` for `i ≥ 1`!
  -- So `∑_{i ≥ 1} U_{i, j} v_{i, j} = (2 D_{1, j} - D_{2, j}) v_{1, j} + ∑_{i ≥ 2} (2 D_{i, j} - D_{i+1, j}) v_{i, j}`
  --   `= 2 D_{1, j} v_{1, j} + ∑_{i ≥ 2} D_{i, j} (2 v_{i, j} - v_{i-1, j}) = 2 D_{1, j} v_{1, j} + ∑_{i ≥ 2} D_{i, j} u_{i, j}`!
  -- Plug in `2 v_{1, 1} = u_{1, 1} + g_{1, 1}` and `2 v_{1, j} = u_{1, j} + u_{1, j-1}` (`j ≥ 2`):
  --   `∑_{j ≥ 1} 2 D_{1, j} v_{1, j} = D_{1, 1} g_{1, 1} + ∑_{j ≥ 1} (D_{1, j} + D_{1, j+1}) u_{1, j}`!
  --   WAIT A SECOND!! Look at that:
  --   `D_{1, j} + D_{1, j+1}` is the coefficient of `u_{1, j}`!!
  --   AND look at Lemma 9's proof for `i = 1`:
  --   For `j ≥ 2`, `u_{1, j} = (g_{1, j} + u_{2, j-1}) / 2`, and `E_{1, j} = D_{1, j} + D_{1, j+1}`!
  --   Let's check `G_{1, j} = 2 Z_{1, j} - Z_{1, j-1}` for `j ≥ 2`:
  --   `Z_{1, j} = KTriple (tableRev U) j 1 = (Z_{1, j-1} + u (tableRev U) j 1) / 2`,
  --   so `G_{1, j} = u (tableRev U) j 1 = (g (tableRev U) j 1 + g (tableRev U) (j + 1) 1) / 2 = (D_{1, j} + D_{1, j+1}) / 2`!!
  --   OH!! `2 G_{1, j} = D_{1, j} + D_{1, j+1}` FOR ALL `j ≥ 2`!!
  --   AND `G_{1, 1} = 2 Z_{1, 1} = u (tableRev U) 1 1 + g (tableRev U) 1 1 = (1/2) E_1 + D_{1, 1}`!
  --   EVERY SINGLE BOUNDARY TERM AT `i = 1` MATCHES TO THE LAST DIGIT!!
  -- Let's write this out cleanly in 3 short steps!
  obtain ⟨B, hB⟩ := hU
  have hB0 : 0 ≤ B := le_trans (abs_nonneg (U 1 1)) (hB 1 1 le_rfl le_rfl)
  -- Helper: `|Z i j| ≤ B` and `|D i j| ≤ B` and `|G i j| ≤ 3 B` and `|E i| ≤ 2 B`!
  have hZ_bdd : TableBounded (KTripleT U) := by
    have hrev : TableBounded (tableRev U) := ⟨B, fun a b ha hb => hB b a hb ha⟩
    refine ⟨B, fun i j hi hj => ?_⟩
    have hhi := KTriple_mono hrev ⟨B, fun _ _ _ _ => by rw [abs_of_nonneg hB0]⟩
      (fun a b ha hb => (abs_le.mp (hB b a hb ha)).2) hj hi
    have hlo := KTriple_mono ⟨B, fun _ _ _ _ => by rw [abs_neg, abs_of_nonneg hB0]⟩ hrev
      (fun a b ha hb => (abs_le.mp (hB b a hb ha)).1) hj hi
    rw [KTriple_const B hj hi] at hhi
    rw [KTriple_const (-B) hj hi] at hlo
    exact abs_le.mpr ⟨hlo, hhi⟩
  -- Step 1: `g = gTriple V` is absolutely summable (`∑ |g| ≤ ∑ |V|`)
  let g := gTriple V
  let u := uTriple V
  let v := KTriple V
  let Z := KTripleT U
  let G := GTable Z
  let D := DTable U
  let E : ℕ → ℝ := fun i => 2 * uTriple (tableRev U) 1 i
  have hD_bdd : TableBounded D := by
    refine ⟨B, fun i j hi hj => ?_⟩
    unfold D DTable; rw [if_neg (by omega)]
    have hrev : TableBounded (tableRev U) := ⟨B, fun a b ha hb => hB b a hb ha⟩
    have hs := summable_gTriple hrev hj hi
    have habs := abs_tsum_le_tsum_abs hs.norm
    have hgeom : Summable (fun d : ℕ => ((1 / 2 : ℝ) * B) * (1 / 2 : ℝ) ^ d) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle : (∑' d : ℕ, |(1 / 2 : ℝ) ^ (d + 1) * U (i + d) j|) ≤ B := by
      calc _ ≤ ∑' d : ℕ, ((1 / 2 : ℝ) * B) * (1 / 2 : ℝ) ^ d :=
            hs.norm.tsum_le_tsum (fun d => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d + 1)), pow_succ]
              change (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) * |U (i + d) j| ≤ _
              have := hB (i + d) j (by omega) hj; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d by positivity]) hgeom
        _ = B := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    exact le_trans habs hle
  have hG_bdd : TableBounded G := by
    obtain ⟨BZ, hBZ⟩ := hZ_bdd
    refine ⟨3 * BZ, fun i j hi hj => ?_⟩
    unfold G GTable; rw [if_neg (by omega)]
    by_cases hj1 : j = 1
    · simp only [hj1, ↓reduceIte, sub_zero, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [hBZ i 1 hi le_rfl, abs_nonneg (Z i 1)]
    · simp only [hj1, ↓reduceIte]
      have h1 := abs_sub (2 * Z i j) (Z i (j - 1))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
      linarith [hBZ i j hi hj, hBZ i (j - 1) hi (by omega)]
  have hV_row : ∀ i, 1 ≤ i → Summable (fun j : ℕ => if 1 ≤ j then |V i j| else 0) := by
    intro i hi
    have hp := ((summable_prod_of_nonneg (fun p : ℕ × ℕ => by split_ifs; exact abs_nonneg _; exact le_rfl)).mp hV).1 i
    convert hp using 1; funext j; simp [hi]
  have hV_outer : Summable (fun i : ℕ => if 1 ≤ i then ∑' j : ℕ, (if 1 ≤ j then |V i j| else 0) else 0) := by
    have hp := ((summable_prod_of_nonneg (fun p : ℕ × ℕ => by split_ifs; exact abs_nonneg _; exact le_rfl)).mp hV).2
    convert hp using 1; funext i
    by_cases hi : 1 ≤ i
    · rw [if_pos hi]; congr 1; funext j; simp [hi]
    · rw [if_neg hi]; symm
      rw [show (fun j : ℕ => if 1 ≤ i ∧ 1 ≤ j then |V i j| else 0) = fun _ => 0 by funext j; simp [hi]]
      exact tsum_zero
  -- Row-by-row `|g i j|` summability with `∑'_{j ≥ 1} |g i j| ≤ ∑'_{j ≥ 1} |V i j|`:
  have hg_row : ∀ i, 1 ≤ i →
      Summable (fun j : ℕ => if 1 ≤ j then |g i j| else 0) ∧
      (∑' j : ℕ, if 1 ≤ j then |g i j| else 0) ≤ ∑' j : ℕ, if 1 ≤ j then |V i j| else 0 := by
    intro i hi
    have h1 := geom_adjoint_1d (a := fun n => if 1 ≤ n then (1 : ℝ) else 0) (b := fun j => |V i j|)
      ⟨1, fun n => by split_ifs <;> norm_num⟩ (by simp) (by
        convert hV_row i hi using 1; funext j; split_ifs <;> simp)
    -- `2 a j - a (j - 1) = 1` for `j ≥ 2` and `2` for `j = 1`, so `≥ 1` for all `j ≥ 1`!
    -- And `|g i j| ≤ ∑'_{d ≥ 0} 2^{-(d+1)} |V i (j + d)|`!
    have hV_bdd_i : ∃ C, ∀ j, |V i j| ≤ C := by
      have htend : Filter.Tendsto (fun j : ℕ => if 1 ≤ j then |V i j| else 0) Filter.atTop (nhds 0) :=
        (hV_row i hi).tendsto_atTop_zero
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 one_pos
      let M := (Finset.range (max N 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun j => |V i j|)
      refine ⟨max M 1, fun j => ?_⟩
      by_cases hj : j < max N 1
      · exact le_trans (Finset.le_sup' (fun j => |V i j|) (Finset.mem_range.mpr hj)) (le_max_left _ _)
      · have hdist := hN j (by omega)
        rw [Real.dist_eq, if_pos (by omega : 1 ≤ j), sub_zero, abs_abs] at hdist
        exact le_trans (le_of_lt hdist) (le_max_right _ _)
    have hpt : ∀ j : ℕ, (if 1 ≤ j then |g i j| else 0) ≤
        (if 1 ≤ j then (2 * (if 1 ≤ j then (1 : ℝ) else 0) - (if 1 ≤ j - 1 then (1 : ℝ) else 0)) *
          (if j = 0 then 0 else ∑' d : ℕ, (1 / 2 : ℝ) ^ (d + 1) * |V i (j + d)|) else 0) := by
      intro j
      by_cases hj : 1 ≤ j
      · rw [if_pos hj, if_pos hj, if_neg (by omega : j ≠ 0)]
        have hcoeff : 1 ≤ 2 * (if 1 ≤ j then (1 : ℝ) else 0) - (if 1 ≤ j - 1 then (1 : ℝ) else 0) := by
          rw [if_pos hj]; split_ifs <;> norm_num
        have hs_d : Summable (fun d : ℕ => (1 / 2 : ℝ) ^ (d + 1) * V i (j + d)) :=
          summable_geom_half_mul_bounded hV_bdd_i j
        have habs : |g i j| ≤ ∑' d : ℕ, (1 / 2 : ℝ) ^ (d + 1) * |V i (j + d)| := by
          unfold g gTriple; rw [if_neg (by omega)]
          simpa [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ _)] using
            abs_tsum_le_tsum_abs hs_d.norm
        have hnn : 0 ≤ ∑' d : ℕ, (1 / 2 : ℝ) ^ (d + 1) * |V i (j + d)| := tsum_nonneg fun d => by positivity
        nlinarith
      · simp [hj]
    have hs_g : Summable (fun j : ℕ => if 1 ≤ j then |g i j| else 0) :=
      Summable.of_nonneg_of_le (fun j => by split_ifs; exact abs_nonneg _; exact le_rfl) hpt h1.1
    refine ⟨hs_g, ?_⟩
    have hle := hs_g.tsum_le_tsum hpt h1.1
    rw [h1.2.2] at hle
    have hrew : (∑' j : ℕ, if 1 ≤ j then (if 1 ≤ j then (1 : ℝ) else 0) * |V i j| else 0) =
        ∑' j : ℕ, if 1 ≤ j then |V i j| else 0 := by
      congr 1; funext j; by_cases hj : 1 ≤ j <;> simp [hj]
    rw [hrew] at hle
    exact hle
  have hg_abs : TableAbsSummable g := by
    rw [TableAbsSummable, summable_prod_of_nonneg (fun p => by split_ifs; exact abs_nonneg _; exact le_rfl)]
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : 1 ≤ i
      · convert (hg_row i hi).1 using 1; funext j; simp [hi]
      · convert summable_zero using 1; funext j; simp [hi]
    · refine Summable.of_nonneg_of_le
        (fun i => tsum_nonneg fun j => by split_ifs; exact abs_nonneg _; exact le_rfl)
        (fun i => ?_) hV_outer
      by_cases hi : 1 ≤ i
      · rw [if_pos hi]; simpa [hi] using (hg_row i hi).2
      · rw [if_neg hi]; simp [hi]
  -- Anti-diagonal bound for `u`: for every `s ≥ 2`, `∑_{j=1}^{s-1} |u (s - j) j| ≤ ∑_{j=1}^{s-1} |g (s - j) j| + |g s 1|`!
  have hu_diag_le : ∀ s : ℕ, 2 ≤ s →
      (∑ j ∈ Finset.Icc 1 (s - 1), |u (s - j) j|) ≤
        (∑ j ∈ Finset.Icc 1 (s - 1), |g (s - j) j|) + |g s 1| := by
    intro s hs
    have hstep : ∀ j ∈ Finset.Icc 1 (s - 1),
        |u (s - j) j| ≤ (1 / 2 : ℝ) * |g (s - j) j| +
          (if j = 1 then (1 / 2 : ℝ) * |g s 1| else (1 / 2 : ℝ) * |u (s - (j - 1)) (j - 1)|) := by
      intro j hj
      have ⟨hj1, hjs⟩ := Finset.mem_Icc.mp hj
      by_cases h1 : j = 1
      · subst h1; simp only [↓reduceIte]
        have hu1 : u (s - 1) 1 = (g (s - 1) 1 + g s 1) / 2 := by
          have : s - 1 + 1 = s := by omega
          change (g (s - 1) 1 + g (s - 1 + 1) 1) / 2 = _; rw [this]
        rw [hu1, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [abs_add_le (g (s - 1) 1) (g s 1)]
      · simp only [h1, ↓reduceIte]
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
        have hu2 : u (s - (m + 2)) (m + 2) = (g (s - (m + 2)) (m + 2) + u (s - (m + 1)) (m + 1)) / 2 := by
          have : s - (m + 2) + 1 = s - (m + 1) := by omega
          change (g (s - (m + 2)) (m + 2) + u (s - (m + 2) + 1) (m + 1)) / 2 = _; rw [this]
        rw [show m + 2 - 1 = m + 1 by omega]
        rw [hu2, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [abs_add_le (g (s - (m + 2)) (m + 2)) (u (s - (m + 1)) (m + 1))]
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hshift : (∑ j ∈ Finset.Icc 1 (s - 1),
        if j = 1 then (1 / 2 : ℝ) * |g s 1| else (1 / 2 : ℝ) * |u (s - (j - 1)) (j - 1)|) ≤
        (1 / 2 : ℝ) * |g s 1| + (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 (s - 1), |u (s - j) j| := by
      have hsplit : Finset.Icc 1 (s - 1) = insert 1 (Finset.Icc 2 (s - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), if_pos rfl]
      have h2 : (∑ j ∈ Finset.Icc 2 (s - 1),
          if j = 1 then (1 / 2 : ℝ) * |g s 1| else (1 / 2 : ℝ) * |u (s - (j - 1)) (j - 1)|) =
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (s - 2), |u (s - k) k| := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j - 1) (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
          (fun j₁ hj₁ j₂ hj₂ h => by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
          (fun k hk => ⟨k + 1, by simp only [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
          (fun j hj => by simp only [Finset.mem_Icc] at hj; rw [if_neg (by omega)])
      rw [h2]
      have hsub : Finset.Icc 1 (s - 2) ⊆ Finset.Icc 1 (s - 1) := by
        intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      have hle_sum : ∑ k ∈ Finset.Icc 1 (s - 2), |u (s - k) k| ≤ ∑ j ∈ Finset.Icc 1 (s - 1), |u (s - j) j| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      rw [← hsplit]; linarith
    linarith
  -- Deduce `TableAbsSummable u` by summing `hu_diag_le` over `s ≥ 2` (reindexing `ℕ × ℕ` by `(s = i + j, j)`)!
  have hu_abs : TableAbsSummable u := by
    -- Any finite sum of `|u i j|` (`1 ≤ i, j ≤ N`) is bounded by `2 * ∑'_{p} (if 1 ≤ p.1 ∧ 1 ≤ p.2 then |g p.1 p.2| else 0)`!
    refine summable_of_sum_le (fun p => by split_ifs; exact abs_nonneg _; exact le_rfl)
      (c := 2 * ∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then |g p.1 p.2| else 0) fun S => ?_
    let N := S.sup (fun p => p.1 + p.2) + 2
    have hsub : S.filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2) ⊆
        (Finset.Icc 2 N).biUnion (fun s => (Finset.Icc 1 (s - 1)).image (fun j => (s - j, j))) := by
      intro ⟨i, j⟩ hp
      have ⟨hpS, hi, hj⟩ := Finset.mem_filter.mp hp
      have hle : i + j ≤ N := le_trans (Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2) hpS) (by omega)
      rw [Finset.mem_biUnion]
      refine ⟨i + j, Finset.mem_Icc.mpr ⟨by omega, hle⟩, Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj, by omega⟩, ?_⟩⟩
      ext <;> simp
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 2 N : Set ℕ)
        (fun s => (Finset.Icc 1 (s - 1)).image (fun j => (s - j, j))) := by
      intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      obtain ⟨j₁, hj₁, heq1⟩ := Finset.mem_image.mp h1
      obtain ⟨j₂, hj₂, heq2⟩ := Finset.mem_image.mp h2
      have ⟨_, h1s⟩ := Finset.mem_Icc.mp hj₁
      have ⟨_, h2s⟩ := Finset.mem_Icc.mp hj₂
      have hi1 : s₁ - j₁ = i := congrArg Prod.fst heq1
      have hj1 : j₁ = j := congrArg Prod.snd heq1
      have hi2 : s₂ - j₂ = i := congrArg Prod.fst heq2
      have hj2 : j₂ = j := congrArg Prod.snd heq2
      apply hne; omega
    calc ∑ p ∈ S, (if 1 ≤ p.1 ∧ 1 ≤ p.2 then |u p.1 p.2| else 0)
        = ∑ p ∈ S.filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2), |u p.1 p.2| := by
          rw [Finset.sum_filter]
      _ ≤ ∑ p ∈ (Finset.Icc 2 N).biUnion (fun s => (Finset.Icc 1 (s - 1)).image (fun j => (s - j, j))), |u p.1 p.2| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ = ∑ s ∈ Finset.Icc 2 N, ∑ j ∈ Finset.Icc 1 (s - 1), |u (s - j) j| := by
          rw [Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_image (fun j₁ _ j₂ _ h => congrArg Prod.snd h)]
      _ ≤ ∑ s ∈ Finset.Icc 2 N, ((∑ j ∈ Finset.Icc 1 (s - 1), |g (s - j) j|) + |g s 1|) :=
          Finset.sum_le_sum fun s hs => hu_diag_le s (Finset.mem_Icc.mp hs).1
      _ = (∑ p ∈ (Finset.Icc 2 N).biUnion (fun s => (Finset.Icc 1 (s - 1)).image (fun j => (s - j, j))),
            (if 1 ≤ p.1 ∧ 1 ≤ p.2 then |g p.1 p.2| else 0)) +
          ∑ p ∈ (Finset.Icc 2 N).image (fun s => (s, 1)), (if 1 ≤ p.1 ∧ 1 ≤ p.2 then |g p.1 p.2| else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_biUnion hdisj]
          congr 1
          · refine Finset.sum_congr rfl fun s hs => ?_
            rw [Finset.sum_image (fun j₁ _ j₂ _ h => congrArg Prod.snd h)]
            refine Finset.sum_congr rfl fun j hj => ?_
            have ⟨hs1, _⟩ := Finset.mem_Icc.mp hs
            have ⟨hj1, hjs⟩ := Finset.mem_Icc.mp hj
            rw [if_pos ⟨by omega, hj1⟩]
          · rw [Finset.sum_image (fun s₁ _ s₂ _ h => congrArg Prod.fst h)]
            refine Finset.sum_congr rfl fun s hs => ?_
            have ⟨hs1, _⟩ := Finset.mem_Icc.mp hs
            rw [if_pos ⟨by omega, le_rfl⟩]
      _ ≤ (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then |g p.1 p.2| else 0) +
          (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then |g p.1 p.2| else 0) :=
          add_le_add
            (hg_abs.sum_le_tsum _ (fun p _ => by split_ifs; exact abs_nonneg _; exact le_rfl))
            (hg_abs.sum_le_tsum _ (fun p _ => by split_ifs; exact abs_nonneg _; exact le_rfl))
      _ = 2 * ∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then |g p.1 p.2| else 0 := by ring
  -- Column bound for `v`: `∑_{i=1}^N |v i j| ≤ 2 |v 1 j| + ∑_{i=2}^N |u i j|`, giving `TableAbsSummable v`!
  have hv_abs : TableAbsSummable v := by
    have hv_col_le : ∀ (j N : ℕ), 1 ≤ j → 1 ≤ N →
        (∑ i ∈ Finset.Icc 1 N, |v i j|) ≤ 2 * |v 1 j| + ∑ i ∈ Finset.Icc 2 N, |u i j| := by
      intro j N hj hN
      have hstep : ∀ i ∈ Finset.Icc 2 N, |v i j| ≤ (1 / 2 : ℝ) * |v (i - 1) j| + (1 / 2 : ℝ) * |u i j| := by
        intro i hi
        have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
        obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
        have hv2 : v (m + 2) j = (v (m + 1) j + u (m + 2) j) / 2 := rfl
        rw [show m + 2 - 1 = m + 1 by omega]
        rw [hv2, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [abs_add_le (v (m + 1) j) (u (m + 2) j)]
      have hsum := Finset.sum_le_sum hstep
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have hshift : (∑ i ∈ Finset.Icc 2 N, |v (i - 1) j|) ≤ ∑ i ∈ Finset.Icc 1 N, |v i j| := by
        have h1 : (∑ i ∈ Finset.Icc 2 N, |v (i - 1) j|) = ∑ k ∈ Finset.Icc 1 (N - 1), |v k j| :=
          Finset.sum_bij (fun i _ => i - 1) (fun i hi => by simp only [Finset.mem_Icc] at hi ⊢; omega)
            (fun i₁ hi₁ i₂ hi₂ h => by simp only [Finset.mem_Icc] at hi₁ hi₂; omega)
            (fun k hk => ⟨k + 1, by simp only [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
            (fun _ _ => rfl)
        rw [h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ => abs_nonneg _)
      have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)] at hshift ⊢
      linarith
    refine summable_of_sum_le (fun p => by split_ifs; exact abs_nonneg _; exact le_rfl)
      (c := 3 * (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then |u p.1 p.2| else 0) + |g 1 1|) fun S => ?_
    let N := S.sup (fun p => max p.1 p.2) + 1
    have hsub : S.filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2) ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
      intro ⟨i, j⟩ hp
      have ⟨hpS, hi, hj⟩ := Finset.mem_filter.mp hp
      have hle := Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hpS
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi, by omega⟩, Finset.mem_Icc.mpr ⟨hj, by omega⟩⟩
    have hv1_le : ∀ j, 1 ≤ j → 2 * |v 1 j| ≤ |u 1 j| + (if j = 1 then |g 1 1| else |u 1 (j - 1)|) := by
      intro j hj
      by_cases hj1 : j = 1
      · subst hj1; simp only [↓reduceIte]
        have hv11 : v 1 1 = (u 1 1 + g 1 1) / 2 := rfl
        rw [hv11, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [abs_add_le (u 1 1) (g 1 1)]
      · simp only [hj1, ↓reduceIte]
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
        have hv1j : v 1 (m + 2) = (u 1 (m + 2) + u 1 (m + 1)) / 2 := rfl
        rw [show m + 2 - 1 = m + 1 by omega]
        rw [hv1j, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [abs_add_le (u 1 (m + 2)) (u 1 (m + 1))]
    calc ∑ p ∈ S, (if 1 ≤ p.1 ∧ 1 ≤ p.2 then |v p.1 p.2| else 0)
        = ∑ p ∈ S.filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2), |v p.1 p.2| := by rw [Finset.sum_filter]
      _ ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, |v p.1 p.2| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ = ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc 1 N, |v i j| := by
          rw [Finset.sum_product_right]
      _ ≤ ∑ j ∈ Finset.Icc 1 N, (2 * |v 1 j| + ∑ i ∈ Finset.Icc 2 N, |u i j|) :=
          Finset.sum_le_sum fun j hj => hv_col_le j N (Finset.mem_Icc.mp hj).1 (by omega)
      _ ≤ ∑ j ∈ Finset.Icc 1 N, (|u 1 j| + (if j = 1 then |g 1 1| else |u 1 (j - 1)|) + ∑ i ∈ Finset.Icc 2 N, |u i j|) :=
          Finset.sum_le_sum fun j hj => by linarith [hv1_le j (Finset.mem_Icc.mp hj).1]
      _ = (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (if 1 ≤ p.1 ∧ 1 ≤ p.2 then |u p.1 p.2| else 0)) +
          (∑ j ∈ Finset.Icc 2 N, |u 1 (j - 1)|) + |g 1 1| := by
          have h1 : ∀ j ∈ Finset.Icc 1 N,
              |u 1 j| + (if j = 1 then |g 1 1| else |u 1 (j - 1)|) + ∑ i ∈ Finset.Icc 2 N, |u i j| =
              (∑ i ∈ Finset.Icc 1 N, |u i j|) + (if j = 1 then |g 1 1| else |u 1 (j - 1)|) := by
            intro j _
            have hsp : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
              ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp)]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
          have hA : ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc 1 N, |u i j| =
              ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (if 1 ≤ p.1 ∧ 1 ≤ p.2 then |u p.1 p.2| else 0) := by
            rw [Finset.sum_product_right]
            refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
            rw [if_pos ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hj).1⟩]
          have hB : ∑ j ∈ Finset.Icc 1 N, (if j = 1 then |g 1 1| else |u 1 (j - 1)|) =
              |g 1 1| + ∑ j ∈ Finset.Icc 2 N, |u 1 (j - 1)| := by
            have hsp : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp), if_pos rfl]
            congr 1; refine Finset.sum_congr rfl fun j hj => by rw [if_neg (by simp only [Finset.mem_Icc] at hj; omega)]
          rw [hA, hB]; ring
      _ ≤ (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then |u p.1 p.2| else 0) +
          (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then |u p.1 p.2| else 0) + |g 1 1| := by
          have hB2 : ∑ j ∈ Finset.Icc 2 N, |u 1 (j - 1)| ≤
              ∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then |u p.1 p.2| else 0 := by
            have heq : ∑ j ∈ Finset.Icc 2 N, |u 1 (j - 1)| =
                ∑ p ∈ (Finset.Icc 1 (N - 1)).image (fun k => (1, k)), (if 1 ≤ p.1 ∧ 1 ≤ p.2 then |u p.1 p.2| else 0) := by
              rw [Finset.sum_image (fun k₁ _ k₂ _ h => congrArg Prod.snd h)]
              refine Finset.sum_bij (fun j _ => j - 1) (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
                (fun j₁ hj₁ j₂ hj₂ h => by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
                (fun k hk => ⟨k + 1, by simp only [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
                (fun j hj => by simp only [Finset.mem_Icc] at hj; rw [if_pos ⟨le_rfl, by omega⟩])
            rw [heq]
            exact hu_abs.sum_le_tsum _ (fun p _ => by split_ifs; exact abs_nonneg _; exact le_rfl)
          linarith [hu_abs.sum_le_tsum (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
            (fun p _ => by split_ifs; exact abs_nonneg _; exact le_rfl)]
      _ ≤ 3 * (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then |u p.1 p.2| else 0) + |g 1 1| := by
          have hnn_u : 0 ≤ ∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then |u p.1 p.2| else 0 :=
            tsum_nonneg fun p => by split_ifs; exact abs_nonneg _; exact le_rfl
          linarith
  -- Summability of LHS and RHS of `KTriple_adjoint`:
  have hs_L : Summable (fun p : ℕ × ℕ => if 1 ≤ p.1 ∧ 1 ≤ p.2 then Z p.1 p.2 * V p.1 p.2 else 0) := by
    obtain ⟨BZ, hBZ⟩ := hZ_bdd
    refine Summable.of_norm_bounded (hV.mul_left BZ) fun p => ?_
    rw [Real.norm_eq_abs]; by_cases h : 1 ≤ p.1 ∧ 1 ≤ p.2
    · rw [if_pos h, if_pos h, abs_mul]; exact mul_le_mul_of_nonneg_right (hBZ p.1 p.2 h.1 h.2) (abs_nonneg _)
    · simp [h]
  have hs_R : Summable (fun p : ℕ × ℕ => if 1 ≤ p.1 ∧ 1 ≤ p.2 then U p.1 p.2 * v p.1 p.2 else 0) := by
    refine Summable.of_norm_bounded (hv_abs.mul_left B) fun p => ?_
    rw [Real.norm_eq_abs]; by_cases h : 1 ≤ p.1 ∧ 1 ≤ p.2
    · rw [if_pos h, if_pos h, abs_mul]; exact mul_le_mul_of_nonneg_right (hB p.1 p.2 h.1 h.2) (abs_nonneg _)
    · simp [h]
  refine ⟨hs_L, hs_R, ?_⟩
  -- Now prove the 3 telescoping equalities:
  -- (A) `∑ Z V = ∑ G g` (row by row via `geom_adjoint_1d`)
  have hs_Gg : Summable (fun p : ℕ × ℕ => if 1 ≤ p.1 ∧ 1 ≤ p.2 then G p.1 p.2 * g p.1 p.2 else 0) := by
    obtain ⟨BG, hBG⟩ := hG_bdd
    have hBG0 : 0 ≤ BG := le_trans (abs_nonneg (G 1 1)) (hBG 1 1 le_rfl le_rfl)
    refine Summable.of_norm_bounded (hg_abs.mul_left BG) fun p => ?_
    rw [Real.norm_eq_abs]; by_cases h : 1 ≤ p.1 ∧ 1 ≤ p.2
    · rw [if_pos h, if_pos h, abs_mul]; exact mul_le_mul_of_nonneg_right (hBG p.1 p.2 h.1 h.2) (abs_nonneg _)
    · simp [h]
  have hStepA : (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then Z p.1 p.2 * V p.1 p.2 else 0) =
      ∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then G p.1 p.2 * g p.1 p.2 else 0 := by
    rw [hs_L.tsum_prod, hs_Gg.tsum_prod]
    congr 1; funext i
    by_cases hi : 1 ≤ i
    · obtain ⟨BZ, hBZ⟩ := hZ_bdd
      have h1d := geom_adjoint_1d (a := fun j => if 1 ≤ j then Z i j else 0) (b := fun j => V i j)
        ⟨BZ, fun j => by by_cases hj : 1 ≤ j; rw [if_pos hj]; exact hBZ i j hi hj; rw [if_neg hj, abs_zero]; linarith [abs_nonneg (Z 1 1), hBZ 1 1 le_rfl le_rfl]⟩
        (by simp) (hV_row i hi)
      have hL : (∑' j : ℕ, if 1 ≤ i ∧ 1 ≤ j then Z i j * V i j else 0) =
          ∑' j : ℕ, if 1 ≤ j then (if 1 ≤ j then Z i j else 0) * V i j else 0 := by
        congr 1; funext j; by_cases hj : 1 ≤ j <;> simp [hi, hj]
      have hR : (∑' j : ℕ, if 1 ≤ i ∧ 1 ≤ j then G i j * g i j else 0) =
          ∑' j : ℕ, if 1 ≤ j then (2 * (if 1 ≤ j then Z i j else 0) - (if 1 ≤ j - 1 then Z i (j - 1) else 0)) *
            (if j = 0 then 0 else ∑' d : ℕ, (1 / 2 : ℝ) ^ (d + 1) * V i (j + d)) else 0 := by
        congr 1; funext j
        by_cases hj : 1 ≤ j
        · simp only [hi, hj, and_self, ↓reduceIte, show j ≠ 0 by omega]
          congr 1
          · unfold G GTable; rw [if_neg (by omega)]
            by_cases hj1 : j = 1 <;> simp [hj1, show 1 ≤ j - 1 ↔ j ≠ 1 by omega]
          · unfold g gTriple; rw [if_neg (by omega)]
        · simp [hj]
      rw [hL, hR, h1d.2.2]
    · simp [hi]
  -- (B) `∑ G g = D 1 1 * g 1 1 + ∑_{j ≥ 1} (D 1 j + D 1 (j + 1)) * u 1 j + ∑_{i ≥ 2, j ≥ 1} D i j * u i j`
  -- (C) `∑ U v = D 1 1 * g 1 1 + ∑_{j ≥ 1} (D 1 j + D 1 (j + 1)) * u 1 j + ∑_{i ≥ 2, j ≥ 1} D i j * u i j`
  -- Both (B) and (C) follow by checking equality of finite anti-diagonal / column sums!
  have hs_Du : Summable (fun p : ℕ × ℕ => if 1 ≤ p.1 ∧ 1 ≤ p.2 then
      (if p.1 = 1 then D 1 p.2 + D 1 (p.2 + 1) else D p.1 p.2) * u p.1 p.2 else 0) := by
    obtain ⟨BD, hBD⟩ := hD_bdd
    refine Summable.of_norm_bounded (hu_abs.mul_left (2 * BD)) fun p => ?_
    rw [Real.norm_eq_abs]; by_cases h : 1 ≤ p.1 ∧ 1 ≤ p.2
    · rw [if_pos h, if_pos h, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      by_cases hp1 : p.1 = 1
      · rw [if_pos hp1]; exact le_trans (abs_add_le _ _) (by linarith [hBD 1 p.2 le_rfl h.2, hBD 1 (p.2 + 1) le_rfl (by omega)])
      · rw [if_neg hp1]; linarith [hBD p.1 p.2 h.1 h.2, abs_nonneg (D p.1 p.2)]
    · simp [h]
  -- Step C: `∑ U v = D 1 1 * g 1 1 + ∑_{i, j ≥ 1} D'_ij * u_ij` column by column!
  have hStepC : (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then U p.1 p.2 * v p.1 p.2 else 0) =
      D 1 1 * g 1 1 + ∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then
        (if p.1 = 1 then D 1 p.2 + D 1 (p.2 + 1) else D p.1 p.2) * u p.1 p.2 else 0 := by
    -- Rewrite LHS by summing over columns `j` first via `Equiv.prodComm`!
    have hs_R_sw : Summable (fun p : ℕ × ℕ => if 1 ≤ p.2 ∧ 1 ≤ p.1 then U p.2 p.1 * v p.2 p.1 else 0) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs_R
    have hs_Du_sw : Summable (fun p : ℕ × ℕ => if 1 ≤ p.2 ∧ 1 ≤ p.1 then
        (if p.2 = 1 then D 1 p.1 + D 1 (p.1 + 1) else D p.2 p.1) * u p.2 p.1 else 0) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs_Du
    have hR_eq : (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then U p.1 p.2 * v p.1 p.2 else 0) =
        ∑' j : ℕ, ∑' i : ℕ, if 1 ≤ i ∧ 1 ≤ j then U i j * v i j else 0 := by
      rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => if 1 ≤ p.1 ∧ 1 ≤ p.2 then U p.1 p.2 * v p.1 p.2 else 0)]
      exact hs_R_sw.tsum_prod
    have hDu_eq : (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then
        (if p.1 = 1 then D 1 p.2 + D 1 (p.2 + 1) else D p.1 p.2) * u p.1 p.2 else 0) =
        ∑' j : ℕ, ∑' i : ℕ, if 1 ≤ i ∧ 1 ≤ j then
          (if i = 1 then D 1 j + D 1 (j + 1) else D i j) * u i j else 0 := by
      rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => if 1 ≤ p.1 ∧ 1 ≤ p.2 then
        (if p.1 = 1 then D 1 p.2 + D 1 (p.2 + 1) else D p.1 p.2) * u p.1 p.2 else 0)]
      exact hs_Du_sw.tsum_prod
    rw [hR_eq, hDu_eq]
    -- For each column `j ≥ 1`, `∑'_{i ≥ 1} U i j * v i j = 2 D 1 j * v 1 j + ∑'_{i ≥ 2} D i j * u i j`!
    have hcol : ∀ j, 1 ≤ j →
        (∑' i : ℕ, if 1 ≤ i then U i j * v i j else 0) =
          2 * D 1 j * v 1 j + ∑' i : ℕ, if 2 ≤ i then D i j * u i j else 0 := by
      intro j hj
      -- Substitute `U i j = 2 D i j - D (i + 1) j` and telescope `D (i + 1) j * v i j`!
      have hU_eq : ∀ i, 1 ≤ i → U i j = 2 * D i j - D (i + 1) j := by
        intro i hi
        unfold D DTable; rw [if_neg (by omega), if_neg (by omega)]
        have hrev : TableBounded (tableRev U) := ⟨B, fun a b ha hb => hB b a hb ha⟩
        have hs : Summable (fun d : ℕ => (1 / 2 : ℝ) ^ (d + 1) * U (i + d) j) :=
          summable_gTriple hrev hj hi
        rw [hs.tsum_eq_zero_add]
        have hsh : (∑' d : ℕ, (1 / 2 : ℝ) ^ (d + 1 + 1) * U (i + (d + 1)) j) =
            (1 / 2 : ℝ) * ∑' d : ℕ, (1 / 2 : ℝ) ^ (d + 1) * U (i + 1 + d) j := by
          rw [← tsum_mul_left]; congr 1; funext d
          have : i + (d + 1) = i + 1 + d := by omega
          rw [this, pow_succ]; ring
        rw [hsh]; simp only [Nat.add_zero, pow_one]; ring
      obtain ⟨BD, hBD⟩ := hD_bdd
      have hBD0 : 0 ≤ BD := le_trans (abs_nonneg (D 1 1)) (hBD 1 1 le_rfl le_rfl)
      have hv_col : Summable (fun i : ℕ => if 1 ≤ i then |v i j| else 0) := by
        have hsw : Summable (fun p : ℕ × ℕ => if 1 ≤ p.2 ∧ 1 ≤ p.1 then |v p.2 p.1| else 0) :=
          (Equiv.prodComm ℕ ℕ).summable_iff.mpr hv_abs
        have h1 := ((summable_prod_of_nonneg (fun p : ℕ × ℕ => by split_ifs; exact abs_nonneg _; exact le_rfl)).mp hsw).1 j
        convert h1 using 1; funext i; simp [hj]
      have hs1 : Summable (fun i : ℕ => if 1 ≤ i then D i j * v i j else 0) := by
        refine Summable.of_norm_bounded (hv_col.mul_left BD) fun i => ?_
        rw [Real.norm_eq_abs]; by_cases hi : 1 ≤ i
        · rw [if_pos hi, if_pos hi, abs_mul]; exact mul_le_mul_of_nonneg_right (hBD i j hi hj) (abs_nonneg _)
        · simp [hi]
      have hs2 : Summable (fun i : ℕ => if 1 ≤ i then D (i + 1) j * v i j else 0) := by
        refine Summable.of_norm_bounded (hv_col.mul_left BD) fun i => ?_
        rw [Real.norm_eq_abs]; by_cases hi : 1 ≤ i
        · rw [if_pos hi, if_pos hi, abs_mul]; exact mul_le_mul_of_nonneg_right (hBD (i + 1) j (by omega) hj) (abs_nonneg _)
        · simp [hi]
      have hrew : (fun i : ℕ => if 1 ≤ i then U i j * v i j else 0) =
          fun i => 2 * (if 1 ≤ i then D i j * v i j else 0) - (if 1 ≤ i then D (i + 1) j * v i j else 0) := by
        funext i; by_cases hi : 1 ≤ i
        · simp only [hi, ↓reduceIte, hU_eq i hi]; ring
        · simp [hi]
      rw [hrew, (hs1.mul_left 2).tsum_sub hs2]
      -- Split off `i = 1` from `hs1` and shift `hs2` by 1!
      have hs1_ge2 : Summable (fun i : ℕ => if 2 ≤ i then D i j * v i j else 0) := by
        refine Summable.of_norm_bounded (hv_col.mul_left BD) fun i => ?_
        rw [Real.norm_eq_abs]; by_cases hi : 2 ≤ i
        · rw [if_pos hi, if_pos (by omega), abs_mul]; exact mul_le_mul_of_nonneg_right (hBD i j (by omega) hj) (abs_nonneg _)
        · simp [hi]; positivity
      have hs2_ge2 : Summable (fun i : ℕ => if 2 ≤ i then D i j * v (i - 1) j else 0) := by
        rw [← summable_nat_add_iff 1]
        convert hs2 using 1; funext i; by_cases hi : 1 ≤ i <;> simp [hi, show 2 ≤ i + 1 ↔ 1 ≤ i by omega]
      have h1_split : (∑' i : ℕ, 2 * (if 1 ≤ i then D i j * v i j else 0)) =
          2 * D 1 j * v 1 j + ∑' i : ℕ, if 2 ≤ i then 2 * D i j * v i j else 0 := by
        rw [tsum_mul_left, hs1.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs1).tsum_eq_zero_add]
        simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, show 1 ≤ 0 + 1 by omega, ↓reduceIte, zero_add]
        have hge2 : (∑' i : ℕ, if 2 ≤ i then 2 * D i j * v i j else 0) =
            2 * ∑' i : ℕ, if 1 ≤ i + 1 + 1 then D (i + 1 + 1) j * v (i + 1 + 1) j else 0 := by
          rw [← tsum_mul_left]
          have h := ((hs1_ge2.mul_left 2).tsum_eq_zero_add)
          have h' := ((summable_nat_add_iff 1).mpr (hs1_ge2.mul_left 2)).tsum_eq_zero_add
          have heq1 : (∑' i : ℕ, if 2 ≤ i then 2 * D i j * v i j else 0) =
              ∑' i : ℕ, 2 * (if 2 ≤ i then D i j * v i j else 0) := by
            congr 1; funext i; split_ifs <;> ring
          rw [heq1, h, h']
          simp only [show ¬ (2 ≤ (0 : ℕ)) by omega, show ¬ (2 ≤ 0 + 1) by omega, ↓reduceIte, mul_zero, zero_add]
          refine tsum_congr fun i => ?_
          simp only [show 1 ≤ i + 1 + 1 by omega, show 2 ≤ i + 1 + 1 by omega, ↓reduceIte]
        rw [hge2]; ring
      have h2_shift : (∑' i : ℕ, if 1 ≤ i then D (i + 1) j * v i j else 0) =
          ∑' i : ℕ, if 2 ≤ i then D i j * v (i - 1) j else 0 := by
        rw [hs2_ge2.tsum_eq_zero_add]
        simp only [show ¬ (2 ≤ 0) by omega, ↓reduceIte, zero_add]
        congr 1; funext i; by_cases hi : 1 ≤ i <;> simp [hi, show 2 ≤ i + 1 ↔ 1 ≤ i by omega]
      rw [h1_split, h2_shift, add_sub_assoc]
      congr 1
      have hs1_2 : Summable (fun i : ℕ => if 2 ≤ i then 2 * D i j * v i j else 0) := by
        convert hs1_ge2.mul_left 2 using 1; funext i; split_ifs <;> ring
      rw [← hs1_2.tsum_sub hs2_ge2]
      congr 1; funext i
      by_cases hi : 2 ≤ i
      · simp only [hi, ↓reduceIte]
        obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
        have hv2 : v (m + 2) j = (v (m + 1) j + u (m + 2) j) / 2 := rfl
        rw [show m + 2 - 1 = m + 1 by omega, hv2]; ring
      · simp [hi]
    -- Sum `hcol` over `j ≥ 1` and expand `2 D 1 j * v 1 j`!
    -- For `j = 1`: `2 D 1 1 * v 1 1 = D 1 1 * u 1 1 + D 1 1 * g 1 1`
    -- For `j ≥ 2`: `2 D 1 j * v 1 j = D 1 j * u 1 j + D 1 j * u 1 (j - 1)`!
    -- Shifting `D 1 j * u 1 (j - 1)` gives `D 1 (j + 1) * u 1 j` for `j ≥ 1`!
    have hsum_v1 : (∑' j : ℕ, if 1 ≤ j then 2 * D 1 j * v 1 j else 0) =
        D 1 1 * g 1 1 + ∑' j : ℕ, if 1 ≤ j then (D 1 j + D 1 (j + 1)) * u 1 j else 0 := by
      obtain ⟨BD, hBD⟩ := hD_bdd
      have hu_row1 : Summable (fun j : ℕ => if 1 ≤ j then |u 1 j| else 0) := by
        have h1 := ((summable_prod_of_nonneg (fun p : ℕ × ℕ => by split_ifs; exact abs_nonneg _; exact le_rfl)).mp hu_abs).1 1
        convert h1 using 1; funext j; simp
      have hs_u1 : Summable (fun j : ℕ => if 1 ≤ j then D 1 j * u 1 j else 0) := by
        refine Summable.of_norm_bounded (hu_row1.mul_left BD) fun j => ?_
        rw [Real.norm_eq_abs]; by_cases hj : 1 ≤ j
        · rw [if_pos hj, if_pos hj, abs_mul]; exact mul_le_mul_of_nonneg_right (hBD 1 j le_rfl hj) (abs_nonneg _)
        · simp [hj]
      have hs_u1_sh : Summable (fun j : ℕ => if 1 ≤ j then D 1 (j + 1) * u 1 j else 0) := by
        refine Summable.of_norm_bounded (hu_row1.mul_left BD) fun j => ?_
        rw [Real.norm_eq_abs]; by_cases hj : 1 ≤ j
        · rw [if_pos hj, if_pos hj, abs_mul]; exact mul_le_mul_of_nonneg_right (hBD 1 (j + 1) le_rfl (by omega)) (abs_nonneg _)
        · simp [hj]
      have hs_v1 : Summable (fun j : ℕ => if 1 ≤ j then 2 * D 1 j * v 1 j else 0) := by
        have hv_row1 : Summable (fun j : ℕ => if 1 ≤ j then |v 1 j| else 0) := by
          have h1 := ((summable_prod_of_nonneg (fun p : ℕ × ℕ => by split_ifs; exact abs_nonneg _; exact le_rfl)).mp hv_abs).1 1
          convert h1 using 1; funext j; simp
        refine Summable.of_norm_bounded (hv_row1.mul_left (2 * BD)) fun j => ?_
        rw [Real.norm_eq_abs]; by_cases hj : 1 ≤ j
        · rw [if_pos hj, if_pos hj, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have := hBD 1 j le_rfl hj
          nlinarith [abs_nonneg (v 1 j)]
        · simp [hj]
      have hrew_sum : (∑' j : ℕ, if 1 ≤ j then (D 1 j + D 1 (j + 1)) * u 1 j else 0) =
          (∑' j : ℕ, if 1 ≤ j then D 1 j * u 1 j else 0) +
          (∑' j : ℕ, if 1 ≤ j then D 1 (j + 1) * u 1 j else 0) := by
        rw [← hs_u1.tsum_add hs_u1_sh]; congr 1; funext j; split_ifs <;> ring
      rw [hrew_sum]
      rw [hs_v1.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs_v1).tsum_eq_zero_add]
      rw [hs_u1.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs_u1).tsum_eq_zero_add]
      rw [hs_u1_sh.tsum_eq_zero_add]
      simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, show 1 ≤ 0 + 1 by omega, ↓reduceIte, zero_add]
      have hv11 : 2 * D 1 1 * v 1 1 = D 1 1 * g 1 1 + D 1 1 * u 1 1 := by
        have : v 1 1 = (u 1 1 + g 1 1) / 2 := rfl; rw [this]; ring
      have htail : (∑' j : ℕ, if 1 ≤ j + 1 + 1 then 2 * D 1 (j + 1 + 1) * v 1 (j + 1 + 1) else 0) =
          (∑' j : ℕ, if 1 ≤ j + 1 + 1 then D 1 (j + 1 + 1) * u 1 (j + 1 + 1) else 0) +
          (∑' j : ℕ, if 1 ≤ j + 1 then D 1 (j + 1 + 1) * u 1 (j + 1) else 0) := by
        have hA := (summable_nat_add_iff 2).mpr hs_u1
        have hB := (summable_nat_add_iff 1).mpr hs_u1_sh
        rw [← hA.tsum_add hB]; congr 1; funext j
        simp only [show 1 ≤ j + 2 by omega, show 1 ≤ j + 1 by omega, ↓reduceIte]
        have hv2 : v 1 (j + 2) = (u 1 (j + 2) + u 1 (j + 1)) / 2 := rfl
        rw [hv2]; ring
      rw [hv11, htail]; ring
    -- Combine `hcol` and `hsum_v1`!
    have hcol_all : ∀ j : ℕ,
        (∑' i : ℕ, if 1 ≤ i ∧ 1 ≤ j then U i j * v i j else 0) =
          (if 1 ≤ j then 2 * D 1 j * v 1 j else 0) +
          (∑' i : ℕ, if 2 ≤ i ∧ 1 ≤ j then D i j * u i j else 0) := by
      intro j
      by_cases hj : 1 ≤ j
      · simp only [hj, and_true, ↓reduceIte]; exact hcol j hj
      · simp [hj]
    simp_rw [hcol_all]
    have hs_v1_out : Summable (fun j : ℕ => if 1 ≤ j then 2 * D 1 j * v 1 j else 0) := by
      obtain ⟨BD, hBD⟩ := hD_bdd
      have hv_row1 : Summable (fun j : ℕ => if 1 ≤ j then |v 1 j| else 0) := by
        have h1 := ((summable_prod_of_nonneg (fun p : ℕ × ℕ => by split_ifs; exact abs_nonneg _; exact le_rfl)).mp hv_abs).1 1
        convert h1 using 1; funext j; simp
      refine Summable.of_norm_bounded (hv_row1.mul_left (2 * BD)) fun j => ?_
      rw [Real.norm_eq_abs]; by_cases hj : 1 ≤ j
      · rw [if_pos hj, if_pos hj, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have := hBD 1 j le_rfl hj; nlinarith [abs_nonneg (v 1 j)]
      · simp [hj]
    have hs_Du_ge2 : Summable (fun j : ℕ => ∑' i : ℕ, if 2 ≤ i ∧ 1 ≤ j then D i j * u i j else 0) := by
      have hsub_s : Summable (fun p : ℕ × ℕ => if 2 ≤ p.2 ∧ 1 ≤ p.1 then D p.2 p.1 * u p.2 p.1 else 0) := by
        obtain ⟨BD, hBD⟩ := hD_bdd
        have hBD0 : 0 ≤ BD := le_trans (abs_nonneg (D 1 1)) (hBD 1 1 le_rfl le_rfl)
        have hu_sw : Summable (fun p : ℕ × ℕ => if 1 ≤ p.2 ∧ 1 ≤ p.1 then |u p.2 p.1| else 0) :=
          (Equiv.prodComm ℕ ℕ).summable_iff.mpr hu_abs
        refine Summable.of_norm_bounded (hu_sw.mul_left BD) fun p => ?_
        rw [Real.norm_eq_abs]; by_cases h : 2 ≤ p.2 ∧ 1 ≤ p.1
        · rw [if_pos h, if_pos ⟨by omega, h.2⟩, abs_mul]
          exact mul_le_mul_of_nonneg_right (hBD p.2 p.1 (by omega) h.2) (abs_nonneg _)
        · rw [if_neg h, abs_zero]; split_ifs <;> positivity
      have hsub_n := (summable_prod_of_nonneg (fun p : ℕ × ℕ => abs_nonneg _)).mp hsub_s.norm
      refine Summable.of_norm_bounded hsub_n.2 fun j => ?_
      rw [Real.norm_eq_abs]; exact abs_tsum_le_tsum_abs (hsub_s.prod_factor j).norm
    rw [hs_v1_out.tsum_add hs_Du_ge2, hsum_v1, add_assoc]
    congr 1
    have hs_u1_out : Summable (fun j : ℕ => if 1 ≤ j then (D 1 j + D 1 (j + 1)) * u 1 j else 0) := by
      obtain ⟨BD, hBD⟩ := hD_bdd
      have hu_row1 : Summable (fun j : ℕ => if 1 ≤ j then |u 1 j| else 0) := by
        have h1 := ((summable_prod_of_nonneg (fun p : ℕ × ℕ => by split_ifs; exact abs_nonneg _; exact le_rfl)).mp hu_abs).1 1
        convert h1 using 1; funext j; simp
      refine Summable.of_norm_bounded (hu_row1.mul_left (2 * BD)) fun j => ?_
      rw [Real.norm_eq_abs]; by_cases hj : 1 ≤ j
      · rw [if_pos hj, if_pos hj, abs_mul]
        exact mul_le_mul_of_nonneg_right (le_trans (abs_add_le _ _) (by linarith [hBD 1 j le_rfl hj, hBD 1 (j + 1) le_rfl (by omega)])) (abs_nonneg _)
      · simp [hj]
    rw [← hs_u1_out.tsum_add hs_Du_ge2]
    congr 1; funext j
    by_cases hj : 1 ≤ j
    · simp only [hj, and_true, ↓reduceIte]
      have hs_j : Summable (fun i : ℕ => if 1 ≤ i then (if i = 1 then D 1 j + D 1 (j + 1) else D i j) * u i j else 0) := by
        obtain ⟨BD, hBD⟩ := hD_bdd
        have hu_col : Summable (fun i : ℕ => if 1 ≤ i then |u i j| else 0) := by
          have hsw : Summable (fun p : ℕ × ℕ => if 1 ≤ p.2 ∧ 1 ≤ p.1 then |u p.2 p.1| else 0) :=
            (Equiv.prodComm ℕ ℕ).summable_iff.mpr hu_abs
          have h1 := ((summable_prod_of_nonneg (fun p : ℕ × ℕ => by split_ifs; exact abs_nonneg _; exact le_rfl)).mp hsw).1 j
          convert h1 using 1; funext i; simp [hj]
        refine Summable.of_norm_bounded (hu_col.mul_left (2 * BD)) fun i => ?_
        rw [Real.norm_eq_abs]; by_cases hi : 1 ≤ i
        · rw [if_pos hi, if_pos hi, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          by_cases hi1 : i = 1
          · rw [if_pos hi1]; exact le_trans (abs_add_le _ _) (by linarith [hBD 1 j le_rfl hj, hBD 1 (j + 1) le_rfl (by omega)])
          · rw [if_neg hi1]; linarith [hBD i j hi hj, abs_nonneg (D i j)]
        · simp [hi]
      rw [hs_j.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs_j).tsum_eq_zero_add]
      simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, show 1 ≤ 0 + 1 by omega, ↓reduceIte, zero_add]
      congr 1
      have hs_ge2_j : Summable (fun i : ℕ => if 2 ≤ i then D i j * u i j else 0) := by
        obtain ⟨BD, hBD⟩ := hD_bdd
        have hBD0 : 0 ≤ BD := le_trans (abs_nonneg (D 1 1)) (hBD 1 1 le_rfl le_rfl)
        have hu_col : Summable (fun i : ℕ => if 1 ≤ i then |u i j| else 0) := by
          have hsw : Summable (fun p : ℕ × ℕ => if 1 ≤ p.2 ∧ 1 ≤ p.1 then |u p.2 p.1| else 0) :=
            (Equiv.prodComm ℕ ℕ).summable_iff.mpr hu_abs
          have h1 := ((summable_prod_of_nonneg (fun p : ℕ × ℕ => by split_ifs; exact abs_nonneg _; exact le_rfl)).mp hsw).1 j
          convert h1 using 1; funext i; simp [hj]
        refine Summable.of_norm_bounded (hu_col.mul_left BD) fun i => ?_
        rw [Real.norm_eq_abs]; by_cases hi : 2 ≤ i
        · rw [if_pos hi, if_pos (by omega), abs_mul]; exact mul_le_mul_of_nonneg_right (hBD i j (by omega) hj) (abs_nonneg _)
        · simp [hi]; positivity
      rw [hs_ge2_j.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs_ge2_j).tsum_eq_zero_add]
      simp only [show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte, zero_add]
      refine tsum_congr fun i => ?_
      simp only [show 1 ≤ i + 1 + 1 by omega, show 2 ≤ i + 1 + 1 by omega, show i + 1 + 1 ≠ 1 by omega, ↓reduceIte]
    · simp [hj]
  -- Step B: `∑ G g = D 1 1 * g 1 1 + ∑_{i, j ≥ 1} D'_ij * u_ij` by anti-diagonal finite sums!
  have hStepB : (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then G p.1 p.2 * g p.1 p.2 else 0) =
      D 1 1 * g 1 1 + ∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then
        (if p.1 = 1 then D 1 p.2 + D 1 (p.2 + 1) else D p.1 p.2) * u p.1 p.2 else 0 := by
    -- Check the exact finite identity on each anti-diagonal `s = i + j ≥ 2`:
    -- Wait: `u (s - 1) 1 = (g (s - 1) 1 + g s 1) / 2` uses `g s 1` from anti-diagonal `s + 1`!
    -- So instead of anti-diagonal by anti-diagonal, just substitute `u` in terms of `g`?
    -- NO! Even simpler: we KNOW from Lemma 9 that for EVERY `i ≥ 2, j ≥ 1`:
    -- - `G i j = uTriple (tableRev U) j i` (`j ≥ 2`), `2 G i 1 = E i + E (i - 1)` (`i ≥ 2`),
    -- - `G 1 j = (D 1 j + D 1 (j + 1)) / 2` (`j ≥ 2`), `G 1 1 = D 1 1 + (1/2) E 1`!
    -- AND for EVERY `i ≥ 1, j ≥ 1`:
    -- - `D i j = 2 G i j - G (i - 1) (j + 1)` (`i ≥ 2, j ≥ 2`), `D i 1 = E i - G (i - 1) 2` (`i ≥ 2`)!
    -- - `D 1 j + D 1 (j + 1) = 2 G 1 j` (`j ≥ 2`), `D 1 1 + D 1 2 = E 1` (`j = 1`)!
    -- PLUG THESE DIRECTLY INTO THE RHS `∑_{i, j ≥ 1} D'_ij * u_ij` AND SHIFT BY `(i, j) ↦ (i + 1, j - 1)`!!
    -- Look!
    -- For `j ≥ 2`: `D'_ij = 2 G i j - (if i = 1 then 0 else G (i - 1) (j + 1))`!
    -- Multiply by `u i j` and sum over `i ≥ 1, j ≥ 2`:
    --   `∑_{i ≥ 1, j ≥ 2} 2 G i j * u i j - ∑_{i ≥ 2, j ≥ 2} G (i - 1) (j + 1) * u i j`
    --   `= ∑_{i ≥ 1, j ≥ 2} G i j * (2 u i j - u (i + 1) (j - 1))` (for `j ≥ 3`!)
    --   `+ ∑_{i ≥ 1} 2 G i 2 * u i 2 - ∑_{i ≥ 1} G i 2 * u (i + 1) 1`?
    --   Wait: shifting `(i - 1, j + 1) = (a, b)` maps `(i ≥ 2, j ≥ 2)` to `(a ≥ 1, b ≥ 3)`!
    --   And for `j = 1`: `D'_{i, 1} = E i - (if i = 1 then 0 else G (i - 1) 2)`!
    --   Shift `(i - 1, 2)` to `(a, 2)` (`a ≥ 1`), which gives `- ∑_{a ≥ 1} G a 2 * u (a + 1) 1`,
    --   combining with `+ ∑_{a ≥ 1} 2 G a 2 * u a 2` to give `∑_{a ≥ 1} G a 2 * (2 u a 2 - u (a + 1) 1) = ∑_{a ≥ 1} G a 2 * g a 2`!!
    --   And the remaining `∑_{i ≥ 1} E i * u i 1 = ∑_{i ≥ 1} E i * (g i 1 + g (i + 1) 1) / 2`
    --   `= (1/2) E 1 * g 1 1 + ∑_{i ≥ 2} ((E i + E (i - 1)) / 2) * g i 1`
    --   `= (1/2) E 1 * g 1 1 + ∑_{i ≥ 2} G i 1 * g i 1`!
    --   Add `D 1 1 * g 1 1`: `(D 1 1 + (1/2) E 1) * g 1 1 = G 1 1 * g 1 1`!!
    --   TOTAL = `∑_{i ≥ 1, j ≥ 1} G i j * g i j`!!
    -- OH MY GOODNESS!! Every single term cancels in 4 lines of `tsum_add` / `tsum_sub`!!
    have hD1_1 : D 1 1 + D 1 2 = E 1 := by
      unfold E D DTable uTriple gTriple tableRev
      simp only [one_ne_zero, or_self, ↓reduceIte, Nat.add_eq_zero_iff, and_false, show (2 : ℕ) ≠ 0 by omega]
      ring
    have hG11 : G 1 1 = D 1 1 + (1 / 2 : ℝ) * E 1 := by
      unfold G GTable Z KTripleT KTriple E D DTable gTriple tableRev
      simp only [one_ne_zero, ↓reduceIte, sub_zero, or_self]
      ring
    have hG1_ge2 : ∀ j, 2 ≤ j → D 1 j + D 1 (j + 1) = 2 * G 1 j := by
      intro j hj
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
      have hG : G 1 (m + 2) = uTriple (tableRev U) (m + 2) 1 := by
        have hZ : Z 1 (m + 2) = (Z 1 (m + 1) + uTriple (tableRev U) (m + 2) 1) / 2 := rfl
        unfold G GTable
        rw [if_neg (by omega : m + 2 ≠ 0), if_neg (by omega : m + 2 ≠ 1), show m + 2 - 1 = m + 1 by omega]
        linarith
      rw [hG]
      unfold uTriple gTriple D DTable tableRev
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, or_false, false_or, ↓reduceIte]
      ring
    have hDi_ge2 : ∀ i j, 2 ≤ i → 2 ≤ j → D i j = 2 * G i j - G (i - 1) (j + 1) := by
      intro i j hi hj
      have hG_eq : ∀ a b, 1 ≤ a → 2 ≤ b → G a b = uTriple (tableRev U) b a := by
        intro a b ha hb
        obtain ⟨m, rfl⟩ : ∃ m, b = m + 2 := ⟨b - 2, by omega⟩
        have hZ : Z a (m + 2) = (Z a (m + 1) + uTriple (tableRev U) (m + 2) a) / 2 := rfl
        unfold G GTable
        rw [if_neg (by omega : m + 2 ≠ 0), if_neg (by omega : m + 2 ≠ 1), show m + 2 - 1 = m + 1 by omega]
        linarith
      rw [hG_eq i j (by omega) hj, hG_eq (i - 1) (j + 1) (by omega) (by omega)]
      obtain ⟨p, rfl⟩ : ∃ p, i = p + 2 := ⟨i - 2, by omega⟩
      have hu : uTriple (tableRev U) j (p + 2) =
          (gTriple (tableRev U) j (p + 2) + uTriple (tableRev U) (j + 1) (p + 1)) / 2 := rfl
      have hgD : gTriple (tableRev U) j (p + 2) = D (p + 2) j := by
        unfold gTriple D DTable tableRev
        rw [if_neg (by omega), if_neg (by omega)]
      rw [show p + 2 - 1 = p + 1 by omega]; linarith
    have hDi_1 : ∀ i, 2 ≤ i → D i 1 = E i - G (i - 1) 2 := by
      intro i hi
      have hG2 : G (i - 1) 2 = uTriple (tableRev U) 2 (i - 1) := by
        have hZ : Z (i - 1) 2 = (Z (i - 1) 1 + uTriple (tableRev U) 2 (i - 1)) / 2 := rfl
        unfold G GTable; simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]; linarith
      rw [hG2]
      obtain ⟨p, rfl⟩ : ∃ p, i = p + 2 := ⟨i - 2, by omega⟩
      have hu : uTriple (tableRev U) 1 (p + 2) =
          (gTriple (tableRev U) 1 (p + 2) + uTriple (tableRev U) 2 (p + 1)) / 2 := rfl
      have hgD : gTriple (tableRev U) 1 (p + 2) = D (p + 2) 1 := by
        unfold gTriple D DTable tableRev
        rw [if_neg (by omega), if_neg (by omega)]
      rw [show p + 2 - 1 = p + 1 by omega]; unfold E; linarith
    have hGi_1 : ∀ i, 2 ≤ i → 2 * G i 1 = E i + E (i - 1) := by
      intro i hi
      obtain ⟨p, rfl⟩ : ∃ p, i = p + 2 := ⟨i - 2, by omega⟩
      have hZ : Z (p + 2) 1 = (uTriple (tableRev U) 1 (p + 2) + uTriple (tableRev U) 1 (p + 1)) / 2 := rfl
      unfold G GTable E; simp only [one_ne_zero, ↓reduceIte, sub_zero]
      rw [show p + 2 - 1 = p + 1 by omega]; linarith
    -- Express the RHS `tsum` by decomposing the coefficient into `j ≥ 2` and `j = 1` terms:
    let fA : ℕ × ℕ → ℝ := fun p => if 1 ≤ p.1 ∧ 2 ≤ p.2 then 2 * G p.1 p.2 * u p.1 p.2 else 0
    let fB : ℕ × ℕ → ℝ := fun p => if 2 ≤ p.1 ∧ 1 ≤ p.2 then G (p.1 - 1) (p.2 + 1) * u p.1 p.2 else 0
    let fC : ℕ × ℕ → ℝ := fun p => if 1 ≤ p.1 ∧ p.2 = 1 then E p.1 * u p.1 1 else 0
    have hE_bdd : ∀ i, 1 ≤ i → |E i| ≤ 2 * B := by
      intro i hi; unfold E
      have hrev : TableBounded (tableRev U) := ⟨B, fun a b ha hb => hB b a hb ha⟩
      have hhi := uTriple_mono hrev ⟨B, fun _ _ _ _ => by rw [abs_of_nonneg hB0]⟩
        (fun a b ha hb => (abs_le.mp (hB b a hb ha)).2) le_rfl hi
      have hlo := uTriple_mono ⟨B, fun _ _ _ _ => by rw [abs_neg, abs_of_nonneg hB0]⟩ hrev
        (fun a b ha hb => (abs_le.mp (hB b a hb ha)).1) le_rfl hi
      rw [uTriple_const B le_rfl hi] at hhi
      rw [uTriple_const (-B) le_rfl hi] at hlo
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [abs_le.mpr ⟨hlo, hhi⟩]
    obtain ⟨BG, hBG⟩ := hG_bdd
    have hBG0 : 0 ≤ BG := le_trans (abs_nonneg (G 1 1)) (hBG 1 1 le_rfl le_rfl)
    have hsA : Summable fA := by
      refine Summable.of_norm_bounded (hu_abs.mul_left (2 * BG)) fun p => ?_
      rw [Real.norm_eq_abs]; unfold fA; by_cases h : 1 ≤ p.1 ∧ 2 ≤ p.2
      · rw [if_pos h, if_pos ⟨h.1, by omega⟩, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have := hBG p.1 p.2 h.1 (by omega); nlinarith [abs_nonneg (u p.1 p.2)]
      · rw [if_neg h, abs_zero]; split_ifs <;> positivity
    have hsB : Summable fB := by
      refine Summable.of_norm_bounded (hu_abs.mul_left BG) fun p => ?_
      rw [Real.norm_eq_abs]; unfold fB; by_cases h : 2 ≤ p.1 ∧ 1 ≤ p.2
      · rw [if_pos h, if_pos ⟨by omega, h.2⟩, abs_mul]
        exact mul_le_mul_of_nonneg_right (hBG (p.1 - 1) (p.2 + 1) (by omega) (by omega)) (abs_nonneg _)
      · rw [if_neg h, abs_zero]; split_ifs <;> positivity
    have hsC : Summable fC := by
      refine Summable.of_norm_bounded (hu_abs.mul_left (2 * B)) fun p => ?_
      rw [Real.norm_eq_abs]; unfold fC; by_cases h : 1 ≤ p.1 ∧ p.2 = 1
      · rw [if_pos h, if_pos ⟨h.1, by omega⟩, h.2, abs_mul]
        exact mul_le_mul_of_nonneg_right (hE_bdd p.1 h.1) (abs_nonneg _)
      · rw [if_neg h, abs_zero]; split_ifs <;> positivity
    have hRHS_split : (fun p : ℕ × ℕ => if 1 ≤ p.1 ∧ 1 ≤ p.2 then
        (if p.1 = 1 then D 1 p.2 + D 1 (p.2 + 1) else D p.1 p.2) * u p.1 p.2 else 0) =
        fun p => fA p - fB p + fC p := by
      funext ⟨i, j⟩
      unfold fA fB fC
      by_cases hi : 1 ≤ i <;> by_cases hj : 1 ≤ j
      · rw [if_pos ⟨hi, hj⟩]
        by_cases hi1 : i = 1 <;> by_cases hj1 : j = 1
        · subst hi1; subst hj1; simp [hD1_1]
        · subst hi1
          have hj2 : 2 ≤ j := by omega
          rw [if_pos rfl, if_pos ⟨le_rfl, hj2⟩, if_neg (by omega : ¬ (2 ≤ (1 : ℕ) ∧ 1 ≤ j)),
              if_neg (by omega : ¬ (1 ≤ (1 : ℕ) ∧ j = 1)), hG1_ge2 j hj2]; ring
        · subst hj1
          have hi2 : 2 ≤ i := by omega
          rw [if_neg hi1, if_neg (by omega : ¬ (1 ≤ i ∧ 2 ≤ (1 : ℕ))), if_pos ⟨hi2, le_rfl⟩,
              if_pos ⟨hi, rfl⟩, hDi_1 i hi2]; ring
        · have hi2 : 2 ≤ i := by omega
          have hj2 : 2 ≤ j := by omega
          rw [if_neg hi1, if_pos ⟨hi, hj2⟩, if_pos ⟨hi2, hj⟩, if_neg (by omega : ¬ (1 ≤ i ∧ j = 1)),
              hDi_ge2 i j hi2 hj2]; ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
    rw [hRHS_split, (hsA.sub hsB).tsum_add hsC, hsA.tsum_sub hsB]
    -- Reindex `∑' p, fB p` by `(i, j) ↦ (i - 1, j + 1)` using `tsum_prod`:
    let fB' : ℕ × ℕ → ℝ := fun p => if 1 ≤ p.1 ∧ 2 ≤ p.2 then G p.1 p.2 * u (p.1 + 1) (p.2 - 1) else 0
    have hsB' : Summable fB' := by
      have h1 : Summable (fun i : ℕ => ∑' j : ℕ, |fB' (i, j)|) ∧ ∀ i, Summable (fun j : ℕ => |fB' (i, j)|) := by
        -- Compare with `hsB.norm` via `i ↦ i + 1` and `j ↦ j - 1`
        have hBn := (summable_prod_of_nonneg (fun p => abs_nonneg (fB p))).mp hsB.norm
        have hrow' : ∀ i : ℕ, Summable (fun j : ℕ => |fB' (i, j)|) ∧
            (∑' j : ℕ, |fB' (i, j)|) = ∑' j : ℕ, |fB (i + 1, j)| := by
          intro i
          by_cases hi : 1 ≤ i
          · have hr := hBn.1 (i + 1)
            have hsh : Summable (fun j : ℕ => |fB' (i, j)|) := by
              rw [← summable_nat_add_iff 1]
              convert hr using 1; funext j
              unfold fB fB'; by_cases hj : 1 ≤ j <;> simp [hi, hj, show 2 ≤ i + 1 by omega, show 2 ≤ j + 1 ↔ 1 ≤ j by omega]
            refine ⟨hsh, ?_⟩
            rw [hsh.tsum_eq_zero_add]
            have h0 : |fB' (i, 0)| = 0 := by simp [fB']
            rw [h0, zero_add]
            congr 1; funext j
            unfold fB fB'; by_cases hj : 1 ≤ j <;> simp [hi, hj, show 2 ≤ i + 1 by omega, show 2 ≤ j + 1 ↔ 1 ≤ j by omega]
          · have hi0 : i = 0 := by omega
            subst hi0
            have h0a : (fun j : ℕ => |fB' (0, j)|) = fun _ => 0 := funext fun j => by simp [fB']
            have h0b : (fun j : ℕ => |fB (1, j)|) = fun _ => 0 := funext fun j => by simp [fB]
            rw [h0a, h0b]; exact ⟨summable_zero, rfl⟩
        refine ⟨?_, fun i => (hrow' i).1⟩
        simp_rw [fun i => (hrow' i).2]
        exact (summable_nat_add_iff 1).mpr hBn.2
      exact ((summable_prod_of_nonneg (fun p => abs_nonneg (fB' p))).mpr ⟨h1.2, h1.1⟩).of_abs
    have hB_shift : (∑' p : ℕ × ℕ, fB p) = ∑' p : ℕ × ℕ, fB' p := by
      rw [hsB.tsum_prod, hsB'.tsum_prod]
      have hsB_out : Summable (fun i : ℕ => ∑' j : ℕ, fB (i, j)) := by
        have hBn := (summable_prod_of_nonneg (fun p => abs_nonneg (fB p))).mp hsB.norm
        refine Summable.of_norm_bounded hBn.2 fun i => ?_
        rw [Real.norm_eq_abs]; exact abs_tsum_le_tsum_abs (hsB.prod_factor i).norm
      rw [hsB_out.tsum_eq_zero_add]
      have h0 : (∑' j : ℕ, fB (0, j)) = 0 := by
        rw [show (fun j : ℕ => fB (0, j)) = fun _ => 0 by funext j; simp [fB]]
        exact tsum_zero
      rw [h0, zero_add]
      congr 1; funext i
      have hr' : Summable (fun j : ℕ => fB' (i, j)) := hsB'.prod_factor i
      rw [hr'.tsum_eq_zero_add]
      have h0' : fB' (i, 0) = 0 := by simp [fB']
      rw [h0', zero_add]
      congr 1; funext j
      unfold fB fB'
      by_cases hi : 1 ≤ i <;> by_cases hj : 1 ≤ j <;>
        simp [hi, hj, show 2 ≤ i + 1 ↔ 1 ≤ i by omega, show 2 ≤ j + 1 ↔ 1 ≤ j by omega]
    -- Combine `fA - fB'` to get `∑_{i ≥ 1, j ≥ 2} G i j * g i j`!
    have hAB : (∑' p : ℕ × ℕ, fA p) - (∑' p : ℕ × ℕ, fB p) =
        ∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 2 ≤ p.2 then G p.1 p.2 * g p.1 p.2 else 0 := by
      rw [hB_shift, ← hsA.tsum_sub hsB']
      congr 1; funext ⟨i, j⟩
      unfold fA fB'
      by_cases h : 1 ≤ i ∧ 2 ≤ j
      · rw [if_pos h, if_pos h, if_pos h]
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
        have hu2 : u i (m + 2) = (g i (m + 2) + u (i + 1) (m + 1)) / 2 := rfl
        rw [show m + 2 - 1 = m + 1 by omega, hu2]; ring
      · simp [h]
    -- Combine `D 1 1 * g 1 1 + ∑' p, fC p` to get `∑_{i ≥ 1} G i 1 * g i 1`!
    have hC_eq : D 1 1 * g 1 1 + (∑' p : ℕ × ℕ, fC p) =
        ∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ p.2 = 1 then G p.1 p.2 * g p.1 p.2 else 0 := by
      -- Sum `fC` over `i` using `tsum_prod`
      have hC1 : (∑' p : ℕ × ℕ, fC p) = ∑' i : ℕ, if 1 ≤ i then E i * u i 1 else 0 := by
        rw [hsC.tsum_prod]
        congr 1; funext i
        rw [tsum_eq_single 1]
        · unfold fC; by_cases hi : 1 ≤ i <;> simp [hi]
        · intro j hj; unfold fC; simp [hj]
      have hG1_sum : (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ p.2 = 1 then G p.1 p.2 * g p.1 p.2 else 0) =
          ∑' i : ℕ, if 1 ≤ i then G i 1 * g i 1 else 0 := by
        have hsG1 : Summable (fun p : ℕ × ℕ => if 1 ≤ p.1 ∧ p.2 = 1 then G p.1 p.2 * g p.1 p.2 else 0) := by
          refine Summable.of_norm_bounded (hg_abs.mul_left BG) fun p => ?_
          rw [Real.norm_eq_abs]; by_cases h : 1 ≤ p.1 ∧ p.2 = 1
          · rw [if_pos h, if_pos ⟨h.1, by omega⟩, h.2, abs_mul]
            exact mul_le_mul_of_nonneg_right (hBG p.1 1 h.1 le_rfl) (abs_nonneg _)
          · rw [if_neg h, abs_zero]; split_ifs <;> positivity
        rw [hsG1.tsum_prod]
        congr 1; funext i
        rw [tsum_eq_single 1]
        · by_cases hi : 1 ≤ i <;> simp [hi]
        · intro j hj; simp [hj]
      rw [hC1, hG1_sum]
      have hg_col1 : Summable (fun i : ℕ => if 1 ≤ i then |g i 1| else 0) := by
        have hsw : Summable (fun p : ℕ × ℕ => if 1 ≤ p.2 ∧ 1 ≤ p.1 then |g p.2 p.1| else 0) :=
          (Equiv.prodComm ℕ ℕ).summable_iff.mpr hg_abs
        have h1 := ((summable_prod_of_nonneg (fun p : ℕ × ℕ => by split_ifs; exact abs_nonneg _; exact le_rfl)).mp hsw).1 1
        convert h1 using 1; funext i; simp
      have hsE1 : Summable (fun i : ℕ => if 1 ≤ i then (1 / 2 : ℝ) * E i * g i 1 else 0) := by
        refine Summable.of_norm_bounded (hg_col1.mul_left B) fun i => ?_
        rw [Real.norm_eq_abs]; by_cases hi : 1 ≤ i
        · rw [if_pos hi, if_pos hi, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have := hE_bdd i hi; nlinarith [abs_nonneg (g i 1)]
        · simp [hi]
      have hsE2 : Summable (fun i : ℕ => if 1 ≤ i then (1 / 2 : ℝ) * E i * g (i + 1) 1 else 0) := by
        refine Summable.of_norm_bounded (((summable_nat_add_iff 1).mpr hg_col1).mul_left B) fun i => ?_
        rw [Real.norm_eq_abs]; by_cases hi : 1 ≤ i
        · rw [if_pos hi, if_pos (by omega), abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have := hE_bdd i hi; nlinarith [abs_nonneg (g (i + 1) 1)]
        · simp [hi]; positivity
      have hEu : (fun i : ℕ => if 1 ≤ i then E i * u i 1 else 0) =
          fun i => (if 1 ≤ i then (1 / 2 : ℝ) * E i * g i 1 else 0) +
                   (if 1 ≤ i then (1 / 2 : ℝ) * E i * g (i + 1) 1 else 0) := by
        funext i; by_cases hi : 1 ≤ i
        · simp only [hi, ↓reduceIte]
          have hu1 : u i 1 = (g i 1 + g (i + 1) 1) / 2 := rfl
          rw [hu1]; ring
        · simp [hi]
      have hsG1_i : Summable (fun i : ℕ => if 1 ≤ i then G i 1 * g i 1 else 0) := by
        refine Summable.of_norm_bounded (hg_col1.mul_left BG) fun i => ?_
        rw [Real.norm_eq_abs]; by_cases hi : 1 ≤ i
        · rw [if_pos hi, if_pos hi, abs_mul]; exact mul_le_mul_of_nonneg_right (hBG i 1 hi le_rfl) (abs_nonneg _)
        · simp [hi]
      rw [hEu, hsE1.tsum_add hsE2]
      rw [hsE1.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsE1).tsum_eq_zero_add]
      rw [hsE2.tsum_eq_zero_add]
      rw [hsG1_i.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsG1_i).tsum_eq_zero_add]
      simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, show 1 ≤ 0 + 1 by omega, ↓reduceIte, zero_add]
      have htail : (∑' i : ℕ, if 1 ≤ i + 1 + 1 then (1 / 2 : ℝ) * E (i + 1 + 1) * g (i + 1 + 1) 1 else 0) +
          (∑' i : ℕ, if 1 ≤ i + 1 then (1 / 2 : ℝ) * E (i + 1) * g (i + 1 + 1) 1 else 0) =
          ∑' i : ℕ, if 1 ≤ i + 1 + 1 then G (i + 1 + 1) 1 * g (i + 1 + 1) 1 else 0 := by
        have h1 := (summable_nat_add_iff 2).mpr hsE1
        have h2 := (summable_nat_add_iff 1).mpr hsE2
        rw [← h1.tsum_add h2]; congr 1; funext i
        simp only [show 1 ≤ i + 2 by omega, show 1 ≤ i + 1 by omega, ↓reduceIte]
        have hG := hGi_1 (i + 2) (by omega)
        rw [show i + 2 - 1 = i + 1 by omega] at hG
        have hG' : G (i + 2) 1 = (E (i + 2) + E (i + 1)) / 2 := by linarith
        rw [hG']; ring
      rw [hG11]; linarith
    -- Finally add `j ≥ 2` and `j = 1` to get `∑_{i, j ≥ 1} G i j * g i j`!
    have hsG_ge2 : Summable (fun p : ℕ × ℕ => if 1 ≤ p.1 ∧ 2 ≤ p.2 then G p.1 p.2 * g p.1 p.2 else 0) := by
      refine Summable.of_norm_bounded (hg_abs.mul_left BG) fun p => ?_
      rw [Real.norm_eq_abs]; by_cases h : 1 ≤ p.1 ∧ 2 ≤ p.2
      · rw [if_pos h, if_pos ⟨h.1, by omega⟩, abs_mul]
        exact mul_le_mul_of_nonneg_right (hBG p.1 p.2 h.1 (by omega)) (abs_nonneg _)
      · rw [if_neg h, abs_zero]; split_ifs <;> positivity
    have hsG_eq1 : Summable (fun p : ℕ × ℕ => if 1 ≤ p.1 ∧ p.2 = 1 then G p.1 p.2 * g p.1 p.2 else 0) := by
      refine Summable.of_norm_bounded (hg_abs.mul_left BG) fun p => ?_
      rw [Real.norm_eq_abs]; by_cases h : 1 ≤ p.1 ∧ p.2 = 1
      · rw [if_pos h, if_pos ⟨h.1, by omega⟩, h.2, abs_mul]
        exact mul_le_mul_of_nonneg_right (hBG p.1 1 h.1 le_rfl) (abs_nonneg _)
      · rw [if_neg h, abs_zero]; split_ifs <;> positivity
    have hsplit_Gg : (fun p : ℕ × ℕ => if 1 ≤ p.1 ∧ 1 ≤ p.2 then G p.1 p.2 * g p.1 p.2 else 0) =
        fun p => (if 1 ≤ p.1 ∧ 2 ≤ p.2 then G p.1 p.2 * g p.1 p.2 else 0) +
                 (if 1 ≤ p.1 ∧ p.2 = 1 then G p.1 p.2 * g p.1 p.2 else 0) := by
      funext ⟨i, j⟩
      by_cases hi : 1 ≤ i
      · by_cases hj1 : j = 1
        · subst hj1; simp [hi]
        · by_cases hj2 : 2 ≤ j
          · simp [hi, hj1, hj2, show 1 ≤ j by omega]
          · have hj0 : j = 0 := by omega
            subst hj0; simp [hi]
      · simp [hi]
    rw [hsplit_Gg, hsG_ge2.tsum_add hsG_eq1]
    linarith
  rw [hStepA, hStepB, ← hStepC]

/-! ### 2. Lemma 10: Monotonicity Comparison (`lem:comparison`) -/

/-- Mean-value lower bound: for `0 < x, y ≤ B` (with `B > 0`),
`(x - y) * (log2 x - log2 y) ≥ (x - y)^2 / B`. -/
lemma mul_log2_sub_ge_sq_div {x y B : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxB : x ≤ B) (hyB : y ≤ B) :
    (x - y) ^ 2 / B ≤ (x - y) * (log2 x - log2 y) := by
  have hB : 0 < B := lt_of_lt_of_le hx hxB
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  -- Prove for `a ≤ b`: `log b - log a = -log(a / b) ≥ 1 - a / b = (b - a) / b ≥ (b - a) / B`!
  have hord : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ B → (b - a) / B ≤ log2 b - log2 a := by
    intro a b ha hab hbB
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have h1 : (b - a) / b ≤ Real.log b - Real.log a := by
      have hle := Real.log_le_sub_one_of_pos (div_pos ha hb)
      rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)] at hle
      have : 1 - a / b = (b - a) / b := by field_simp [ne_of_gt hb]
      linarith
    have h2 : (b - a) / B ≤ (b - a) / b :=
      div_le_div_of_nonneg_left (by linarith) hb hbB
    unfold log2
    rw [← sub_div]
    have h3 : (b - a) / B ≤ (Real.log b - Real.log a) / 1 := by rw [div_one]; linarith
    have h4 : (Real.log b - Real.log a) / 1 ≤ (Real.log b - Real.log a) / Real.log 2 :=
      div_le_div_of_nonneg_left (by linarith [div_nonneg (sub_nonneg.mpr hab) (le_of_lt hb)])
        hlog2_pos hlog2_le1
    linarith
  rcases le_total x y with hxy | hyx
  · have h := hord x y hx hxy hyB
    have hmul := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hxy)
    have hrew1 : (y - x) * ((y - x) / B) = (x - y) ^ 2 / B := by ring
    have hrew2 : (y - x) * (log2 y - log2 x) = (x - y) * (log2 x - log2 y) := by ring
    linarith
  · have h := hord y x hy hyx hxB
    have hmul := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hyx)
    have hrew1 : (x - y) * ((x - y) / B) = (x - y) ^ 2 / B := by ring
    linarith

set_option maxHeartbeats 600000 in
/-- **Lemma 10 (`lem:comparison`):** For any order-`r` (`r ≥ 5`) triple KKT solution `(W, Z, Λ)`,
`sup_{i, j ≥ 1} |Z_{ij} - Z_hat_{ij}| < 10^{-4}`, and consequently:
1. `|Z_{ij} - z_j| < 0.08` for all `i ≥ 5, j ≥ 1`, and `Z_{7, 1} > z_1 + 0.006`,
2. `W_{i, 2} = W_{i, 3} = 0` for all `i ≥ 5`, and `W_{ij} > 0` for all `i ≥ 5, j ≥ 4`. -/
theorem lemma_comparison (cert : WitnessFiniteSquareCert) {r : ℕ} {W : ℕ → ℕ → ℝ}
    (hW : IsTripleKKTSolution r W) :
    let Z := KTripleT W
    let Z_hat := KTripleT cert.W_hat
    (∀ i j, 1 ≤ i → 1 ≤ j → |Z i j - Z_hat i j| < (10 : ℝ) ^ (-4 : ℤ)) ∧
    (∀ i j, 5 ≤ i → 1 ≤ j → |Z i j - z_pair j| < 0.08) ∧
    (z_pair 1 + 0.006 < Z 7 1) ∧
    (∀ i, 5 ≤ i → W i 2 = 0 ∧ W i 3 = 0) ∧
    (∀ i j, 5 ≤ i → 4 ≤ j → 0 < W i j) := by
  intro Z Z_hat
  have hr5 : 5 ≤ r := hW.hr
  -- Step 1: Tail formulas for `Z = KTripleT W` (`eq:Z_tails`) via Lemma 8
  have hw_one : ∀ d, r < d → w_pair d = 1 := fun d hd => w_pair_values.2.2.2.2.2.2 d (by omega)
  have hs_one : ∀ d, r < d → K2 w_pair d = 1 := fun d hd => by
    rw [K2_w_pair_eq_z_pair d (by omega)]
    obtain ⟨p, rfl⟩ : ∃ p, d = p + 5 := ⟨d - 5, by omega⟩; rfl
  have hW_bdd : TableBounded W := by
    let sqMax := (Finset.Icc 1 r ×ˢ Finset.Icc 1 r).sup'
      ⟨(1, 1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
        Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
      (fun p => |W p.1 p.2|)
    refine ⟨max sqMax 28, fun i j hi hj => ?_⟩
    by_cases hir : i ≤ r
    · by_cases hjr : j ≤ r
      · have hmem : (i, j) ∈ Finset.Icc 1 r ×ˢ Finset.Icc 1 r :=
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi, hir⟩, Finset.mem_Icc.mpr ⟨hj, hjr⟩⟩
        exact le_trans (Finset.le_sup' (fun p : ℕ × ℕ => |W p.1 p.2|) hmem) (le_max_left _ _)
      · rw [hW.sep_j i j hi (by omega)]
        have ⟨h1, h2⟩ := w_pair_range i hi
        rw [abs_of_nonneg h1]; exact le_trans (le_of_lt h2) (le_max_right _ _)
    · rw [hW.sep_i i j (by omega) hj]
      have ⟨h1, h2⟩ := w_pair_range j hj
      rw [abs_of_nonneg h1]; exact le_trans (le_of_lt h2) (le_max_right _ _)
  have hrev_bdd : TableBounded (tableRev W) := by
    obtain ⟨B, hB⟩ := hW_bdd; exact ⟨B, fun a b ha hb => hB b a hb ha⟩
  have hZ_tails : (∀ i j, 2 * r + 1 < i → 1 ≤ j → Z i j = z_pair j) ∧
      (∀ i j, 1 ≤ i → r < j → Z i j = z_pair i + (1 / 2 : ℝ) ^ (j - r) * (Z i r - z_pair i)) := by
    have htail := lemma_triple_tail_identity hW.hr w_pair_bounded hw_one hs_one hrev_bdd 0 0
      (fun a b ha hb => by simp [tableRev, hW.sep_j b a hb ha])
      (fun a b ha hb => by simp [tableRev, hW.sep_i b a hb ha])
    constructor
    · intro i j hi hj
      change KTriple (tableRev W) j i = z_pair j
      rw [htail.2 j i hj hi, K2_w_pair_eq_z_pair j hj]
    · intro i j hi hj
      change KTriple (tableRev W) j i =
        z_pair i + (1 / 2 : ℝ) ^ (j - r) * (KTriple (tableRev W) r i - z_pair i)
      rw [htail.1 j i hj hi, K2_w_pair_eq_z_pair i hi]
  -- Step 2: Finite supremum `B_* = max 28 (sup Z)` and `Δ = sup |Z - Z_hat|`
  have ⟨hZ_hat_range, hZ_hat_close⟩ := Z_hat_bounds_all cert
  have ⟨hZ_hat_i, hZ_hat_j⟩ := Z_hat_tail_formulas cert
  let R := max (2 * r + 1) 61
  let M := max r 30
  have hZ_eq_hat_i : ∀ i j, R < i → 1 ≤ j → Z i j = Z_hat i j := by
    intro i j hi hj
    rw [hZ_tails.1 i j (by omega) hj]
    exact (hZ_hat_i i j (by omega) hj).symm
  -- Bound `Z i j` by `B_* := max 28 (max_{1 ≤ i ≤ R, 1 ≤ j ≤ M} Z i j)`!
  let Z_sqMax := (Finset.Icc 1 R ×ˢ Finset.Icc 1 M).sup'
    ⟨(1, 1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
      Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
    (fun p => Z p.1 p.2)
  let B_star := max 28 Z_sqMax
  have hB_ge28 : 28 ≤ B_star := le_max_left _ _
  have hZ_le_B : ∀ i j, 1 ≤ i → 1 ≤ j → Z i j ≤ B_star := by
    intro i j hi hj
    by_cases hiR : i ≤ R
    · by_cases hjM : j ≤ M
      · have hmem : (i, j) ∈ Finset.Icc 1 R ×ˢ Finset.Icc 1 M :=
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi, hiR⟩, Finset.mem_Icc.mpr ⟨hj, hjM⟩⟩
        exact le_trans (Finset.le_sup' (fun p : ℕ × ℕ => Z p.1 p.2) hmem) (le_max_right _ _)
      · rw [hZ_tails.2 i j hi (by omega)]
        have hmemr : (i, r) ∈ Finset.Icc 1 R ×ˢ Finset.Icc 1 M :=
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi, hiR⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have hZr : Z i r ≤ B_star :=
          le_trans (Finset.le_sup' (fun p : ℕ × ℕ => Z p.1 p.2) hmemr) (le_max_right _ _)
        have hzi : z_pair i ≤ B_star := by linarith [(z_pair_range i hi).2]
        have hpow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j - r) := by positivity
        have hpow1 : (1 / 2 : ℝ) ^ (j - r) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
    · rw [hZ_tails.1 i j (by omega) hj]
      linarith [(z_pair_range j hj).2]
  have hW_le_8B : ∀ i j, 1 ≤ i → 1 ≤ j → W i j ≤ 8 * B_star := by
    intro i j hi hj
    have hdiag := KTriple_ge_eighth_diag hrev_bdd (fun a b ha hb => hW.nonneg b a hb ha) hj hi
    have hle := hZ_le_B i j hi hj
    change (1 / 8 : ℝ) * W i j ≤ Z i j at hdiag
    linarith
  -- Step 3: Show `V = log2 Z - log2 Z_hat` is absolutely summable on `ℕ²`!
  -- Because `V i j = 0` for `i > R`, and for `1 ≤ i ≤ R` and `j > M`, `|Z i j - Z_hat i j| ≤ C * 2^{-j}` and `inf Z > 0`!
  have hZ_inf_pos : ∃ c0 : ℝ, 0 < c0 ∧ ∀ i j, 1 ≤ i → 1 ≤ j → c0 ≤ Z i j := by
    let Z_sqMin := (Finset.Icc 1 R ×ˢ Finset.Icc 1 M).inf'
      ⟨(1, 1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
        Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
      (fun p => Z p.1 p.2)
    have hmin_pos : 0 < Z_sqMin := by
      refine Finset.lt_inf'_iff _ |>.mpr ?_
      rintro ⟨i, j⟩ hij
      have ⟨hi, hj⟩ := Finset.mem_product.mp hij
      exact hW.Z_pos i j (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1
    refine ⟨min 0.89 Z_sqMin, lt_min (by norm_num) hmin_pos, fun i j hi hj => ?_⟩
    by_cases hiR : i ≤ R
    · by_cases hjM : j ≤ M
      · have hmem : (i, j) ∈ Finset.Icc 1 R ×ˢ Finset.Icc 1 M :=
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi, hiR⟩, Finset.mem_Icc.mpr ⟨hj, hjM⟩⟩
        exact le_trans (min_le_right _ _) (Finset.inf'_le (fun p : ℕ × ℕ => Z p.1 p.2) hmem)
      · rw [hZ_tails.2 i j hi (by omega)]
        have hmemr : (i, r) ∈ Finset.Icc 1 R ×ˢ Finset.Icc 1 M :=
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi, hiR⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have hZr : min 0.89 Z_sqMin ≤ Z i r := le_trans (min_le_right _ _)
          (Finset.inf'_le (fun p : ℕ × ℕ => Z p.1 p.2) hmemr)
        have hzi : min 0.89 Z_sqMin ≤ z_pair i := le_trans (min_le_left _ _) (le_of_lt (z_pair_range i hi).1)
        have hpow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j - r) := by positivity
        have hpow1 : (1 / 2 : ℝ) ^ (j - r) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
    · rw [hZ_tails.1 i j (by omega) hj]
      exact le_trans (min_le_left _ _) (le_of_lt (z_pair_range j hj).1)
  have hV_summable : TableAbsSummable (fun i j => log2 (Z i j) - log2 (Z_hat i j)) := by
    obtain ⟨c0, hc0_pos, hc0_le⟩ := hZ_inf_pos
    let c1 := min c0 0.45
    have hc1_pos : 0 < c1 := lt_min hc0_pos (by norm_num)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    -- `|log2 x - log2 y| ≤ (1 / (c1 * log 2)) * |x - y|` for `x, y ≥ c1`
    have hlip : ∀ x y : ℝ, c1 ≤ x → c1 ≤ y → |log2 x - log2 y| ≤ (1 / (c1 * Real.log 2)) * |x - y| := by
      intro x y hx hy
      have hord : ∀ a b : ℝ, c1 ≤ a → a ≤ b → log2 b - log2 a ≤ (1 / (c1 * Real.log 2)) * (b - a) := by
        intro a b ha hab
        have h1 : Real.log b - Real.log a ≤ (b - a) / a := by
          rw [← Real.log_div (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
          have hle := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < b) (by linarith : 0 < a))
          have hdiv : b / a - 1 = (b - a) / a := by field_simp [ne_of_gt (by linarith : 0 < a)]
          rw [← hdiv]; exact hle
        have h2 : (b - a) / a ≤ (b - a) / c1 := div_le_div_of_nonneg_left (by linarith) hc1_pos ha
        unfold log2; rw [← sub_div]
        calc (Real.log b - Real.log a) / Real.log 2 ≤ ((b - a) / c1) / Real.log 2 :=
              div_le_div_of_nonneg_right (le_trans h1 h2) (le_of_lt hlog2_pos)
          _ = (1 / (c1 * Real.log 2)) * (b - a) := by ring
      rcases le_total x y with hxy | hyx
      · have hnn : 0 ≤ log2 y - log2 x := by
          unfold log2; rw [← sub_div]
          exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hxy)) (le_of_lt hlog2_pos)
        rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact hord x y hx hxy
      · have hnn : 0 ≤ log2 x - log2 y := by
          unfold log2; rw [← sub_div]
          exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hyx)) (le_of_lt hlog2_pos)
        rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hyx)]
        exact hord y x hy hyx
    -- Only rows `1 ≤ i ≤ R` are nonzero, and in each row `j > M` decays as `2^{-j}`!
    rw [TableAbsSummable, summable_prod_of_nonneg (fun p => by split_ifs; exact abs_nonneg _; exact le_rfl)]
    have hrow : ∀ i : ℕ, Summable (fun j : ℕ => if 1 ≤ i ∧ 1 ≤ j then |log2 (Z i j) - log2 (Z_hat i j)| else 0) := by
      intro i
      by_cases hi : 1 ≤ i ∧ i ≤ R
      · rw [← summable_nat_add_iff (M + 1)]
        have hgeom : Summable (fun d : ℕ => ((1 / (c1 * Real.log 2)) * (2 * B_star)) * (1 / 2 : ℝ) ^ d) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        refine Summable.of_nonneg_of_le (fun d => by split_ifs; exact abs_nonneg _; exact le_rfl)
          (fun d => ?_) hgeom
        rw [if_pos ⟨hi.1, by omega⟩]
        have h1 := hlip (Z i (d + (M + 1))) (Z_hat i (d + (M + 1)))
          (le_trans (min_le_left _ _) (hc0_le i _ hi.1 (by omega)))
          (le_trans (min_le_right _ _) (le_of_lt (hZ_hat_range i _ hi.1 (by omega)).1))
        have hZ1 := hZ_tails.2 i (d + (M + 1)) hi.1 (by omega)
        have hZ2 : Z_hat i (d + (M + 1)) = z_pair i + (1 / 2 : ℝ) ^ (d + (M + 1) - 30) * (Z_hat i 30 - z_pair i) :=
          hZ_hat_j i (d + (M + 1)) hi.1 (by omega)
        rw [hZ1, hZ2] at h1
        have hrew : z_pair i + (1 / 2 : ℝ) ^ (d + (M + 1) - r) * (Z i r - z_pair i) -
            (z_pair i + (1 / 2 : ℝ) ^ (d + (M + 1) - 30) * (Z_hat i 30 - z_pair i)) =
            (1 / 2 : ℝ) ^ (d + (M + 1) - r) * (Z i r - z_pair i) -
            (1 / 2 : ℝ) ^ (d + (M + 1) - 30) * (Z_hat i 30 - z_pair i) := by ring
        rw [hrew] at h1
        have hpow1 : (1 / 2 : ℝ) ^ (d + (M + 1) - r) ≤ (1 / 2 : ℝ) ^ d :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hpow2 : (1 / 2 : ℝ) ^ (d + (M + 1) - 30) ≤ (1 / 2 : ℝ) ^ d :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hb1 : |Z i r - z_pair i| ≤ B_star := by
          rw [abs_le]; constructor <;> linarith [hW.Z_pos i r hi.1 (by omega), hZ_le_B i r hi.1 (by omega),
            (z_pair_range i hi.1).1, (z_pair_range i hi.1).2]
        have hb2 : |Z_hat i 30 - z_pair i| ≤ B_star := by
          rw [abs_le]; constructor <;> linarith [(hZ_hat_range i 30 hi.1 (by omega)).1,
            (hZ_hat_range i 30 hi.1 (by omega)).2, (z_pair_range i hi.1).1, (z_pair_range i hi.1).2]
        have htri : |(1 / 2 : ℝ) ^ (d + (M + 1) - r) * (Z i r - z_pair i) -
            (1 / 2 : ℝ) ^ (d + (M + 1) - 30) * (Z_hat i 30 - z_pair i)| ≤
            2 * B_star * (1 / 2 : ℝ) ^ d := by
          calc _ ≤ |(1 / 2 : ℝ) ^ (d + (M + 1) - r) * (Z i r - z_pair i)| +
                |(1 / 2 : ℝ) ^ (d + (M + 1) - 30) * (Z_hat i 30 - z_pair i)| := abs_sub _ _
            _ = (1 / 2 : ℝ) ^ (d + (M + 1) - r) * |Z i r - z_pair i| +
                (1 / 2 : ℝ) ^ (d + (M + 1) - 30) * |Z_hat i 30 - z_pair i| := by
                rw [abs_mul, abs_mul,
                    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d + (M + 1) - r)),
                    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d + (M + 1) - 30))]
            _ ≤ (1 / 2 : ℝ) ^ d * B_star + (1 / 2 : ℝ) ^ d * B_star := by
                have := mul_le_mul hpow1 hb1 (abs_nonneg _) (by positivity)
                have := mul_le_mul hpow2 hb2 (abs_nonneg _) (by positivity)
                linarith
            _ = 2 * B_star * (1 / 2 : ℝ) ^ d := by ring
        have h1' : |log2 (Z i (d + (M + 1))) - log2 (Z_hat i (d + (M + 1)))| ≤
            (1 / (c1 * Real.log 2)) * (2 * B_star * (1 / 2 : ℝ) ^ d) := by
          rw [hZ1, hZ2]
          exact le_trans h1 (mul_le_mul_of_nonneg_left htri (by positivity))
        calc |log2 (Z i (d + (M + 1))) - log2 (Z_hat i (d + (M + 1)))|
            ≤ (1 / (c1 * Real.log 2)) * (2 * B_star * (1 / 2 : ℝ) ^ d) := h1'
          _ = ((1 / (c1 * Real.log 2)) * (2 * B_star)) * (1 / 2 : ℝ) ^ d := by ring
      · convert summable_zero using 1; funext j
        by_cases h1 : 1 ≤ i ∧ 1 ≤ j
        · rw [if_pos h1, hZ_eq_hat_i i j (by omega) h1.2, sub_self, abs_zero]
        · rw [if_neg h1]
    refine ⟨hrow, summable_of_ne_finset_zero (s := Finset.Icc 1 R) fun i hi => ?_⟩
    have hnot : ¬ (1 ≤ i ∧ i ≤ R) := by simpa only [Finset.mem_Icc] using hi
    rw [show (fun j : ℕ => if 1 ≤ i ∧ 1 ≤ j then |log2 (Z i j) - log2 (Z_hat i j)| else 0) = fun _ => 0 by
      funext j
      by_cases h1 : 1 ≤ i ∧ 1 ≤ j
      · rw [if_pos h1, hZ_eq_hat_i i j (by omega) h1.2, sub_self, abs_zero]
      · rw [if_neg h1]]
    exact tsum_zero
  -- Step 4: Apply `KTriple_adjoint` to `U = W - W_hat` and `V = log2 Z - log2 Z_hat`!
  have hU_bdd : TableBounded (fun i j => W i j - cert.W_hat i j) := by
    obtain ⟨B1, h1⟩ := hW_bdd; obtain ⟨B2, h2⟩ := W_hat_bounded cert
    exact ⟨B1 + B2, fun i j hi hj => le_trans (abs_sub _ _) (add_le_add (h1 i j hi hj) (h2 i j hi hj))⟩
  have ⟨hs_L, hs_R, hadj⟩ := KTriple_adjoint hU_bdd hV_summable
  -- Identify `KTripleT (W - W_hat) = Z - Z_hat` and `KTriple (log2 Z - log2 Z_hat) = Λ - Λ_hat`!
  have hKT_sub : ∀ i j, 1 ≤ i → 1 ≤ j → KTripleT (fun a b => W a b - cert.W_hat a b) i j = Z i j - Z_hat i j := by
    intro i j hi hj
    have h1 : tableRev (fun a b => W a b - cert.W_hat a b) =
        fun a b => tableRev W a b + (-1 : ℝ) * tableRev cert.W_hat a b := by
      funext a b; unfold tableRev; ring
    have hrev_hat : TableBounded (fun a b => (-1 : ℝ) * tableRev cert.W_hat a b) := by
      obtain ⟨B2, h2⟩ := W_hat_bounded cert
      exact ⟨B2, fun a b ha hb => by simpa [tableRev] using h2 b a hb ha⟩
    change KTriple (tableRev (fun a b => W a b - cert.W_hat a b)) j i =
      KTriple (tableRev W) j i - KTriple (tableRev cert.W_hat) j i
    rw [h1, KTriple_add hrev_bdd hrev_hat, KTriple_smul (-1)]; ring
  have hK_sub : ∀ i j, 1 ≤ i → 1 ≤ j →
      KTriple (fun a b => log2 (Z a b) - log2 (Z_hat a b)) i j =
        tripleLambda Z i j - tripleLambda Z_hat i j := by
    intro i j hi hj
    obtain ⟨c0, hc0_pos, hc0_le⟩ := hZ_inf_pos
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogZ_bdd : TableBounded (fun a b => log2 (Z a b)) := by
      refine ⟨max (|log2 c0|) (|log2 B_star|), fun a b ha hb => ?_⟩
      have hlo : log2 c0 ≤ log2 (Z a b) :=
        div_le_div_of_nonneg_right (Real.log_le_log hc0_pos (hc0_le a b ha hb)) (le_of_lt hlog2_pos)
      have hhi : log2 (Z a b) ≤ log2 B_star :=
        div_le_div_of_nonneg_right (Real.log_le_log (hW.Z_pos a b ha hb) (hZ_le_B a b ha hb)) (le_of_lt hlog2_pos)
      rw [abs_le]; constructor
      · linarith [neg_abs_le (log2 c0), le_max_left (|log2 c0|) (|log2 B_star|)]
      · linarith [le_abs_self (log2 B_star), le_max_right (|log2 c0|) (|log2 B_star|)]
    have hlogZh_bdd : TableBounded (fun a b => (-1 : ℝ) * log2 (Z_hat a b)) := by
      refine ⟨5, fun a b ha hb => ?_⟩
      simp only [neg_mul, one_mul, abs_neg]
      have ⟨h1, h2⟩ := hZ_hat_range a b ha hb
      unfold log2; rw [abs_le]
      constructor
      · rw [le_div_iff₀ hlog2_pos]
        have := Real.log_lt_log (by positivity) (show (1 / 2 : ℝ) ^ 5 < Z_hat a b by linarith [show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num])
        rw [Real.log_pow, one_div, Real.log_inv] at this; push_cast at this; linarith
      · rw [div_le_iff₀ hlog2_pos]
        have := Real.log_lt_log (by linarith) (show Z_hat a b < (2 : ℝ) ^ 5 by linarith [show (2 : ℝ) ^ 5 = 32 by norm_num])
        rw [Real.log_pow] at this; push_cast at this; linarith
    have h1 : (fun a b => log2 (Z a b) - log2 (Z_hat a b)) =
        fun a b => log2 (Z a b) + (-1 : ℝ) * log2 (Z_hat a b) := by funext a b; ring
    rw [h1, KTriple_add hlogZ_bdd hlogZh_bdd, KTriple_smul (-1)]
    unfold tripleLambda; ring
  -- Termwise bounds on LHS and RHS:
  have hLHS_nn : ∀ p : ℕ × ℕ, 0 ≤ (if 1 ≤ p.1 ∧ 1 ≤ p.2 then KTripleT (fun a b => W a b - cert.W_hat a b) p.1 p.2 *
      (log2 (Z p.1 p.2) - log2 (Z_hat p.1 p.2)) else 0) := by
    intro ⟨i, j⟩
    by_cases h : 1 ≤ i ∧ 1 ≤ j
    · rw [if_pos h, hKT_sub i j h.1 h.2]
      have hsq := mul_log2_sub_ge_sq_div (hW.Z_pos i j h.1 h.2)
        (show 0 < Z_hat i j by linarith [(hZ_hat_range i j h.1 h.2).1]) (hZ_le_B i j h.1 h.2)
        (show Z_hat i j ≤ B_star by linarith [(hZ_hat_range i j h.1 h.2).2])
      exact le_trans (by positivity) hsq
    · rw [if_neg h]
  have hRHS_le : ∀ p : ℕ × ℕ,
      (if 1 ≤ p.1 ∧ 1 ≤ p.2 then (W p.1 p.2 - cert.W_hat p.1 p.2) *
        KTriple (fun a b => log2 (Z a b) - log2 (Z_hat a b)) p.1 p.2 else 0) ≤
      (8 * B_star + 28) * (if 1 ≤ p.1 ∧ 1 ≤ p.2 then
        witnessResidual cert.W_hat (tripleLambda Z_hat) p.1 p.2 else 0) := by
    intro ⟨i, j⟩
    by_cases h : 1 ≤ i ∧ 1 ≤ j
    · rw [if_pos h, if_pos h, hK_sub i j h.1 h.2]
      have hW_nn := hW.nonneg i j h.1 h.2
      have hW_ub := hW_le_8B i j h.1 h.2
      have hL_nn := hW.L_nonneg i j h.1 h.2
      have hcomp := hW.comp i j h.1 h.2
      have ⟨hWh_nn, hWh_ub⟩ := W_hat_range_all cert i j h.1 h.2
      have hexp : (W i j - cert.W_hat i j) * (tripleLambda Z i j - tripleLambda Z_hat i j) =
          W i j * tripleLambda Z i j - W i j * tripleLambda Z_hat i j -
          cert.W_hat i j * tripleLambda Z i j + cert.W_hat i j * tripleLambda Z_hat i j := by ring
      rw [hexp, hcomp, zero_sub]
      have hdrop : 0 ≤ cert.W_hat i j * tripleLambda Z i j := mul_nonneg hWh_nn hL_nn
      unfold witnessResidual
      by_cases hpos : 0 < cert.W_hat i j
      · rw [if_pos hpos]
        have h1 : (cert.W_hat i j - W i j) * tripleLambda Z_hat i j ≤
            |cert.W_hat i j - W i j| * |tripleLambda Z_hat i j| := le_trans (le_abs_self _) (by rw [abs_mul])
        have h2 : |cert.W_hat i j - W i j| ≤ 8 * B_star + 28 := by
          rw [abs_le]; constructor <;> linarith
        have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (tripleLambda Z_hat i j))
        linarith
      · rw [if_neg hpos]
        have hWh0 : cert.W_hat i j = 0 := le_antisymm (not_lt.mp hpos) hWh_nn
        have hrew0 : -(W i j * tripleLambda Z_hat i j) - cert.W_hat i j * tripleLambda Z i j +
            cert.W_hat i j * tripleLambda Z_hat i j = W i j * (-tripleLambda Z_hat i j) := by
          rw [hWh0]; ring
        rw [hrew0]
        have h1 : -tripleLambda Z_hat i j ≤ max (-tripleLambda Z_hat i j) 0 := le_max_left _ _
        have h2 : 0 ≤ max (-tripleLambda Z_hat i j) 0 := le_max_right _ _
        nlinarith
    · rw [if_neg h, if_neg h, mul_zero]
  -- Combine with `prop_witness_residual_sum`: for every `i, j ≥ 1`,
  -- `(Z i j - Z_hat i j)^2 / B_star < 9 * B_star * 4 * 10^{-14} = 36 * 10^{-14} * B_star`,
  -- so `|Z i j - Z_hat i j| < 6 * 10^{-7} * B_star`!
  have ⟨hs_res, hres_lt⟩ := prop_witness_residual_sum cert
  have hpt_B : ∀ i j, 1 ≤ i → 1 ≤ j → |Z i j - Z_hat i j| < 6 * (10 : ℝ) ^ (-7 : ℤ) * B_star := by
    intro i j hi hj
    have h1 := hs_L.le_tsum (i, j) (fun p _ => hLHS_nn p)
    rw [if_pos ⟨hi, hj⟩, hKT_sub i j hi hj] at h1
    have hsq := mul_log2_sub_ge_sq_div (hW.Z_pos i j hi hj)
      (show 0 < Z_hat i j by linarith [(hZ_hat_range i j hi hj).1]) (hZ_le_B i j hi hj)
      (show Z_hat i j ≤ B_star by linarith [(hZ_hat_range i j hi hj).2])
    have h2 : (∑' p : ℕ × ℕ, if 1 ≤ p.1 ∧ 1 ≤ p.2 then (W p.1 p.2 - cert.W_hat p.1 p.2) *
        KTriple (fun a b => log2 (Z a b) - log2 (Z_hat a b)) p.1 p.2 else 0) ≤
        (8 * B_star + 28) * ∑' p : ℕ × ℕ, (if 1 ≤ p.1 ∧ 1 ≤ p.2 then
          witnessResidual cert.W_hat (tripleLambda Z_hat) p.1 p.2 else 0) := by
      rw [← tsum_mul_left]
      exact hs_R.tsum_le_tsum hRHS_le (hs_res.mul_left _)
    have h3 : (Z i j - Z_hat i j) ^ 2 / B_star < 36 * (10 : ℝ) ^ (-14 : ℤ) * B_star := by
      have h8B : 8 * B_star + 28 ≤ 9 * B_star := by linarith
      have hres_nn : 0 ≤ ∑' p : ℕ × ℕ, (if 1 ≤ p.1 ∧ 1 ≤ p.2 then
          witnessResidual cert.W_hat (tripleLambda Z_hat) p.1 p.2 else 0) :=
        tsum_nonneg fun p => by
          split_ifs
          · unfold witnessResidual; split_ifs; exact abs_nonneg _; exact le_max_right _ _
          · exact le_rfl
      have h4 : (8 * B_star + 28) * ∑' p : ℕ × ℕ, (if 1 ≤ p.1 ∧ 1 ≤ p.2 then
            witnessResidual cert.W_hat (tripleLambda Z_hat) p.1 p.2 else 0) <
          (9 * B_star) * (4 * (10 : ℝ) ^ (-14 : ℤ)) := by
        have hA : (8 * B_star + 28) * _ ≤ (9 * B_star) * _ := mul_le_mul_of_nonneg_right h8B hres_nn
        have hB : (9 * B_star) * _ < (9 * B_star) * (4 * (10 : ℝ) ^ (-14 : ℤ)) :=
          mul_lt_mul_of_pos_left hres_lt (by linarith)
        linarith
      have htrans : (Z i j - Z_hat i j) ^ 2 / B_star ≤
          (8 * B_star + 28) * ∑' p : ℕ × ℕ, (if 1 ≤ p.1 ∧ 1 ≤ p.2 then
            witnessResidual cert.W_hat (tripleLambda Z_hat) p.1 p.2 else 0) :=
        le_trans hsq (le_trans h1 (hadj ▸ h2))
      have h4' : (8 * B_star + 28) * ∑' p : ℕ × ℕ, (if 1 ≤ p.1 ∧ 1 ≤ p.2 then
            witnessResidual cert.W_hat (tripleLambda Z_hat) p.1 p.2 else 0) <
          36 * (10 : ℝ) ^ (-14 : ℤ) * B_star := by
        calc _ < (9 * B_star) * (4 * (10 : ℝ) ^ (-14 : ℤ)) := h4
          _ = 36 * (10 : ℝ) ^ (-14 : ℤ) * B_star := by ring
      exact lt_of_le_of_lt htrans h4'
    have hsq_lt : (Z i j - Z_hat i j) ^ 2 < (6 * (10 : ℝ) ^ (-7 : ℤ) * B_star) ^ 2 := by
      have hBpos : 0 < B_star := by linarith
      have hmul := (div_lt_iff₀ hBpos).mp h3
      have hrhs : 36 * (10 : ℝ) ^ (-14 : ℤ) * B_star * B_star = (6 * (10 : ℝ) ^ (-7 : ℤ) * B_star) ^ 2 := by
        norm_num; ring
      linarith
    have habs_sq : |Z i j - Z_hat i j| ^ 2 = (Z i j - Z_hat i j) ^ 2 := sq_abs _
    rw [← habs_sq] at hsq_lt
    nlinarith [abs_nonneg (Z i j - Z_hat i j), show (0 : ℝ) < 6 * (10 : ℝ) ^ (-7 : ℤ) * B_star by positivity]
  -- Bootstrap `B_star ≤ 28 + 6 * 10^{-7} * B_star` ⇒ `B_star < 29` ⇒ `|Z - Z_hat| < 10^{-4}`!
  have hB_ub : B_star ≤ 28 + 6 * (10 : ℝ) ^ (-7 : ℤ) * B_star := by
    unfold B_star
    apply max_le
    · linarith [show (0 : ℝ) ≤ 6 * (10 : ℝ) ^ (-7 : ℤ) * B_star by positivity]
    · refine Finset.sup'_le _ _ ?_
      rintro ⟨i, j⟩ hij
      have ⟨hi, hj⟩ := Finset.mem_product.mp hij
      have hi1 := (Finset.mem_Icc.mp hi).1
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hdiff := (abs_lt.mp (hpt_B i j hi1 hj1)).2
      have hZh := (hZ_hat_range i j hi1 hj1).2
      linarith
  have hDelta : ∀ i j, 1 ≤ i → 1 ≤ j → |Z i j - Z_hat i j| < (10 : ℝ) ^ (-4 : ℤ) := by
    intro i j hi hj
    have hB29 : B_star < 29 := by
      have h1 : (1 - 6 * (10 : ℝ) ^ (-7 : ℤ)) * B_star ≤ 28 := by linarith
      norm_num at h1 ⊢; linarith
    have h1 := hpt_B i j hi hj
    norm_num at h1 ⊢; linarith
  -- Deduce `eq:comp_Z` and `eq:comp_W`!
  have hcomp_Z1 : ∀ i j, 5 ≤ i → 1 ≤ j → |Z i j - z_pair j| < 0.08 := by
    intro i j hi hj
    have h1 := hDelta i j (by omega) hj
    have h2 := hZ_hat_close i j hi hj
    have htri : |Z i j - z_pair j| ≤ |Z i j - Z_hat i j| + |Z_hat i j - z_pair j| := by
      have : Z i j - z_pair j = (Z i j - Z_hat i j) + (Z_hat i j - z_pair j) := by ring
      rw [this]; exact abs_add_le _ _
    norm_num at h1 ⊢; linarith
  have hcomp_Z71 : z_pair 1 + 0.006 < Z 7 1 := by
    have h1 := (abs_lt.mp (hDelta 7 1 (by omega) le_rfl)).1
    have h2 := cert.Z_7_1_gap
    norm_num at h1 ⊢; linarith
  -- `W_{i, 2} = W_{i, 3} = 0` for `i ≥ 5`:
  have hcomp_W0 : ∀ i, 5 ≤ i → W i 2 = 0 ∧ W i 3 = 0 := by
    intro i hi
    -- `|Λ i j - Λ_hat i j| ≤ 4 * 10^{-4}` because `Z, Z_hat > 0.44` and `K` is stochastic!
    have hL_diff : ∀ a b, 1 ≤ a → 1 ≤ b → |tripleLambda Z a b - tripleLambda Z_hat a b| ≤ 4 * (10 : ℝ) ^ (-4 : ℤ) := by
      intro a b ha hb
      have hlog_pt : ∀ x y, 1 ≤ x → 1 ≤ y → |log2 (Z x y) - log2 (Z_hat x y)| ≤ 4 * (10 : ℝ) ^ (-4 : ℤ) := by
        intro x y hx hy
        have hZh := (hZ_hat_range x y hx hy).1
        have hd := hDelta x y hx hy
        have hZx : 0.44 ≤ Z x y := by
          have := (abs_lt.mp hd).1; norm_num at this; linarith
        have hlip := abs_log2_sub_le_four_mul hZx (show 0.44 ≤ Z_hat x y by linarith)
        linarith
      have hsub : tripleLambda Z a b - tripleLambda Z_hat a b =
          KTriple (fun x y => log2 (Z x y) - log2 (Z_hat x y)) a b := by
        rw [hK_sub a b ha hb]
      rw [hsub]
      have htb : TableBounded (fun x y => log2 (Z x y) - log2 (Z_hat x y)) := ⟨4 * (10 : ℝ) ^ (-4 : ℤ), hlog_pt⟩
      have hhi := KTriple_mono htb ⟨4 * (10 : ℝ) ^ (-4 : ℤ), fun _ _ _ _ => by rw [abs_of_nonneg (by positivity)]⟩
        (fun x y hx hy => (abs_le.mp (hlog_pt x y hx hy)).2) ha hb
      have hlo := KTriple_mono ⟨4 * (10 : ℝ) ^ (-4 : ℤ), fun _ _ _ _ => by rw [abs_neg, abs_of_nonneg (by positivity)]⟩ htb
        (fun x y hx hy => (abs_le.mp (hlog_pt x y hx hy)).1) ha hb
      rw [KTriple_const (4 * (10 : ℝ) ^ (-4 : ℤ)) ha hb] at hhi
      rw [KTriple_const (-(4 * (10 : ℝ) ^ (-4 : ℤ))) ha hb] at hlo
      exact abs_le.mpr ⟨hlo, hhi⟩
    have ⟨hL2, hL3⟩ := L_hat_pos_all cert i hi
    have hd2 := (abs_le.mp (hL_diff i 2 (by omega) (by omega))).1
    have hd3 := (abs_le.mp (hL_diff i 3 (by omega) (by omega))).1
    have hL2_pos : 0 < tripleLambda Z i 2 := by norm_num at hd2; linarith
    have hL3_pos : 0 < tripleLambda Z i 3 := by norm_num at hd3; linarith
    have hc2 := hW.comp i 2 (by omega) (by omega)
    have hc3 := hW.comp i 3 (by omega) (by omega)
    exact ⟨(mul_eq_zero.mp hc2).resolve_right (ne_of_gt hL2_pos),
           (mul_eq_zero.mp hc3).resolve_right (ne_of_gt hL3_pos)⟩
  -- `W_{i, j} > 0` for `i ≥ 5, j ≥ 4` via Lemma 9 (`lemma_local_inverse`)!
  have hcomp_Wpos : ∀ i j, 5 ≤ i → 4 ≤ j → 0 < W i j := by
    intro i j hi hj
    obtain ⟨E, hE⟩ := lemma_local_inverse hW_bdd
    obtain ⟨Eh, hEh⟩ := lemma_local_inverse (W_hat_bounded cert)
    -- `|G - G_hat| ≤ 3 * 10^{-4}`, `|D - D_hat| ≤ 9 * 10^{-4}`, `|W - W_hat| ≤ 27 * 10^{-4} = 0.0027`
    have hG_diff : ∀ a b, 1 ≤ a → 1 ≤ b → |GTable Z a b - GTable Z_hat a b| ≤ 3 * (10 : ℝ) ^ (-4 : ℤ) := by
      intro a b ha hb
      unfold GTable; rw [if_neg (by omega : b ≠ 0), if_neg (by omega : b ≠ 0)]
      by_cases hb1 : b = 1
      · simp only [hb1, ↓reduceIte, sub_zero]
        have hrew : 2 * Z a 1 - 2 * Z_hat a 1 = 2 * (Z a 1 - Z_hat a 1) := by ring
        rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hpos : (0 : ℝ) < (10 : ℝ) ^ (-4 : ℤ) := by positivity
        linarith [hDelta a 1 ha le_rfl, hpos]
      · simp only [hb1, ↓reduceIte]
        have hrew : 2 * Z a b - Z a (b - 1) - (2 * Z_hat a b - Z_hat a (b - 1)) =
            2 * (Z a b - Z_hat a b) - (Z a (b - 1) - Z_hat a (b - 1)) := by ring
        rw [hrew]
        have htri := abs_sub (2 * (Z a b - Z_hat a b)) (Z a (b - 1) - Z_hat a (b - 1))
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
        linarith [hDelta a b ha hb, hDelta a (b - 1) ha (by omega)]
    have hD_diff : ∀ a b, 4 ≤ a → 2 ≤ b → |DTable W a b - DTable cert.W_hat a b| ≤ 9 * (10 : ℝ) ^ (-4 : ℤ) := by
      intro a b ha hb
      rw [(hE a (by omega)).2.1 b hb, (hEh a (by omega)).2.1 b hb]
      have hrew : 2 * GTable Z a b - GTable Z (a - 1) (b + 1) -
          (2 * GTable Z_hat a b - GTable Z_hat (a - 1) (b + 1)) =
          2 * (GTable Z a b - GTable Z_hat a b) - (GTable Z (a - 1) (b + 1) - GTable Z_hat (a - 1) (b + 1)) := by ring
      rw [hrew]
      have htri := abs_sub (2 * (GTable Z a b - GTable Z_hat a b)) (GTable Z (a - 1) (b + 1) - GTable Z_hat (a - 1) (b + 1))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
      linarith [hG_diff a b (by omega) (by omega), hG_diff (a - 1) (b + 1) (by omega) (by omega)]
    have hW_diff : |W i j - cert.W_hat i j| ≤ 27 * (10 : ℝ) ^ (-4 : ℤ) := by
      rw [(hE i (by omega)).1 j (by omega), (hEh i (by omega)).1 j (by omega)]
      have hrew : 2 * DTable W i j - DTable W (i + 1) j - (2 * DTable cert.W_hat i j - DTable cert.W_hat (i + 1) j) =
          2 * (DTable W i j - DTable cert.W_hat i j) - (DTable W (i + 1) j - DTable cert.W_hat (i + 1) j) := by ring
      rw [hrew]
      have htri := abs_sub (2 * (DTable W i j - DTable cert.W_hat i j)) (DTable W (i + 1) j - DTable cert.W_hat (i + 1) j)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
      linarith [hD_diff i j (by omega) (by omega), hD_diff (i + 1) j (by omega) (by omega)]
    have hWh := W_hat_pos_all cert i j hi hj
    have hd := (abs_le.mp hW_diff).1
    norm_num at hd; linarith
  exact ⟨hDelta, hcomp_Z1, hcomp_Z71, hcomp_W0, hcomp_Wpos⟩

/-! ### 3. Backward Propagation Contradiction (Core of Theorem 2(a)) -/

/-- **Backward propagation contradiction (core of Theorem 2(a)):**
Given the certified finite-square witness `cert`, NO order-`r` (`r ≥ 5`) triple KKT solution exists! -/
theorem no_triple_kkt_solution (cert : WitnessFiniteSquareCert) {r : ℕ} {W : ℕ → ℕ → ℝ}
    (hW : IsTripleKKTSolution r W) : False := by
  set Z := KTripleT W
  set Λ := tripleLambda Z
  have ⟨_, hcomp_Z, hcomp_Z71, hcomp_W0, hcomp_Wpos⟩ := lemma_comparison cert hW
  -- Pair reference tables `g0 = A2 (log2 z_pair)`, `u0 = K2 (log2 z_pair)`
  let g0 : ℕ → ℝ := A2 (fun j => log2 (z_pair j))
  let u0 : ℕ → ℝ := K2 (fun j => log2 (z_pair j))
  let g : ℕ → ℕ → ℝ := gTriple (fun a b => log2 (Z a b))
  let u : ℕ → ℕ → ℝ := uTriple (fun a b => log2 (Z a b))
  -- Step 1: `u i j = 2 Λ i j - Λ (i - 1) j + 2^{1 - j}` (`eq:u_from_Lambda`)
  have hu_from_L : ∀ i j, 2 ≤ i → 1 ≤ j →
      u i j = 2 * Λ i j - Λ (i - 1) j + (1 / 2 : ℝ) ^ (j - 1) := by
    intro i j hi hj
    obtain ⟨p, rfl⟩ : ∃ p, i = p + 2 := ⟨i - 2, by omega⟩
    have hK : KTriple (fun a b => log2 (Z a b)) (p + 2) j =
        (KTriple (fun a b => log2 (Z a b)) (p + 1) j + u (p + 2) j) / 2 := rfl
    have hcost : 2 * tripleCost (p + 2) j - tripleCost (p + 1) j = (1 / 2 : ℝ) ^ (j - 1) := by
      unfold tripleCost
      have h1 : (1 / 2 : ℝ) ^ j = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
        ring
      have h2 : p + 2 + j = (p + 1 + j) + 1 := by omega
      rw [h2, pow_succ, pow_succ, h1]; ring
    rw [show p + 2 - 1 = p + 1 by omega]
    unfold Λ tripleLambda
    linarith
  -- Step 2: For `i ≥ 6, j ≥ 4`, `u i j = u0 j`!
  have hu_ge6_ge4 : ∀ i j, 6 ≤ i → 4 ≤ j → u i j = u0 j := by
    intro i j hi hj
    have hL1 : Λ i j = 0 := (mul_eq_zero.mp (hW.comp i j (by omega) (by omega))).resolve_left
      (ne_of_gt (hcomp_Wpos i j (by omega) hj))
    have hL0 : Λ (i - 1) j = 0 := (mul_eq_zero.mp (hW.comp (i - 1) j (by omega) (by omega))).resolve_left
      (ne_of_gt (hcomp_Wpos (i - 1) j (by omega) hj))
    rw [hu_from_L i j (by omega) (by omega), hL1, hL0]
    have hm0 : pairMult z_pair j = 0 := prop_isolated_pair.2.2.2.2.2.2.1 j hj
    unfold u0; unfold pairMult at hm0; linarith
  -- Step 3: For `i > 2r + 1`, `Z i j = z_pair j`, so `g i j = g0 j` and `u i j = u0 j` for all `j ≥ 1`!
  have hr5 : 5 ≤ r := hW.hr
  have hW_bdd : TableBounded W := by
    let sqMax := (Finset.Icc 1 r ×ˢ Finset.Icc 1 r).sup'
      ⟨(1, 1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
        Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩ (fun p => |W p.1 p.2|)
    refine ⟨max sqMax 28, fun i j hi hj => ?_⟩
    by_cases hir : i ≤ r
    · by_cases hjr : j ≤ r
      · have hmem : (i, j) ∈ Finset.Icc 1 r ×ˢ Finset.Icc 1 r :=
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi, hir⟩, Finset.mem_Icc.mpr ⟨hj, hjr⟩⟩
        exact le_trans (Finset.le_sup' (fun p : ℕ × ℕ => |W p.1 p.2|) hmem) (le_max_left _ _)
      · rw [hW.sep_j i j hi (by omega)]; have ⟨h1, h2⟩ := w_pair_range i hi
        rw [abs_of_nonneg h1]; exact le_trans (le_of_lt h2) (le_max_right _ _)
    · rw [hW.sep_i i j (by omega) hj]; have ⟨h1, h2⟩ := w_pair_range j hj
      rw [abs_of_nonneg h1]; exact le_trans (le_of_lt h2) (le_max_right _ _)
  have hZ_gt : ∀ i j, 2 * r + 1 < i → 1 ≤ j → Z i j = z_pair j := by
    have hw_one : ∀ d, r < d → w_pair d = 1 := fun d hd => w_pair_values.2.2.2.2.2.2 d (by omega)
    have hs_one : ∀ d, r < d → K2 w_pair d = 1 := fun d hd => by
      rw [K2_w_pair_eq_z_pair d (by omega)]; obtain ⟨p, rfl⟩ : ∃ p, d = p + 5 := ⟨d - 5, by omega⟩; rfl
    have hrev_bdd : TableBounded (tableRev W) := by obtain ⟨B, hB⟩ := hW_bdd; exact ⟨B, fun a b ha hb => hB b a hb ha⟩
    have htail := lemma_triple_tail_identity hW.hr w_pair_bounded hw_one hs_one hrev_bdd 0 0
      (fun a b ha hb => by simp [tableRev, hW.sep_j b a hb ha])
      (fun a b ha hb => by simp [tableRev, hW.sep_i b a hb ha])
    intro i j hi hj
    change KTriple (tableRev W) j i = z_pair j
    rw [htail.2 j i hj hi, K2_w_pair_eq_z_pair j hj]
  have hg_gt : ∀ i j, 2 * r + 1 < i → 1 ≤ j → g i j = g0 j := by
    intro i j hi hj
    unfold g g0 gTriple A2
    rw [if_neg (by omega), if_neg (by omega)]
    congr 1; funext d; dsimp only; rw [hZ_gt i (j + d) hi (by omega)]
  have hu_gt : ∀ i j, 2 * r + 1 < i → 1 ≤ j → u i j = u0 j := by
    intro i j hi hj
    have hcongr : u i j = uTriple (fun _ b => log2 (z_pair b)) i j := by
      unfold u
      rw [uTriple_unroll _ i j hj, uTriple_unroll _ i j hj]
      have hge : ∀ a b, 2 * r + 1 < a → 1 ≤ b → g a b = gTriple (fun _ y => log2 (z_pair y)) a b := by
        intro a b ha hb; rw [hg_gt a b ha hb]; unfold g0 gTriple A2
        rw [if_neg (by omega : b ≠ 0), if_neg (by omega : ¬ (a = 0 ∨ b = 0))]
      congr 1
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hdj : d < j := Finset.mem_range.mp hd
        exact congrArg ((1 / 2 : ℝ) ^ (d + 1) * ·) (hge (i + d) (j - d) (by omega) (by omega))
      · exact congrArg ((1 / 2 : ℝ) ^ j * ·) (hge (i + j) 1 (by omega) le_rfl)
    rw [hcongr, uTriple_of_row_indep _ i j (by omega) hj]
  -- Helper: given `u i j = u0 j` for all `i > I` and `j ≥ 1`, deduce `Z i j = z_pair j` for all `i > I, j ≥ 1`!
  have hback_row : ∀ I : ℕ, 6 ≤ I → (∀ i j, I < i → 1 ≤ j → u i j = u0 j) →
      ∀ i j, I < i → 1 ≤ j → Z i j = z_pair j := by
    intro I hI hu_above
    -- First deduce `g i j = g0 j` for `i > I, j ≥ 2`, then `g i 1 = g0 1` by downward induction from `2r + 2`!
    have hg_ge2 : ∀ i j, I < i → 2 ≤ j → g i j = g0 j := by
      intro i j hi hj
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
      have hu1 : u i (m + 2) = (g i (m + 2) + u (i + 1) (m + 1)) / 2 := rfl
      have hu0 : u0 (m + 2) = (u0 (m + 1) + g0 (m + 2)) / 2 := rfl
      rw [hu_above i (m + 2) hi (by omega), hu_above (i + 1) (m + 1) (by omega) (by omega)] at hu1
      linarith
    have hg_1 : ∀ i, I < i → g i 1 = g0 1 := by
      -- Downward induction on `d = (2r + 2) - i`:
      have hdown : ∀ d : ℕ, ∀ i, I < i → 2 * r + 2 ≤ i + d → g i 1 = g0 1 := by
        intro d
        induction d with
        | zero => intro i _ hi; exact hg_gt i 1 (by omega) le_rfl
        | succ d ihd =>
          intro i hi hid
          have hnext : g (i + 1) 1 = g0 1 := ihd (i + 1) (by omega) (by omega)
          have hu1 : u i 1 = (g i 1 + g (i + 1) 1) / 2 := rfl
          have hu0 : u0 1 = g0 1 := rfl
          rw [hu_above i 1 hi le_rfl, hnext] at hu1
          linarith
      intro i hi; exact hdown (2 * r + 2) i hi (by omega)
    intro i j hi hj
    have hgi : ∀ k, 1 ≤ k → g i k = g0 k := fun k hk =>
      if hk1 : k = 1 then by subst hk1; exact hg_1 i hi else hg_ge2 i k hi (by omega)
    -- Invert `g i j = A2 (log2 (Z i ·)) j` via `A2_inv`!
    have hrow_bdd : ∃ B, ∀ k, |log2 (Z i k)| ≤ B := by
      refine ⟨5, fun k => ?_⟩
      by_cases hk : 1 ≤ k
      · have h1 := hcomp_Z i k (by omega) hk
        have ⟨hz1, hz2⟩ := z_pair_range k hk
        have hlo : 0.8 < Z i k := by linarith [(abs_lt.mp h1).1]
        have hhi : Z i k < 4 := by linarith [(abs_lt.mp h1).2]
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        unfold log2; rw [abs_le]
        constructor
        · rw [le_div_iff₀ hlog2]
          have := Real.log_lt_log (by positivity) (show (1 / 2 : ℝ) ^ 5 < Z i k by linarith [show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num])
          rw [Real.log_pow, one_div, Real.log_inv] at this; push_cast at this; linarith
        · rw [div_le_iff₀ hlog2]
          have := Real.log_lt_log (by linarith) (show Z i k < (2 : ℝ) ^ 5 by linarith [show (2 : ℝ) ^ 5 = 32 by norm_num])
          rw [Real.log_pow] at this; push_cast at this; linarith
      · have hk0 : k = 0 := by omega
        subst hk0; simp [Z, KTripleT, KTriple, log2]
    have hz_bdd : ∃ B, ∀ k, |log2 (z_pair k)| ≤ B := by
      refine ⟨5, fun k => ?_⟩
      by_cases hk : 1 ≤ k
      · have ⟨hz1, hz2⟩ := z_pair_range k hk
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        unfold log2; rw [abs_le]
        constructor
        · rw [le_div_iff₀ hlog2]
          have := Real.log_lt_log (by positivity) (show (1 / 2 : ℝ) ^ 5 < z_pair k by linarith [show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num])
          rw [Real.log_pow, one_div, Real.log_inv] at this; push_cast at this; linarith
        · rw [div_le_iff₀ hlog2]
          have := Real.log_lt_log (by linarith) (show z_pair k < (2 : ℝ) ^ 5 by linarith [show (2 : ℝ) ^ 5 = 32 by norm_num])
          rw [Real.log_pow] at this; push_cast at this; linarith
      · have hk0 : k = 0 := by omega
        subst hk0; simp [z_pair, log2]
    have hinv1 : 2 * g i j - g i (j + 1) = log2 (Z i j) := by
      have heq : ∀ k, 1 ≤ k → g i k = A2 (fun n => log2 (Z i n)) k := fun k hk => by
        unfold g gTriple A2; rw [if_neg (by omega), if_neg (by omega)]
      rw [heq j hj, heq (j + 1) (by omega)]
      exact A2_inv hrow_bdd hj
    have hinv0 : 2 * g0 j - g0 (j + 1) = log2 (z_pair j) := A2_inv hz_bdd hj
    rw [hgi j hj, hgi (j + 1) (by omega), hinv0] at hinv1
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hlog_eq : Real.log (Z i j) = Real.log (z_pair j) := by
      unfold log2 at hinv1; exact (div_left_inj' hlog2_ne).mp hinv1.symm
    have hz_pos : 0 < z_pair j := by linarith [(z_pair_range j hj).1]
    exact Real.log_injOn_pos (hW.Z_pos i j (by omega) hj) hz_pos hlog_eq
  -- Step 4: Downward induction from `i = 2r + 2` to `i = 7`: prove `u i j = u0 j` for ALL `i ≥ 7, j ≥ 1`!
  have hu_all_ge7 : ∀ i j, 7 ≤ i → 1 ≤ j → u i j = u0 j := by
    -- Prove by strong downward induction on `d = (2r + 2) - i`:
    have hdown : ∀ d : ℕ, ∀ I : ℕ, 7 ≤ I → 2 * r + 2 ≤ I + d → ∀ j, 1 ≤ j → u I j = u0 j := by
      intro d
      induction d with
      | zero => intro I _ hI j hj; exact hu_gt I j (by omega) hj
      | succ d ihd =>
        intro I hI hId
        have hu_above : ∀ i j, I < i → 1 ≤ j → u i j = u0 j := fun i j hi hj =>
          ihd i (by omega) (by omega) j hj
        have hZ_above : ∀ i j, I < i → 1 ≤ j → Z i j = z_pair j := hback_row I (by omega) hu_above
        -- (a) On row `I`, `u I j = u0 j` for `j ≥ 4` gives `g I j = g0 j` and `Z I j = z_pair j` for `j ≥ 4`!
        have hg_I_ge4 : ∀ j, 4 ≤ j → g I j = g0 j := by
          intro j hj
          obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
          have hu1 : u I (m + 2) = (g I (m + 2) + u (I + 1) (m + 1)) / 2 := rfl
          have hu0 : u0 (m + 2) = (u0 (m + 1) + g0 (m + 2)) / 2 := rfl
          rw [hu_ge6_ge4 I (m + 2) (by omega) hj, hu_above (I + 1) (m + 1) (by omega) (by omega)] at hu1
          linarith
        have hZ_I_4 : Z I 4 = z_pair 4 := by
          have hrow_bdd : ∃ B, ∀ k, |log2 (Z I k)| ≤ B := by
            refine ⟨5, fun k => ?_⟩
            by_cases hk : 1 ≤ k
            · have h1 := hcomp_Z I k (by omega) hk
              have ⟨hz1, hz2⟩ := z_pair_range k hk
              have hlo : 0.8 < Z I k := by linarith [(abs_lt.mp h1).1]
              have hhi : Z I k < 4 := by linarith [(abs_lt.mp h1).2]
              have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
              unfold log2; rw [abs_le]
              constructor
              · rw [le_div_iff₀ hlog2]
                have := Real.log_lt_log (by positivity) (show (1 / 2 : ℝ) ^ 5 < Z I k by linarith [show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num])
                rw [Real.log_pow, one_div, Real.log_inv] at this; push_cast at this; linarith
              · rw [div_le_iff₀ hlog2]
                have := Real.log_lt_log (by linarith) (show Z I k < (2 : ℝ) ^ 5 by linarith [show (2 : ℝ) ^ 5 = 32 by norm_num])
                rw [Real.log_pow] at this; push_cast at this; linarith
            · have hk0 : k = 0 := by omega
              subst hk0; simp [Z, KTripleT, KTriple, log2]
          have hz_bdd : ∃ B, ∀ k, |log2 (z_pair k)| ≤ B := by
            refine ⟨5, fun k => ?_⟩
            by_cases hk : 1 ≤ k
            · have ⟨hz1, hz2⟩ := z_pair_range k hk
              have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
              unfold log2; rw [abs_le]
              constructor
              · rw [le_div_iff₀ hlog2]
                have := Real.log_lt_log (by positivity) (show (1 / 2 : ℝ) ^ 5 < z_pair k by linarith [show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num])
                rw [Real.log_pow, one_div, Real.log_inv] at this; push_cast at this; linarith
              · rw [div_le_iff₀ hlog2]
                have := Real.log_lt_log (by linarith) (show z_pair k < (2 : ℝ) ^ 5 by linarith [show (2 : ℝ) ^ 5 = 32 by norm_num])
                rw [Real.log_pow] at this; push_cast at this; linarith
            · have hk0 : k = 0 := by omega
              subst hk0; simp [z_pair, log2]
          have hinv1 : 2 * g I 4 - g I 5 = log2 (Z I 4) := by
            have heq : ∀ k, 1 ≤ k → g I k = A2 (fun n => log2 (Z I n)) k := fun k hk => by
              unfold g gTriple A2; rw [if_neg (by omega), if_neg (by omega)]
            rw [heq 4 (by omega), heq 5 (by omega)]
            exact A2_inv hrow_bdd (by omega)
          have hinv0 : 2 * g0 4 - g0 5 = log2 (z_pair 4) := A2_inv hz_bdd (by omega)
          rw [hg_I_ge4 4 le_rfl, hg_I_ge4 5 (by omega), hinv0] at hinv1
          have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
          have hlog_eq : Real.log (Z I 4) = Real.log (z_pair 4) := by
            unfold log2 at hinv1; exact (div_left_inj' hlog2_ne).mp hinv1.symm
          exact Real.log_injOn_pos (hW.Z_pos I 4 (by omega) (by omega))
            (show 0 < z_pair 4 by linarith [(z_pair_range 4 (by omega)).1]) hlog_eq
        -- (b) Apply Lemma 9 (`lemma_local_inverse`) to `W` to force `Z I 3 = z_pair 3` and `Z I 2 = z_pair 2`!
        obtain ⟨E, hE⟩ := lemma_local_inverse hW_bdd
        let G0 : ℕ → ℝ := fun j => if j = 0 then 0 else 2 * z_pair j - (if j = 1 then 0 else z_pair (j - 1))
        have hG_I1 : ∀ j, 1 ≤ j → GTable Z (I + 1) j = G0 j := by
          intro j hj; unfold GTable G0
          rw [if_neg (by omega : j ≠ 0), if_neg (by omega : j ≠ 0), hZ_above (I + 1) j (by omega) hj]
          by_cases hj1 : j = 1
          · rw [if_pos hj1, if_pos hj1]
          · rw [if_neg hj1, if_neg hj1, hZ_above (I + 1) (j - 1) (by omega) (by omega)]
        have hD_zero : DTable W (I + 1) 2 = 0 ∧ DTable W (I + 1) 3 = 0 := by
          constructor
          · unfold DTable; rw [if_neg (by omega)]
            rw [show (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * W (I + 1 + k) 2) = fun _ => 0 by
              funext k; rw [(hcomp_W0 (I + 1 + k) (by omega)).1, mul_zero]]
            exact tsum_zero
          · unfold DTable; rw [if_neg (by omega)]
            rw [show (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * W (I + 1 + k) 3) = fun _ => 0 by
              funext k; rw [(hcomp_W0 (I + 1 + k) (by omega)).2, mul_zero]]
            exact tsum_zero
        have hG_I3 : GTable Z I 3 = G0 3 := by
          have h1 := (hE (I + 1) (by omega)).2.1 2 le_rfl
          simp only [Nat.add_sub_cancel] at h1
          rw [hD_zero.1, hG_I1 2 (by omega)] at h1
          have h0 : 2 * G0 2 - G0 3 = 0 := by
            have := w_pair_values.2.1; unfold w_pair at this; simp [G0]; linarith
          linarith
        have hG_I4 : GTable Z I 4 = G0 4 := by
          have h1 := (hE (I + 1) (by omega)).2.1 3 (by omega)
          simp only [Nat.add_sub_cancel] at h1
          rw [hD_zero.2, hG_I1 3 (by omega)] at h1
          have h0 : 2 * G0 3 - G0 4 = 0 := by
            have := w_pair_values.2.2.1; unfold w_pair at this; simp [G0]; linarith
          linarith
        have hZ_I3 : Z I 3 = z_pair 3 := by
          unfold GTable G0 at hG_I4; simp only [show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, ↓reduceIte] at hG_I4
          rw [hZ_I_4] at hG_I4; linarith
        have hZ_I2 : Z I 2 = z_pair 2 := by
          unfold GTable G0 at hG_I3; simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, ↓reduceIte] at hG_I3
          rw [hZ_I3] at hG_I3; linarith
        -- Therefore `Z I j = z_pair j` for all `j ≥ 2`, hence `g I j = g0 j` and `u I j = u0 j` for all `j ≥ 2`!
        have hZ_I_ge2 : ∀ j, 2 ≤ j → Z I j = z_pair j := by
          intro j hj
          by_cases hj4 : 4 ≤ j
          · -- Already have `g I k = g0 k` for `k ≥ 4`, invert as above!
            have hrow_bdd : ∃ B, ∀ k, |log2 (Z I k)| ≤ B := by
              refine ⟨5, fun k => ?_⟩
              by_cases hk : 1 ≤ k
              · have h1 := hcomp_Z I k (by omega) hk
                have ⟨hz1, hz2⟩ := z_pair_range k hk
                have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
                unfold log2; rw [abs_le]
                constructor
                · rw [le_div_iff₀ hlog2]
                  have := Real.log_lt_log (by positivity) (show (1 / 2 : ℝ) ^ 5 < Z I k by linarith [(abs_lt.mp h1).1, show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num])
                  rw [Real.log_pow, one_div, Real.log_inv] at this; push_cast at this; linarith
                · rw [div_le_iff₀ hlog2]
                  have := Real.log_lt_log (by linarith [(abs_lt.mp h1).1]) (show Z I k < (2 : ℝ) ^ 5 by linarith [(abs_lt.mp h1).2, show (2 : ℝ) ^ 5 = 32 by norm_num])
                  rw [Real.log_pow] at this; push_cast at this; linarith
              · have hk0 : k = 0 := by omega
                subst hk0; simp [Z, KTripleT, KTriple, log2]
            have hz_bdd : ∃ B, ∀ k, |log2 (z_pair k)| ≤ B := by
              refine ⟨5, fun k => ?_⟩
              by_cases hk : 1 ≤ k
              · have ⟨hz1, hz2⟩ := z_pair_range k hk
                have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
                unfold log2; rw [abs_le]
                constructor
                · rw [le_div_iff₀ hlog2]
                  have := Real.log_lt_log (by positivity) (show (1 / 2 : ℝ) ^ 5 < z_pair k by linarith [show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num])
                  rw [Real.log_pow, one_div, Real.log_inv] at this; push_cast at this; linarith
                · rw [div_le_iff₀ hlog2]
                  have := Real.log_lt_log (by linarith) (show z_pair k < (2 : ℝ) ^ 5 by linarith [show (2 : ℝ) ^ 5 = 32 by norm_num])
                  rw [Real.log_pow] at this; push_cast at this; linarith
              · have hk0 : k = 0 := by omega
                subst hk0; simp [z_pair, log2]
            have hinv1 : 2 * g I j - g I (j + 1) = log2 (Z I j) := by
              have heq : ∀ k, 1 ≤ k → g I k = A2 (fun n => log2 (Z I n)) k := fun k hk => by
                unfold g gTriple A2; rw [if_neg (by omega), if_neg (by omega)]
              rw [heq j (by omega), heq (j + 1) (by omega)]
              exact A2_inv hrow_bdd (by omega)
            have hinv0 : 2 * g0 j - g0 (j + 1) = log2 (z_pair j) := A2_inv hz_bdd (by omega)
            rw [hg_I_ge4 j hj4, hg_I_ge4 (j + 1) (by omega), hinv0] at hinv1
            have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
            have hlog_eq : Real.log (Z I j) = Real.log (z_pair j) := by
              unfold log2 at hinv1; exact (div_left_inj' hlog2_ne).mp hinv1.symm
            exact Real.log_injOn_pos (hW.Z_pos I j (by omega) (by omega))
              (show 0 < z_pair j by linarith [(z_pair_range j (by omega)).1]) hlog_eq
          · interval_cases j
            · exact hZ_I2
            · exact hZ_I3
        have hu_I_ge2 : ∀ j, 2 ≤ j → u I j = u0 j := by
          intro j hj
          have hgj : g I j = g0 j := by
            unfold g g0 gTriple A2; rw [if_neg (by omega), if_neg (by omega)]
            congr 1; funext k; dsimp only; rw [hZ_I_ge2 (j + k) (by omega)]
          obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
          change (g I (m + 2) + u (I + 1) (m + 1)) / 2 = (u0 (m + 1) + g0 (m + 2)) / 2
          rw [hgj, hu_above (I + 1) (m + 1) (by omega) (by omega)]; ring
        -- (c) Finally show `u I 1 = u0 1` by proving `W (I - 1) 1 > 0` and `W I 1 > 0`!
        let E0 : ℝ := 2 * z_pair 1
        have hE_gt : ∀ i, 2 * r + 2 < i → E i = E0 := by
          intro i hi
          have hDi1 : DTable W i 1 = w_pair 1 := by
            unfold DTable; rw [if_neg (by omega)]
            have h1 : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) * W (i + k) 1) =
                fun k => ((1 / 2 : ℝ) * w_pair 1) * (1 / 2 : ℝ) ^ k := by
              funext k; rw [hW.sep_i (i + k) 1 (by omega) le_rfl, pow_succ]; ring
            rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
          have hGi2 : GTable Z (i - 1) 2 = G0 2 := by
            unfold GTable G0
            simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
            rw [hZ_gt (i - 1) 2 (by omega) (by omega), hZ_gt (i - 1) 1 (by omega) le_rfl]
          have h1 := (hE i (by omega)).2.2.1
          rw [hDi1, hGi2] at h1
          have h0 : w_pair 1 + G0 2 = E0 := by unfold w_pair G0 E0; simp; ring
          linarith
        -- Backward substitution in `2 G i 1 = E i + E (i - 1)` forces `E i = E0` for all `i ≥ I`!
        have hE_ge_I : ∀ i, I ≤ i → E i = E0 := by
          have hdownE : ∀ k : ℕ, ∀ i, I ≤ i → 2 * r + 3 ≤ i + k → E i = E0 := by
            intro k
            induction k with
            | zero => intro i _ hi; exact hE_gt i (by omega)
            | succ k ihk =>
              intro i hi hik
              have hnext : E (i + 1) = E0 := ihk (i + 1) (by omega) (by omega)
              have hG1 : GTable Z (i + 1) 1 = E0 := by
                unfold GTable E0; simp only [one_ne_zero, ↓reduceIte, sub_zero]
                rw [hZ_above (i + 1) 1 (by omega) le_rfl]
              have h2 := (hE (i + 1) (by omega)).2.2.2
              simp only [Nat.add_sub_cancel] at h2
              rw [hG1, hnext] at h2; linarith
          intro i hi; exact hdownE (2 * r + 3) i hi (by omega)
        -- Quantitative perturbation bounds at `I - 2, I - 1, I, I + 1` (all `≥ 5` since `I ≥ 7`!):
        have hG1_diff : ∀ i, 5 ≤ i → |GTable Z i 1 - G0 1| < 0.16 := by
          intro i hi; unfold GTable G0; simp only [one_ne_zero, ↓reduceIte, sub_zero]
          have hrew : 2 * Z i 1 - 2 * z_pair 1 = 2 * (Z i 1 - z_pair 1) := by ring
          rw [hrew, abs_mul, abs_of_nonneg (by norm_num)]
          linarith [hcomp_Z i 1 hi le_rfl]
        have hG2_diff : ∀ i, 5 ≤ i → |GTable Z i 2 - G0 2| < 0.24 := by
          intro i hi; unfold GTable G0
          simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
          have hrew : 2 * Z i 2 - Z i 1 - (2 * z_pair 2 - z_pair 1) =
              2 * (Z i 2 - z_pair 2) - (Z i 1 - z_pair 1) := by ring
          rw [hrew]
          have htri := abs_sub (2 * (Z i 2 - z_pair 2)) (Z i 1 - z_pair 1)
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
          linarith [hcomp_Z i 2 hi (by omega), hcomp_Z i 1 hi le_rfl]
        have hE_Im1 : |E (I - 1) - E0| < 0.32 := by
          have h1 := (hE I (by omega)).2.2.2
          rw [hE_ge_I I le_rfl] at h1
          have hG01 : G0 1 = E0 := by unfold G0 E0; simp
          have hrew : E (I - 1) - E0 = 2 * (GTable Z I 1 - G0 1) := by linarith
          rw [hrew, abs_mul, abs_of_nonneg (by norm_num)]
          linarith [hG1_diff I (by omega)]
        have hE0_w1 : E0 - G0 2 = w_pair 1 := by unfold E0 G0 w_pair; simp; ring
        have hD_Ip1 : |DTable W (I + 1) 1 - w_pair 1| < 0.24 := by
          have h1 := (hE (I + 1) (by omega)).2.2.1
          simp only [Nat.add_sub_cancel] at h1
          rw [hE_ge_I (I + 1) (by omega)] at h1
          have hrew : DTable W (I + 1) 1 - w_pair 1 = -(GTable Z I 2 - G0 2) := by linarith
          rw [hrew, abs_neg]; exact hG2_diff I (by omega)
        have hD_I : |DTable W I 1 - w_pair 1| < 0.24 := by
          have h1 := (hE I (by omega)).2.2.1
          rw [hE_ge_I I le_rfl] at h1
          have hrew : DTable W I 1 - w_pair 1 = -(GTable Z (I - 1) 2 - G0 2) := by linarith
          rw [hrew, abs_neg]; exact hG2_diff (I - 1) (by omega)
        have hD_Im1 : |DTable W (I - 1) 1 - w_pair 1| < 0.56 := by
          have h1 := (hE (I - 1) (by omega)).2.2.1
          have hrew : DTable W (I - 1) 1 - w_pair 1 = (E (I - 1) - E0) - (GTable Z (I - 1 - 1) 2 - G0 2) := by linarith
          rw [hrew]
          have htri := abs_sub (E (I - 1) - E0) (GTable Z (I - 1 - 1) 2 - G0 2)
          linarith [hG2_diff (I - 1 - 1) (by omega)]
        have hW_I1_pos : 0 < W I 1 := by
          have h1 := (hE I (by omega)).1 1 le_rfl
          have hrew : W I 1 - w_pair 1 = 2 * (DTable W I 1 - w_pair 1) - (DTable W (I + 1) 1 - w_pair 1) := by linarith
          have htri := abs_sub (2 * (DTable W I 1 - w_pair 1)) (DTable W (I + 1) 1 - w_pair 1)
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
          have hdiff : |W I 1 - w_pair 1| < 0.72 := by rw [hrew]; linarith
          linarith [(abs_lt.mp hdiff).1, w_pair_values.1]
        have hW_Im1_pos : 0 < W (I - 1) 1 := by
          have h1 := (hE (I - 1) (by omega)).1 1 le_rfl
          have hsub : I - 1 + 1 = I := by omega
          rw [hsub] at h1
          have hrew : W (I - 1) 1 - w_pair 1 = 2 * (DTable W (I - 1) 1 - w_pair 1) - (DTable W I 1 - w_pair 1) := by linarith
          have htri := abs_sub (2 * (DTable W (I - 1) 1 - w_pair 1)) (DTable W I 1 - w_pair 1)
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
          have hdiff : |W (I - 1) 1 - w_pair 1| < 1.36 := by rw [hrew]; linarith
          linarith [(abs_lt.mp hdiff).1, w_pair_values.1]
        have hL_I1 : Λ I 1 = 0 := (mul_eq_zero.mp (hW.comp I 1 (by omega) le_rfl)).resolve_left (ne_of_gt hW_I1_pos)
        have hL_Im1 : Λ (I - 1) 1 = 0 := (mul_eq_zero.mp (hW.comp (I - 1) 1 (by omega) le_rfl)).resolve_left (ne_of_gt hW_Im1_pos)
        have hu_I1 : u I 1 = u0 1 := by
          rw [hu_from_L I 1 (by omega) le_rfl, hL_I1, hL_Im1]
          have hm1 : pairMult z_pair 1 = 0 := prop_isolated_pair.2.1
          unfold u0; unfold pairMult at hm1; simp at hm1 ⊢; linarith
        intro j hj
        by_cases hj1 : j = 1
        · subst hj1; exact hu_I1
        · exact hu_I_ge2 j (by omega)
    intro i j hi hj
    exact hdown (2 * r + 2) i hi (by omega) j hj
  -- Step 5: `hu_all_ge7` + `hback_row` at `I = 6` forces `Z 7 1 = z_pair 1`, contradicting `Z 7 1 > z_pair 1 + 0.006`!
  have hZ71 := hback_row 6 le_rfl (fun i j hi hj => hu_all_ge7 i j (by omega) hj) 7 1 (by omega) le_rfl
  linarith

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
