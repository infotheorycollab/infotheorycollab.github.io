import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Ag32EndToEnd
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# End-to-End Proposition 2 (`prop:ideal-closure`): LP Strong Duality & Binary Linear `1`/`2`-Sum Closure

Closes Handover Item #5 (Proposition 2) on top of `IdealPortBarrier` and `Ag32Branchwidth`:
1. **Finite-dimensional LP strong duality (`portClutter_lp_strong_duality`):**
   For any `PortClutter E` with at least one recovery and any `c : E → ℝ` (`c ≥ 0`), there exist
   an optimal fractional packing `x*` and an optimal fractional cover `u*` attaining
   `∑ B, x* B = ∑ j, c j * u* j = P.wStar c`, proved via compact-convex Hahn–Banach separation
   (`geometric_hahn_banach_compact_closed`).
2. **Unconditional `w*` multiplicativity (`wStar_fullSubst_mul_unconditional`):**
   Discharges all primal–dual witness hypotheses (`hopt₁`, `hopt₂`, `hw₂_pos`) from
   `wStar_fullSubst_mul`: `(P₁.fullSubst P₂).wStar 1 = P₁.wStar 1 * P₂.wStar 1`.
3. **Binary linear matroid `1`-sum, `2`-sum, and full `2`-sum bridge:**
   Defines quotient-free binary linear `1`-sum (`oneSumCols`) and `2`-sum (`twoSumCols`) on
   column representations over `ZMod 2`, proves exact `minCost`/`wStar` correspondence with
   `PortClutter.{oneSum, twoSum, fullSubst}`, and deduces `ideal_closure_lin_oneSum`,
   `ideal_closure_lin_twoSum`, and `wStar_fullSubstCols_mul`.
4. The regular and rooted signed-graph inputs are cited in the paper. The closure
   theorems use only idealness of each actual port and apply to arbitrary binary columns.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Finset Classical

/-! ### 1. Finite-Dimensional LP Strong Duality for `PortClutter` -/

/-- Weak duality for `PortClutter`: every feasible packing weight is `≤` every feasible cover cost. -/
lemma PortClutter.packing_le_cover {E : Type*} [Fintype E] [DecidableEq E]
    (P : PortClutter E) {c : E → ℝ} (hc : ∀ j, 0 ≤ c j)
    {x : Finset E → ℝ} (hx : P.IsPacking c x) {u : E → ℝ} (hu : P.IsCover u) :
    ∑ B, x B ≤ ∑ j, c j * u j := by
  calc ∑ B, x B
      ≤ ∑ B, x B * ∑ j ∈ B, u j :=
          Finset.sum_le_sum fun B _ => by
            rcases eq_or_lt_of_le (hx.1 B) with h0 | hpos
            · rw [← h0, zero_mul]
            · nlinarith [hu.2 B (hx.2.1 B hpos)]
    _ = ∑ j : E, (∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ B), x B) * u j := by
          simp_rw [Finset.mul_sum]
          have h1 : ∑ B : Finset E, ∑ j ∈ B, x B * u j =
              ∑ B : Finset E, ∑ j : E, if j ∈ B then x B * u j else 0 :=
            Finset.sum_congr rfl fun B _ => by rw [← Finset.sum_filter]; congr 1; ext j; simp
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul, Finset.sum_filter]
    _ ≤ ∑ j : E, c j * u j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hx.2.2 j) (hu.1 j)

/-- **LP Strong Duality and Primal–Dual Attainment for `PortClutter`:**
For any `P : PortClutter E` with at least one recovery and any `c : E → ℝ` (`∀ j, 0 ≤ c j`),
there exist an optimal fractional packing `x*` and an optimal fractional cover `u*` such that
`∑ B, x* B = ∑ j, c j * u* j` and `P.wStar c = ∑ B, x* B`. -/
theorem portClutter_lp_strong_duality {E : Type*} [Fintype E] [DecidableEq E]
    (P : PortClutter E) (hrec : ∃ S, P.isRec S) {c : E → ℝ} (hc : ∀ j, 0 ≤ c j) :
    ∃ (x : Finset E → ℝ) (u : E → ℝ),
      P.IsPacking c x ∧ P.IsCover u ∧ ∑ B, x B = ∑ j, c j * u j ∧ P.wStar c = ∑ B, x B := by
  obtain ⟨S₀, hS₀⟩ := hrec
  -- Every blocker is nonempty (since it hits S₀)
  have hblk_ne : ∀ B : Finset E, P.isBlk B → B.Nonempty := fun B hB =>
    (P.hit S₀ B hS₀ hB).mono Finset.inter_subset_right
  -- Step 1: Primal attainment by compactness of {x | P.IsPacking c x}
  let K_P : Set (Finset E → ℝ) := {x | P.IsPacking c x}
  have hK_P_ne : K_P.Nonempty :=
    ⟨fun _ => 0, fun _ => le_rfl, fun _ h => absurd h (lt_irrefl _), fun j => by simpa using hc j⟩
  have hK_P_closed : IsClosed K_P := by
    have heq : K_P = (⋂ B : Finset E, {x : Finset E → ℝ | 0 ≤ x B}) ∩
        (⋂ B : Finset E, {x : Finset E → ℝ | ¬ P.isBlk B → x B = 0}) ∩
        (⋂ j : E, {x : Finset E → ℝ | ∑ B ∈ Finset.univ.filter (fun B => j ∈ B), x B ≤ c j}) := by
      ext x; simp only [K_P, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, PortClutter.IsPacking]
      constructor
      · rintro ⟨h1, h2, h3⟩; refine ⟨⟨h1, fun B hnot => ?_⟩, h3⟩
        by_contra hne; exact hnot (h2 B (lt_of_le_of_ne (h1 B) (Ne.symm hne)))
      · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, fun B hpos => ?_, h3⟩
        by_contra hnot; linarith [h2 B hnot]
    rw [heq]
    refine ((isClosed_iInter fun B => isClosed_le continuous_const (continuous_apply B)).inter
      (isClosed_iInter fun B => by
        by_cases hB : P.isBlk B
        · simp [hB, isClosed_univ]
        · simp only [hB, not_false_eq_true, true_implies]
          exact isClosed_eq (continuous_apply B) continuous_const)).inter
      (isClosed_iInter fun j => isClosed_le (by fun_prop : Continuous fun x : Finset E → ℝ => ∑ B ∈ Finset.univ.filter (fun B => j ∈ B), x B) continuous_const)
  have hK_P_sub : K_P ⊆ Set.pi Set.univ (fun _ : Finset E => Set.Icc (0 : ℝ) (∑ j : E, c j)) := by
    intro x hx B _
    refine ⟨hx.1 B, ?_⟩
    rcases eq_or_lt_of_le (hx.1 B) with h0 | hpos
    · rw [← h0]; exact Finset.sum_nonneg fun j _ => hc j
    · obtain ⟨j, hj⟩ := hblk_ne B (hx.2.1 B hpos)
      calc x B ≤ ∑ B' ∈ Finset.univ.filter (fun B' : Finset E => j ∈ B'), x B' :=
            Finset.single_le_sum (fun B' _ => hx.1 B') (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hj⟩)
        _ ≤ c j := hx.2.2 j
        _ ≤ ∑ j' : E, c j' := Finset.single_le_sum (fun j' _ => hc j') (Finset.mem_univ j)
  have hK_P_compact : IsCompact K_P :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hK_P_closed hK_P_sub
  obtain ⟨xStar, hxStar_mem, hxStar_max⟩ :=
    hK_P_compact.exists_isMaxOn hK_P_ne (by fun_prop : Continuous fun x : Finset E → ℝ => ∑ B : Finset E, x B).continuousOn
  set wStarVal : ℝ := ∑ B, xStar B
  have hwStar_eq : P.wStar c = wStarVal := by
    apply le_antisymm
    · refine csSup_le ⟨wStarVal, xStar, hxStar_mem, rfl⟩ ?_
      rintro w ⟨x, hx, rfl⟩; exact hxStar_max hx
    · exact le_csSup ⟨wStarVal, by rintro w ⟨x, hx, rfl⟩; exact hxStar_max hx⟩ ⟨xStar, hxStar_mem, rfl⟩
  -- Step 2: For every ε > 0, separate compact convexHull(G) from closed ray {s • (w* + ε, c) | s ≥ 0}
  have hdual_eps : ∀ ε : ℝ, 0 < ε → ∃ u : E → ℝ, P.IsCover u ∧ (∀ j, u j ≤ 1) ∧ ∑ j, c j * u j ≤ wStarVal + ε := by
    intro ε hε
    let g_neg : ℝ × (E → ℝ) := (-1, 0)
    let g_slk (j : E) : ℝ × (E → ℝ) := (0, fun i => if i = j then 1 else 0)
    let g_blk (B : Finset E) : ℝ × (E → ℝ) := (1, fun i => if i ∈ B then 1 else 0)
    let G : Set (ℝ × (E → ℝ)) :=
      {g_neg} ∪ (Set.range g_slk) ∪ (g_blk '' {B : Finset E | P.isBlk B})
    have hG_fin : G.Finite :=
      (Set.finite_singleton _).union (Set.finite_range _) |>.union ((Set.toFinite _).image _)
    let K : Set (ℝ × (E → ℝ)) := convexHull ℝ G
    have hK_comp : IsCompact K := hG_fin.isCompact_convexHull (𝕜 := ℝ)
    have hK_conv : Convex ℝ K := convex_convexHull ℝ G
    let pε : ℝ × (E → ℝ) := (wStarVal + ε, c)
    let R : Set (ℝ × (E → ℝ)) := (fun s : ℝ => s • pε) '' Set.Ici (0 : ℝ)
    have hR_conv : Convex ℝ R := by
      rintro _ ⟨s1, hs1, rfl⟩ _ ⟨s2, hs2, rfl⟩ a b ha hb _
      refine ⟨a * s1 + b * s2, add_nonneg (mul_nonneg ha hs1) (mul_nonneg hb hs2), ?_⟩
      simp [add_smul, mul_smul]
    have hR_closed : IsClosed R := by
      -- pε ≠ 0 because pε.1 = wStarVal + ε > 0 (since 0 ∈ K_P gives wStarVal ≥ 0)
      have hw_nn : 0 ≤ wStarVal := Finset.sum_nonneg fun B _ => hxStar_mem.1 B
      have hpε_pos : 0 < pε.1 := by dsimp [pε]; linarith
      -- R = {q | 0 ≤ q.1 / pε.1 ∧ q = (q.1 / pε.1) • pε}
      have hR_eq : R = {q : ℝ × (E → ℝ) | 0 ≤ q.1} ∩ {q : ℝ × (E → ℝ) | q = (q.1 / pε.1) • pε} := by
        ext q; simp only [R, Set.mem_image, Set.mem_Ici, Set.mem_inter_iff, Set.mem_setOf_eq]
        constructor
        · rintro ⟨s, hs, rfl⟩
          have h1 : (s • pε).1 = s * pε.1 := rfl
          refine ⟨mul_nonneg hs hpε_pos.le, ?_⟩
          rw [h1, mul_div_cancel_right₀ s hpε_pos.ne']
        · rintro ⟨hq0, hqeq⟩
          exact ⟨q.1 / pε.1, div_nonneg hq0 hpε_pos.le, hqeq.symm⟩
      rw [hR_eq]
      exact (isClosed_le continuous_const continuous_fst).inter
        (isClosed_eq continuous_id ((continuous_fst.div_const pε.1).smul continuous_const))
    -- Disjointness: K ∩ R = ∅
    have hdisj : Disjoint K R := by
      rw [Set.disjoint_left]
      intro q hqK hqR
      rcases hqR with ⟨s, hs0, rfl⟩
      -- Every element of convexHull G is a convex combination of elements of G
      dsimp only [K] at hqK
      rw [_root_.convexHull_eq] at hqK
      rcases hqK with ⟨ι, t, w, z, hw_nn, hw_sum, hzG, hcomb⟩
      rw [Finset.centerMass_eq_of_sum_1 t z hw_sum] at hcomb
      -- First rule out s = 0 (since 0 ∉ K):
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hs0) with rfl | hs_pos
      · simp only [zero_smul] at hcomb
        -- Every z i has (z i).2 ≥ 0; since ∑ w i * (z i).2 = 0, every i with w i > 0 has (z i).2 = 0,
        -- hence z i = g_neg (the only element of G with y = 0), so (z i).1 = -1, giving 0 = -1!
        have hy0 : ∀ i ∈ t, w i = 0 ∨ z i = g_neg := by
          intro i hi
          rcases eq_or_lt_of_le (hw_nn i hi) with h0 | hpos
          · exact Or.inl h0.symm
          · right
            rcases hzG i hi with (h | ⟨j, h⟩) | ⟨B, hB, h⟩
            · exact Set.mem_singleton_iff.mp h
            · exfalso
              have hsumj : (∑ k ∈ t, w k • z k).2 j = 0 := by rw [hcomb]; rfl
              have hge : w i * (z i).2 j ≤ ∑ k ∈ t, w k * (z k).2 j :=
                Finset.single_le_sum (fun k hk => mul_nonneg (hw_nn k hk) (by
                  rcases hzG k hk with (h' | ⟨j', h'⟩) | ⟨B', _, h'⟩
                  · rw [Set.mem_singleton_iff.mp h']; simp [g_neg]
                  · rw [← h']; simp [g_slk]; split_ifs <;> norm_num
                  · rw [← h']; simp [g_blk]; split_ifs <;> norm_num)) hi
              have hsum_eq : (∑ k ∈ t, w k • z k).2 j = ∑ k ∈ t, w k * (z k).2 j := by
                rw [Prod.snd_sum, Finset.sum_apply]; rfl
              rw [hsum_eq] at hsumj
              rw [← h] at hge; simp [g_slk] at hge; linarith
            · exfalso
              obtain ⟨j, hj⟩ := hblk_ne B hB
              have hsumj : (∑ k ∈ t, w k • z k).2 j = 0 := by rw [hcomb]; rfl
              have hge : w i * (z i).2 j ≤ ∑ k ∈ t, w k * (z k).2 j :=
                Finset.single_le_sum (fun k hk => mul_nonneg (hw_nn k hk) (by
                  rcases hzG k hk with (h' | ⟨j', h'⟩) | ⟨B', _, h'⟩
                  · rw [Set.mem_singleton_iff.mp h']; simp [g_neg]
                  · rw [← h']; simp [g_slk]; split_ifs <;> norm_num
                  · rw [← h']; simp [g_blk]; split_ifs <;> norm_num)) hi
              have hsum_eq : (∑ k ∈ t, w k • z k).2 j = ∑ k ∈ t, w k * (z k).2 j := by
                rw [Prod.snd_sum, Finset.sum_apply]; rfl
              rw [hsum_eq] at hsumj
              rw [← h] at hge; simp [g_blk, hj] at hge; linarith
        have hfst : (∑ i ∈ t, w i • z i).1 = -1 := by
          rw [Prod.fst_sum]
          have hcongr : ∀ i ∈ t, (w i • z i).1 = -w i := fun i hi => by
            rcases hy0 i hi with h0 | hneg
            · simp [h0]
            · rw [hneg]; simp [g_neg]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_neg_distrib, hw_sum]
        rw [hcomb] at hfst; norm_num at hfst
      · -- s > 0: extract a feasible packing x of weight ≥ wStarVal + ε!
        let x : Finset E → ℝ := fun B =>
          if P.isBlk B then s⁻¹ * ∑ i ∈ t.filter (fun i => z i = g_blk B), w i else 0
        have hx_pack : P.IsPacking c x := by
          refine ⟨fun B => by dsimp [x]; split_ifs; exact mul_nonneg (inv_nonneg.mpr hs_pos.le) (Finset.sum_nonneg fun i hi => hw_nn i (Finset.mem_filter.mp hi).1); exact le_rfl,
            fun B hB => by dsimp [x] at hB; split_ifs at hB with h; exact h; linarith,
            fun j => ?_⟩
          -- Coordinate load at j is ≤ (1/s) * (∑ i ∈ t, w i * (z i).2 j) = (1/s) * (s * c j) = c j!
          have hload_le : ∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ B), x B ≤
              s⁻¹ * ∑ i ∈ t, w i * (z i).2 j := by
            have h1' : ∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ B), x B =
                s⁻¹ * ∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ B ∧ P.isBlk B),
                  ∑ i ∈ t.filter (fun i => z i = g_blk B), w i := by
              rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
              refine Finset.sum_congr rfl fun B _ => by dsimp [x]; by_cases h1 : j ∈ B <;> by_cases h2 : P.isBlk B <;> simp [h1, h2]
            rw [h1']; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hs_pos.le)
            -- Swap sums: each i ∈ t matches at most one B (since g_blk is injective) and has (z i).2 j = 1!
            have hinner : ∀ i ∈ t, (∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ B ∧ P.isBlk B),
                if z i = g_blk B then w i else 0) ≤ w i * (z i).2 j := by
              intro i hi
              by_cases hex : ∃ B : Finset E, j ∈ B ∧ P.isBlk B ∧ z i = g_blk B
              · obtain ⟨B₀, hjB₀, hB₀, hzi⟩ := hex
                rw [Finset.sum_eq_single B₀]
                · rw [if_pos hzi, hzi]; simp [g_blk, hjB₀]
                · intro B _ hne; rw [if_neg]; intro heq; apply hne
                  have h2 := congrArg Prod.snd (hzi.symm.trans heq)
                  ext a; have ha := congrFun h2 a; simp [g_blk] at ha
                  by_cases h1 : a ∈ B <;> by_cases h2' : a ∈ B₀ <;> simp [h1, h2'] at ha ⊢
                · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ B₀, hjB₀, hB₀⟩) hnot
              · have h0 : ∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ B ∧ P.isBlk B),
                    (if z i = g_blk B then w i else 0) = 0 :=
                  Finset.sum_eq_zero fun B hB => by
                    have hB' := (Finset.mem_filter.mp hB).2
                    rw [if_neg]; intro heq; exact hex ⟨B, hB'.1, hB'.2, heq⟩
                rw [h0]
                refine mul_nonneg (hw_nn i hi) ?_
                rcases hzG i hi with (h | ⟨j', h⟩) | ⟨B', _, h⟩
                · rw [Set.mem_singleton_iff.mp h]; simp [g_neg]
                · rw [← h]; simp [g_slk]; split_ifs <;> norm_num
                · rw [← h]; simp [g_blk]; split_ifs <;> norm_num
            calc ∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ B ∧ P.isBlk B),
                  ∑ i ∈ t.filter (fun i => z i = g_blk B), w i
                = ∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ B ∧ P.isBlk B),
                    ∑ i ∈ t, if z i = g_blk B then w i else 0 :=
                  Finset.sum_congr rfl fun B _ => Finset.sum_filter _ _
              _ = ∑ i ∈ t, ∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ B ∧ P.isBlk B),
                    if z i = g_blk B then w i else 0 := Finset.sum_comm
              _ ≤ ∑ i ∈ t, w i * (z i).2 j := Finset.sum_le_sum hinner
          have hsum_y : ∑ i ∈ t, w i * (z i).2 j = s * c j := by
            have := congrFun (congrArg Prod.snd hcomb) j
            simpa [Prod.snd_sum, Finset.sum_apply, pε] using this
          rw [hsum_y, inv_mul_cancel_left₀ hs_pos.ne'] at hload_le
          exact hload_le
        -- Total weight of x is ≥ (1/s) * (∑ i ∈ t, w i * (z i).1) = wStarVal + ε!
        have hx_sum_ge : wStarVal + ε ≤ ∑ B, x B := by
          have hsum_x : ∑ B : Finset E, x B =
              s⁻¹ * ∑ i ∈ t, ∑ B ∈ Finset.univ.filter (fun B : Finset E => P.isBlk B),
                if z i = g_blk B then w i else 0 := by
            have h1' : ∑ B : Finset E, x B =
                s⁻¹ * ∑ B ∈ Finset.univ.filter (fun B : Finset E => P.isBlk B),
                  ∑ i ∈ t, if z i = g_blk B then w i else 0 := by
              rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun B _ => by
                dsimp [x]; split_ifs with hB
                · rw [Finset.sum_filter]
                · simp
            rw [h1', Finset.sum_comm]
          have hterm_ge : ∀ i ∈ t, w i * (z i).1 ≤
              ∑ B ∈ Finset.univ.filter (fun B : Finset E => P.isBlk B), if z i = g_blk B then w i else 0 := by
            intro i hi
            rcases hzG i hi with (h | ⟨j', h⟩) | ⟨B₀, hB₀, h⟩
            · rw [Set.mem_singleton_iff.mp h]; dsimp [g_neg]
              have hnn : 0 ≤ ∑ B ∈ Finset.univ.filter (fun B : Finset E => P.isBlk B), if g_neg = g_blk B then w i else 0 :=
                Finset.sum_nonneg fun _ _ => by split_ifs; exact hw_nn i hi; exact le_rfl
              linarith [hw_nn i hi]
            · rw [← h]; dsimp [g_slk]; rw [mul_zero]
              exact Finset.sum_nonneg fun _ _ => by split_ifs; exact hw_nn i hi; exact le_rfl
            · rw [← h]; dsimp [g_blk]; rw [mul_one]
              exact Finset.single_le_sum (fun _ _ => by split_ifs; exact hw_nn i hi; exact le_rfl)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ B₀, hB₀⟩) |> le_trans (by simp)
          have hsum_t : ∑ i ∈ t, w i * (z i).1 = s * (wStarVal + ε) := by
            have := congrArg Prod.fst hcomb
            simpa [Prod.fst_sum, pε] using this
          rw [hsum_x]
          calc wStarVal + ε = s⁻¹ * (s * (wStarVal + ε)) := (inv_mul_cancel_left₀ hs_pos.ne' _).symm
            _ = s⁻¹ * ∑ i ∈ t, w i * (z i).1 := by rw [hsum_t]
            _ ≤ s⁻¹ * ∑ i ∈ t, ∑ B ∈ Finset.univ.filter (fun B : Finset E => P.isBlk B),
                  if z i = g_blk B then w i else 0 :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_ge) (inv_nonneg.mpr hs_pos.le)
        have hle_max : ∑ B, x B ≤ wStarVal := hxStar_max hx_pack
        linarith
    -- Apply geometric Hahn-Banach separation to compact convex K and closed convex R!
    obtain ⟨f, u_sep, v_sep, hK_lt, huv, hR_gt⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hR_conv hR_closed hdisj
    have hv_neg : v_sep < 0 := by
      have h0R : (0 : ℝ × (E → ℝ)) ∈ R := ⟨0, Set.mem_Ici.mpr le_rfl, zero_smul ℝ pε⟩
      simpa using hR_gt 0 h0R
    have hu_neg : u_sep < 0 := lt_trans huv hv_neg
    have hfp_nn : 0 ≤ f pε := by
      by_contra hneg; push Not at hneg
      obtain ⟨s, hs⟩ := exists_nat_gt (|v_sep| / (-f pε))
      have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_le_of_lt (div_nonneg (abs_nonneg _) (by linarith)) hs
      have hmem : (s : ℝ) • pε ∈ R := ⟨(s : ℝ), hs_pos.le, rfl⟩
      have hgt := hR_gt ((s : ℝ) • pε) hmem
      rw [map_smul, smul_eq_mul] at hgt
      have h1 : |v_sep| < (s : ℝ) * (-f pε) := (div_lt_iff₀ (by linarith)).mp hs
      have h2 : -|v_sep| ≤ v_sep := neg_abs_le v_sep
      linarith
    let α : ℝ := f (1, 0)
    let β : E → ℝ := fun j => -f (g_slk j)
    have hα_pos : 0 < α := by
      have hmem : g_neg ∈ K := subset_convexHull ℝ G (Or.inl (Or.inl rfl))
      have hlt := hK_lt g_neg hmem
      have heq : f g_neg = -α := by
        dsimp [α, g_neg]; rw [show ((-1 : ℝ), (0 : E → ℝ)) = -((1 : ℝ), (0 : E → ℝ)) by ext <;> simp, map_neg]
      linarith
    have hβ_pos : ∀ j : E, 0 < β j := fun j => by
      have hmem : g_slk j ∈ K := subset_convexHull ℝ G (Or.inl (Or.inr ⟨j, rfl⟩))
      have hlt := hK_lt (g_slk j) hmem
      dsimp [β]; linarith
    have hf_eval : ∀ (t : ℝ) (y : E → ℝ), f (t, y) = α * t - ∑ j : E, β j * y j := by
      intro t y
      have hdecomp : (t, y) = t • ((1 : ℝ), (0 : E → ℝ)) + ∑ j : E, y j • g_slk j := by
        apply Prod.ext
        · simp [Prod.fst_sum, g_slk]
        · funext i; simp [Prod.snd_sum, Finset.sum_apply, g_slk]
      rw [hdecomp, map_add, map_smul, map_sum, smul_eq_mul]
      simp_rw [map_smul, smul_eq_mul]
      dsimp [α, β]; simp [sub_eq_add_neg, mul_comm]
    let u0 : E → ℝ := fun j => min (β j / α) 1
    refine ⟨u0, ⟨fun j => le_min (div_nonneg (hβ_pos j).le hα_pos.le) zero_le_one, fun B hB => ?_⟩,
      fun j => min_le_right _ _, ?_⟩
    · by_cases hex1 : ∃ j ∈ B, 1 ≤ β j / α
      · obtain ⟨j, hjB, hj1⟩ := hex1
        calc (1 : ℝ) = u0 j := by dsimp [u0]; rw [min_eq_right hj1]
          _ ≤ ∑ i ∈ B, u0 i := Finset.single_le_sum (fun i _ => le_min (div_nonneg (hβ_pos i).le hα_pos.le) zero_le_one) hjB
      · push Not at hex1
        have hmem : g_blk B ∈ K := subset_convexHull ℝ G (Or.inr ⟨B, hB, rfl⟩)
        have hlt := hK_lt (g_blk B) hmem
        rw [hf_eval] at hlt
        have hsum_blk : ∑ j : E, β j * (g_blk B).2 j = ∑ j ∈ B, β j := by
          have hf : Finset.univ.filter (fun j : E => j ∈ B) = B := by ext j; simp
          rw [← hf, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => by dsimp [g_blk]; by_cases hj : j ∈ B <;> simp [hj]
        rw [hsum_blk] at hlt
        have hsum_eq : ∑ j ∈ B, u0 j = (∑ j ∈ B, β j) / α := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj => ?_
          dsimp [u0]; rw [min_eq_left (hex1 j hj).le]
        rw [hsum_eq, one_le_div hα_pos]; linarith
    · rw [hf_eval] at hfp_nn
      calc ∑ j : E, c j * u0 j
          ≤ ∑ j : E, c j * (β j / α) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hc j)
        _ = (∑ j : E, β j * c j) / α := by rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ wStarVal + ε := (div_le_iff₀ hα_pos).mpr (by linarith)
  -- Step 3: Compactness of {u | P.IsCover u ∧ ∀ j, u j ≤ 1} gives exact attainment u* with ∑ c * u* = wStarVal!
  let K_D : Set (E → ℝ) := {u | P.IsCover u ∧ ∀ j, u j ≤ 1}
  have hK_D_ne : K_D.Nonempty := by obtain ⟨u, hu, hu1, _⟩ := hdual_eps 1 one_pos; exact ⟨u, hu, hu1⟩
  have hK_D_closed : IsClosed K_D := by
    have heq : K_D = (⋂ j : E, {u : E → ℝ | 0 ≤ u j}) ∩
        (⋂ B : Finset E, {u : E → ℝ | P.isBlk B → 1 ≤ ∑ j ∈ B, u j}) ∩
        (⋂ j : E, {u : E → ℝ | u j ≤ 1}) := by
      ext u; simp [K_D, PortClutter.IsCover]
    rw [heq]
    refine ((isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_iInter fun B => by
        by_cases hB : P.isBlk B
        · simp only [hB, true_implies]
          exact isClosed_le continuous_const (by fun_prop : Continuous fun u : E → ℝ => ∑ j ∈ B, u j)
        · simp [hB, isClosed_univ])).inter
      (isClosed_iInter fun j => isClosed_le (continuous_apply j) continuous_const)
  have hK_D_compact : IsCompact K_D :=
    (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hK_D_closed
      (fun u hu j _ => ⟨hu.1.1 j, hu.2 j⟩)
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    hK_D_compact.exists_isMinOn hK_D_ne (by fun_prop : Continuous fun u : E → ℝ => ∑ j : E, c j * u j).continuousOn
  have hdu_le : ∑ j : E, c j * uStar j ≤ wStarVal := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨uε, huε, huε1, hcost⟩ := hdual_eps ε hε
    exact le_trans (huStar_min ⟨huε, huε1⟩) hcost
  have hdu_ge : wStarVal ≤ ∑ j : E, c j * uStar j := P.packing_le_cover hc hxStar_mem huStar_mem.1
  exact ⟨xStar, uStar, hxStar_mem, huStar_mem.1, le_antisymm hdu_ge hdu_le, hwStar_eq⟩

/-- **Proposition 2, Part 3 (Unconditional `w*` Multiplicativity under Full `2`-Sum Substitution):**
Discharges all primal–dual witness hypotheses (`hopt₁`, `hopt₂`, `hw₂_pos`) from
`wStar_fullSubst_mul` via `portClutter_lp_strong_duality`. -/
theorem wStar_fullSubst_mul_unconditional {E₁ E₂ : Type*} [Fintype E₁] [DecidableEq E₁]
    [Fintype E₂] [DecidableEq E₂] (P₁ : PortClutter E₁) (P₂ : PortClutter E₂)
    (hrec₁ : ∃ S₁, P₁.isRec S₁) (hrec₂ : ∃ S₂, P₂.isRec S₂) (hblk₂ : ∃ B₂, P₂.isBlk B₂) :
    (P₁.fullSubst P₂).wStar (fun _ => 1) = P₁.wStar (fun _ => 1) * P₂.wStar (fun _ => 1) := by
  obtain ⟨x₁, u₁, hx₁, hu₁, hopt₁, hw₁⟩ := portClutter_lp_strong_duality P₁ hrec₁ (fun _ => zero_le_one)
  obtain ⟨x₂, u₂, hx₂, hu₂, hopt₂, hw₂⟩ := portClutter_lp_strong_duality P₂ hrec₂ (fun _ => zero_le_one)
  simp only [one_mul] at hopt₁ hopt₂
  -- Since P₂ has a blocker B₂, placing weight 1 on B₂ gives a packing of weight 1 ≤ w*(P₂, 1)
  have hw₂_pos : 0 < ∑ B, x₂ B := by
    obtain ⟨B₂, hB₂⟩ := hblk₂
    let x_wit : Finset E₂ → ℝ := fun B => if B = B₂ then 1 else 0
    have hpack_wit : P₂.IsPacking (fun _ => 1) x_wit := by
      refine ⟨fun B => by dsimp [x_wit]; split_ifs <;> norm_num,
        fun B hpos => by dsimp [x_wit] at hpos; split_ifs at hpos with h; exact h ▸ hB₂; linarith,
        fun j => ?_⟩
      dsimp [x_wit]; rw [Finset.sum_filter]
      by_cases hj : j ∈ B₂
      · rw [Finset.sum_eq_single B₂]
        · simp [hj]
        · intro B _ hB; simp [hB]
        · intro h; exact absurd (Finset.mem_univ B₂) h
      · rw [Finset.sum_eq_zero]
        · norm_num
        · intro B _; by_cases hB : B = B₂ <;> simp [hB, hj]
    have hsum_wit : ∑ B : Finset E₂, x_wit B = 1 := by simp [x_wit]
    have h1 : (1 : ℝ) ≤ P₂.wStar (fun _ => 1) := by
      have hbdd : BddAbove {w : ℝ | ∃ x, P₂.IsPacking (fun _ => 1) x ∧ w = ∑ B, x B} :=
        ⟨∑ j, u₂ j, by rintro w ⟨x, hx, rfl⟩; simpa using P₂.packing_le_cover (fun _ => zero_le_one) hx hu₂⟩
      exact le_csSup hbdd ⟨x_wit, hpack_wit, hsum_wit.symm⟩
    linarith
  rw [hw₁, hw₂]
  exact wStar_fullSubst_mul P₁ P₂ x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂ hu₂ hopt₁ hopt₂ hw₂_pos

/-! ### 2. Binary Linear `1`-Sum, `2`-Sum, and Full `2`-Sum Bridge -/

/-- Binary linear `1`-sum (direct sum) of `(g₁, t₁)` with auxiliary column family `g₂`:
ground set `E₁ ⊕ E₂`, ambient space `V₁ × V₂`, target `(t₁, 0)`. -/
def oneSumCols {E₁ E₂ V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂] (g₁ : E₁ → V₁) (g₂ : E₂ → V₂) :
    (E₁ ⊕ E₂) → (V₁ × V₂)
  | Sum.inl f => (g₁ f, 0)
  | Sum.inr j => (0, g₂ j)

/-- Binary linear `2`-sum of `(g₁, t₁)` and `(g₂, t₂)` along basepoint `f₀ : E₁` and `φ t₂ = 1`:
ground set `{f : E₁ // f ≠ f₀} ⊕ E₂`, ambient space `V₁ × V₂`, target `(t₁, 0)`. -/
def twoSumCols {E₁ E₂ V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂]
    (g₁ : E₁ → V₁) (f₀ : E₁) (g₂ : E₂ → V₂) (t₂ : V₂) (φ : V₂ →ₗ[ZMod 2] ZMod 2) :
    ({f : E₁ // f ≠ f₀} ⊕ E₂) → (V₁ × V₂)
  | Sum.inl f => (g₁ f.1, 0)
  | Sum.inr j => (φ (g₂ j) • g₁ f₀, g₂ j + φ (g₂ j) • t₂)

/-- Helper: if two `PortClutter`s on `E` have the same upward-closed blocker family and each
recovery of one contains a recovery of the other, they have identical `minCost`, `wStar`, and `IsIdeal`. -/
lemma PortClutter.ideal_iff_of_equiv {E : Type*} [Fintype E] [DecidableEq E]
    (P Q : PortClutter E)
    (hrec_PQ : ∀ S, P.isRec S → ∃ S' ⊆ S, Q.isRec S')
    (hrec_QP : ∀ S, Q.isRec S → ∃ S' ⊆ S, P.isRec S')
    (hblk_PQ : ∀ B, P.isBlk B → ∃ B' ⊆ B, Q.isBlk B')
    (hblk_QP : ∀ B, Q.isBlk B → ∃ B' ⊆ B, P.isBlk B') :
    (∀ c : E → ℝ, (∀ j, 0 ≤ c j) → P.minCost c = Q.minCost c) ∧
    (∀ c : E → ℝ, (∀ j, 0 ≤ c j) → P.wStar c = Q.wStar c) ∧
    (P.IsIdeal ↔ Q.IsIdeal) ∧
    ((∃ S, P.isRec S) → ∃ S, Q.isRec S) := by
  have hmin : ∀ c : E → ℝ, (∀ j, 0 ≤ c j) → P.minCost c = Q.minCost c := by
    intro c hc
    by_cases hneP : ∃ S, P.isRec S
    · have hneQ : ∃ S, Q.isRec S := by obtain ⟨S, hS⟩ := hneP; obtain ⟨S', _, hS'⟩ := hrec_PQ S hS; exact ⟨S', hS'⟩
      have hbddP : BddBelow {cost : ℝ | ∃ S, P.isRec S ∧ cost = ∑ j ∈ S, c j} :=
        ⟨0, fun _ ⟨_, _, h⟩ => h ▸ Finset.sum_nonneg fun j _ => hc j⟩
      have hbddQ : BddBelow {cost : ℝ | ∃ S, Q.isRec S ∧ cost = ∑ j ∈ S, c j} :=
        ⟨0, fun _ ⟨_, _, h⟩ => h ▸ Finset.sum_nonneg fun j _ => hc j⟩
      apply le_antisymm
      · refine le_csInf (by obtain ⟨S, hS⟩ := hneQ; exact ⟨_, S, hS, rfl⟩) ?_
        rintro _ ⟨S, hS, rfl⟩
        obtain ⟨S', hsub, hS'⟩ := hrec_QP S hS
        exact le_trans (csInf_le hbddP ⟨S', hS', rfl⟩) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hc j)
      · refine le_csInf (by obtain ⟨S, hS⟩ := hneP; exact ⟨_, S, hS, rfl⟩) ?_
        rintro _ ⟨S, hS, rfl⟩
        obtain ⟨S', hsub, hS'⟩ := hrec_PQ S hS
        exact le_trans (csInf_le hbddQ ⟨S', hS', rfl⟩) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hc j)
    · have hneQ : ¬ ∃ S, Q.isRec S := fun ⟨S, hS⟩ => by
        obtain ⟨S', _, hS'⟩ := hrec_QP S hS; exact hneP ⟨S', hS'⟩
      have h1 : {cost : ℝ | ∃ S, P.isRec S ∧ cost = ∑ j ∈ S, c j} = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨S, hS, _⟩; exact hneP ⟨S, hS⟩
      have h2 : {cost : ℝ | ∃ S, Q.isRec S ∧ cost = ∑ j ∈ S, c j} = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨S, hS, _⟩; exact hneQ ⟨S, hS⟩
      unfold PortClutter.minCost; rw [h1, h2]
  have hw : ∀ c : E → ℝ, (∀ j, 0 ≤ c j) → P.wStar c = Q.wStar c := by
    intro c hc
    have hpush : ∀ (A B_cl : PortClutter E),
        (∀ B, A.isBlk B → ∃ B' ⊆ B, B_cl.isBlk B') →
        ∀ x : Finset E → ℝ, A.IsPacking c x →
        ∃ y : Finset E → ℝ, B_cl.IsPacking c y ∧ ∑ B, y B = ∑ B, x B := by
      intro A B_cl hAB x hx
      let f : Finset E → Finset E := fun B =>
        if h : A.isBlk B then (hAB B h).choose else B
      have hf_sub : ∀ B, A.isBlk B → f B ⊆ B := fun B h => by dsimp [f]; rw [dif_pos h]; exact (hAB B h).choose_spec.1
      have hf_blk : ∀ B, A.isBlk B → B_cl.isBlk (f B) := fun B h => by dsimp [f]; rw [dif_pos h]; exact (hAB B h).choose_spec.2
      let y : Finset E → ℝ := fun B' => ∑ B ∈ Finset.univ.filter (fun B => f B = B'), x B
      refine ⟨y, ⟨fun B' => Finset.sum_nonneg fun B _ => hx.1 B, fun B' hpos => ?_, fun j => ?_⟩, ?_⟩
      · by_contra hnot
        have h0 : y B' = 0 := Finset.sum_eq_zero fun B hB => by
          by_contra hne
          have hBpos : 0 < x B := lt_of_le_of_ne (hx.1 B) (Ne.symm hne)
          have hA : A.isBlk B := hx.2.1 B hBpos
          exact hnot ((Finset.mem_filter.mp hB).2 ▸ hf_blk B hA)
        linarith
      · -- Coordinate load at j: ∑_{B' ∋ j} y B' = ∑_{B : j ∈ f B} x B ≤ ∑_{B ∋ j} x B ≤ c j
        have hsum_y : ∑ B' ∈ Finset.univ.filter (fun B' : Finset E => j ∈ B'), y B' =
            ∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ f B), x B := by
          dsimp [y]; rw [Finset.sum_filter]
          have h1 : ∀ B' : Finset E, (if j ∈ B' then ∑ B ∈ Finset.univ.filter (fun B => f B = B'), x B else 0) =
              ∑ B : Finset E, if f B = B' ∧ j ∈ B' then x B else 0 := fun B' => by
            by_cases hj : j ∈ B' <;> simp [hj, Finset.sum_filter]
          simp_rw [h1]; rw [Finset.sum_comm]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [Finset.sum_eq_single (f B)]
          · simp
          · intro B' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_y]
        have hle : ∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ f B), x B ≤
            ∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ B), x B := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_le_sum fun B _ => ?_
          by_cases h1 : j ∈ f B
          · by_cases h2 : j ∈ B
            · simp [h1, h2]
            · rcases eq_or_lt_of_le (hx.1 B) with h0 | hpos
              · simp [← h0]
              · exact absurd (hf_sub B (hx.2.1 B hpos) h1) h2
          · simp only [h1, ↓reduceIte]; split_ifs
            · exact hx.1 B
            · exact le_rfl
        exact le_trans hle (hx.2.2 j)
      · dsimp [y]; exact Finset.sum_fiberwise Finset.univ f x
    -- Apply hpush in both directions
    have hneP : {w : ℝ | ∃ x, P.IsPacking c x ∧ w = ∑ B, x B}.Nonempty :=
      ⟨0, fun _ => 0, ⟨fun _ => le_rfl, fun _ h => absurd h (lt_irrefl _), fun j => by simpa using hc j⟩, by simp⟩
    have hneQ : {w : ℝ | ∃ x, Q.IsPacking c x ∧ w = ∑ B, x B}.Nonempty :=
      ⟨0, fun _ => 0, ⟨fun _ => le_rfl, fun _ h => absurd h (lt_irrefl _), fun j => by simpa using hc j⟩, by simp⟩
    -- Notice: if both are bounded above, csSup ≤ csSup; if either has a recovery S, both are bounded above by ∑_{j ∈ S} c j;
    -- if neither has a recovery, every subset is a blocker or... wait: actually the sets of achievable weights are IDENTICAL!
    have hset_eq : {w : ℝ | ∃ x, P.IsPacking c x ∧ w = ∑ B, x B} =
        {w : ℝ | ∃ y, Q.IsPacking c y ∧ w = ∑ B, y B} := by
      ext w; constructor
      · rintro ⟨x, hx, rfl⟩; obtain ⟨y, hy, heq⟩ := hpush P Q hblk_PQ x hx; exact ⟨y, hy, heq.symm⟩
      · rintro ⟨y, hy, rfl⟩; obtain ⟨x, hx, heq⟩ := hpush Q P hblk_QP y hy; exact ⟨x, hx, heq.symm⟩
    unfold PortClutter.wStar; rw [hset_eq]
  refine ⟨hmin, hw, ⟨fun hP c hc => by rw [← hw c hc, ← hmin c hc]; exact hP c hc,
    fun hQ c hc => by rw [hw c hc, hmin c hc]; exact hQ c hc⟩, ?_⟩
  rintro ⟨S, hS⟩
  obtain ⟨R, _, hR⟩ := hrec_PQ S hS
  exact ⟨R, hR⟩

/-- Equality of the extended packing weight and recovery cost, with both values
infinite when the marker is not recoverable. This avoids assigning a real-valued
supremum to the unbounded packing problem in that case. -/
def PortClutter.IsIdealExtended {E : Type*} [Fintype E] [DecidableEq E]
    (P : PortClutter E) : Prop := (∃ S, P.isRec S) → P.IsIdeal

/-- Translate the span-based description used in the query bound to the exact
same set of feasible packings in the algebra of substitutions. -/
theorem linPortClutter_ideal_iff {n k : ℕ} (g : Fin n → (Fin k → ZMod 2))
    (t : Fin k → ZMod 2) :
    (linPortClutter g t).IsIdeal ↔ IsIdealPort g t := by
  have hblk : ∀ B : Finset (Fin n), (linPortClutter g t).isBlk B ↔
      t ∉ Submodule.span (ZMod 2) (g '' ((Finset.univ \ B : Finset (Fin n)) : Set (Fin n))) :=
    fun B => (not_congr (inColumnSpan_iff_exists_recovery g t (Finset.univ \ B))).symm
  unfold PortClutter.IsIdeal IsIdealPort PortClutter.wStar wStar PortClutter.IsPacking IsFracPacking
  simp only [hblk]
  exact Iff.rfl

theorem fano_ideal_extended :
    (linPortClutter fanoCols fanoTarget).IsIdealExtended ∧
    (linPortClutter fanoDualCols fanoDualTarget).IsIdealExtended :=
  ⟨fun _ => (linPortClutter_ideal_iff _ _).mpr fano_port_ideal,
   fun _ => (linPortClutter_ideal_iff _ _).mpr fano_dual_port_ideal⟩

/-- **Proposition 2, Part 2a (Binary linear `1`-sum preserves idealness):** -/
theorem ideal_closure_lin_oneSum {E₁ E₂ V₁ V₂ : Type*} [Fintype E₁] [DecidableEq E₁]
    [Fintype E₂] [DecidableEq E₂]
    [AddCommGroup V₁] [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    (g₁ : E₁ → V₁) (t₁ : V₁) (g₂ : E₂ → V₂)
    (hI₁ : (linPortClutter g₁ t₁).IsIdealExtended) :
    (linPortClutter (oneSumCols g₁ g₂) (t₁, 0)).IsIdealExtended := by
  have heq := PortClutter.ideal_iff_of_equiv (linPortClutter (oneSumCols g₁ g₂) (t₁, 0))
    ((linPortClutter g₁ t₁).oneSum (E₂ := E₂))
    (fun S hS => by
      -- Drop inr elements: inl part alone sums to t₁
      let S₁ : Finset E₁ := Finset.univ.filter (fun f => Sum.inl f ∈ S)
      refine ⟨S₁.map ⟨Sum.inl, Sum.inl_injective⟩, fun x hx => by
        rcases Finset.mem_map.mp hx with ⟨f, hf, rfl⟩; exact (Finset.mem_filter.mp hf).2,
        ⟨S₁, ?_, rfl⟩⟩
      have hfst : ∑ c ∈ S, (oneSumCols g₁ g₂ c).1 = t₁ := by
        have := congrArg Prod.fst hS; rwa [Prod.fst_sum] at this
      change ∑ f ∈ S₁, g₁ f = t₁
      rw [← hfst]
      have h0 : ∑ x ∈ S.filter (fun x : E₁ ⊕ E₂ => ¬ ∃ f, x = Sum.inl f), (oneSumCols g₁ g₂ x).1 = 0 :=
        Finset.sum_eq_zero fun x hx => by
          cases x with
          | inl f => exact absurd ⟨f, rfl⟩ (Finset.mem_filter.mp hx).2
          | inr j => rfl
      have hsplit := Finset.sum_filter_add_sum_filter_not S (fun x : E₁ ⊕ E₂ => ∃ f, x = Sum.inl f)
        (f := fun x => (oneSumCols g₁ g₂ x).1)
      rw [h0, add_zero] at hsplit
      rw [← hsplit]
      refine Finset.sum_bij (fun f _ => Sum.inl f)
        (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).2, ⟨f, rfl⟩⟩)
        (fun _ _ _ _ h => Sum.inl.inj h)
        (fun x hx => by rcases (Finset.mem_filter.mp hx).2 with ⟨f, rfl⟩; exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩, rfl⟩)
        (fun _ _ => rfl))
    (fun S ⟨S₁, hS₁, hSeq⟩ => by
      refine ⟨S, Finset.Subset.refl _, ?_⟩
      change ∑ x ∈ S, oneSumCols g₁ g₂ x = (t₁, 0)
      rw [hSeq, Finset.sum_map]
      apply Prod.ext
      · rw [Prod.fst_sum]; exact hS₁
      · rw [Prod.snd_sum]; exact Finset.sum_eq_zero fun _ _ => rfl)
    (fun B hB => by
      let B₁ : Finset E₁ := Finset.univ.filter (fun f => Sum.inl f ∈ B)
      refine ⟨B₁.map ⟨Sum.inl, Sum.inl_injective⟩, fun x hx => by
        rcases Finset.mem_map.mp hx with ⟨f, hf, rfl⟩; exact (Finset.mem_filter.mp hf).2,
        ⟨B₁, ?_, rfl⟩⟩
      rintro ⟨R₁, hR₁sub, hR₁sum⟩
      apply hB
      refine ⟨R₁.map ⟨Sum.inl, Sum.inl_injective⟩, fun x hx => ?_, ?_⟩
      · rcases Finset.mem_map.mp hx with ⟨f, hf, rfl⟩
        have hf' := (Finset.mem_sdiff.mp (hR₁sub hf)).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => hf' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩
      · rw [Finset.sum_map]; apply Prod.ext
        · rw [Prod.fst_sum]; exact hR₁sum
        · rw [Prod.snd_sum]; exact Finset.sum_eq_zero fun _ _ => rfl)
    (fun B ⟨B₁, hB₁, hBeq⟩ => by
      refine ⟨B, Finset.Subset.refl _, ?_⟩
      rintro ⟨R, hRsub, hRsum⟩
      apply hB₁
      let R₁ : Finset E₁ := Finset.univ.filter (fun f => Sum.inl f ∈ R)
      refine ⟨R₁, fun f hf => ?_, ?_⟩
      · have hnotB := (Finset.mem_sdiff.mp (hRsub (Finset.mem_filter.mp hf).2)).2
        rw [hBeq] at hnotB
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, fun hfB₁ => hnotB (Finset.mem_map.mpr ⟨f, hfB₁, rfl⟩)⟩
      · have hfst : ∑ c ∈ R, (oneSumCols g₁ g₂ c).1 = t₁ := by
          have := congrArg Prod.fst hRsum; rwa [Prod.fst_sum] at this
        have h0 : ∑ x ∈ R.filter (fun x : E₁ ⊕ E₂ => ¬ ∃ f, x = Sum.inl f), (oneSumCols g₁ g₂ x).1 = 0 :=
          Finset.sum_eq_zero fun x hx => by
            cases x with
            | inl f => exact absurd ⟨f, rfl⟩ (Finset.mem_filter.mp hx).2
            | inr j => rfl
        have hsplit := Finset.sum_filter_add_sum_filter_not R (fun x : E₁ ⊕ E₂ => ∃ f, x = Sum.inl f)
          (f := fun x => (oneSumCols g₁ g₂ x).1)
        rw [h0, add_zero] at hsplit
        rw [← hfst, ← hsplit]
        refine Finset.sum_bij (fun f _ => Sum.inl f)
          (fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).2, ⟨f, rfl⟩⟩)
          (fun _ _ _ _ h => Sum.inl.inj h)
          (fun x hx => by rcases (Finset.mem_filter.mp hx).2 with ⟨f, rfl⟩; exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩, rfl⟩)
          (fun _ _ => rfl))
  intro hrec
  obtain ⟨_, R, hR, _⟩ := heq.2.2.2 hrec
  exact heq.2.2.1.mpr (ideal_closure_one_sum (linPortClutter g₁ t₁) ⟨R, hR⟩ (hI₁ ⟨R, hR⟩))

/-- **Proposition 2, Part 2b (Binary linear `2`-sum preserves idealness):** -/
theorem ideal_closure_lin_twoSum {E₁ E₂ V₁ V₂ : Type*} [Fintype E₁] [DecidableEq E₁]
    [Fintype E₂] [DecidableEq E₂]
    [AddCommGroup V₁] [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    (g₁ : E₁ → V₁) (t₁ : V₁) (f₀ : E₁) (g₂ : E₂ → V₂) (t₂ : V₂)
    (φ : V₂ →ₗ[ZMod 2] ZMod 2) (hφ : φ t₂ = 1)
    (hrec₂ : ∃ R₂ : Finset E₂, ∑ j ∈ R₂, g₂ j = t₂)
    (hI₁ : (linPortClutter g₁ t₁).IsIdealExtended) (hI₂ : (linPortClutter g₂ t₂).IsIdealExtended) :
    (linPortClutter (twoSumCols g₁ f₀ g₂ t₂ φ) (t₁, 0)).IsIdealExtended := by
  -- Helper: evaluate ∑_{x ∈ S} twoSumCols x
  have hsum_two : ∀ S : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂),
      let S₁ : Finset E₁ := (Finset.univ.filter (fun f : {f : E₁ // f ≠ f₀} => Sum.inl f ∈ S)).image Subtype.val
      let S₂ : Finset E₂ := Finset.univ.filter (fun j : E₂ => Sum.inr j ∈ S)
      let c : ZMod 2 := ∑ j ∈ S₂, φ (g₂ j)
      ∑ x ∈ S, twoSumCols g₁ f₀ g₂ t₂ φ x =
        ((∑ f ∈ S₁, g₁ f) + c • g₁ f₀, (∑ j ∈ S₂, g₂ j) + c • t₂) := by
    intro S S₁ S₂ c
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun x : {f : E₁ // f ≠ f₀} ⊕ E₂ => ∃ f, x = Sum.inl f)
      (f := twoSumCols g₁ f₀ g₂ t₂ φ)
    rw [← hsplit]
    have hL : ∑ x ∈ S.filter (fun x => ∃ f, x = Sum.inl f), twoSumCols g₁ f₀ g₂ t₂ φ x = (∑ f ∈ S₁, g₁ f, 0) := by
      apply Prod.ext
      · rw [Prod.fst_sum]
        symm; refine Finset.sum_bij (fun f hf => Sum.inl ⟨f, ?_⟩) ?_ ?_ ?_ ?_
        · rcases Finset.mem_image.mp hf with ⟨⟨f', hf'⟩, _, rfl⟩; exact hf'
        · intro f hf
          rcases Finset.mem_image.mp hf with ⟨⟨f', hf'⟩, hf'm, rfl⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf'm).2, ⟨⟨f', hf'⟩, rfl⟩⟩
        · intro _ _ _ _ h; exact Subtype.mk.inj (Sum.inl.inj h)
        · intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨⟨f, hf⟩, rfl⟩
          exact ⟨f, Finset.mem_image.mpr ⟨⟨f, hf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩, rfl⟩, rfl⟩
        · intro _ _; rfl
      · rw [Prod.snd_sum]; exact Finset.sum_eq_zero fun x hx => by
          rcases (Finset.mem_filter.mp hx).2 with ⟨f, rfl⟩; rfl
    have hR : ∑ x ∈ S.filter (fun x => ¬ ∃ f, x = Sum.inl f), twoSumCols g₁ f₀ g₂ t₂ φ x =
        (c • g₁ f₀, (∑ j ∈ S₂, g₂ j) + c • t₂) := by
      have hbij : ∑ x ∈ S.filter (fun x => ¬ ∃ f, x = Sum.inl f), twoSumCols g₁ f₀ g₂ t₂ φ x =
          ∑ j ∈ S₂, twoSumCols g₁ f₀ g₂ t₂ φ (Sum.inr j) := by
        symm; refine Finset.sum_bij (fun j _ => Sum.inr j)
          (fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, by rintro ⟨_, h⟩; exact Sum.inr_ne_inl h⟩)
          (fun _ _ _ _ h => Sum.inr.inj h)
          (fun x hx => by cases x with | inl f => exact absurd ⟨f, rfl⟩ (Finset.mem_filter.mp hx).2 | inr j => exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hbij]; apply Prod.ext
      · rw [Prod.fst_sum]; simp [twoSumCols, c, Finset.sum_smul]
      · rw [Prod.snd_sum]; simp [twoSumCols, c, Finset.sum_add_distrib, Finset.sum_smul]
    rw [hL, hR]; simp
  have heq := PortClutter.ideal_iff_of_equiv (linPortClutter (twoSumCols g₁ f₀ g₂ t₂ φ) (t₁, 0))
    ((linPortClutter g₁ t₁).twoSum f₀ (linPortClutter g₂ t₂))
    (fun S hS => by
      dsimp only [linPortClutter] at hS
      rw [hsum_two S, Prod.mk.injEq] at hS
      rcases hS with ⟨h1, h2⟩
      set S₁ : Finset E₁ := (Finset.univ.filter (fun f : {f : E₁ // f ≠ f₀} => Sum.inl f ∈ S)).image Subtype.val
      set S₂ : Finset E₂ := Finset.univ.filter (fun j : E₂ => Sum.inr j ∈ S)
      set c : ZMod 2 := ∑ j ∈ S₂, φ (g₂ j)
      have hf₀_not : f₀ ∉ S₁ := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨⟨f, hf⟩, _, heq⟩; exact hf heq
      rcases zmod2_zero_or_one c with hc0 | hc1
      · -- c = 0: S₁ alone is a recovery of t₁ avoiding f₀!
        rw [hc0, zero_smul, add_zero] at h1
        refine ⟨S₁.attach.image (fun a => Sum.inl ⟨a.1, fun h => hf₀_not (h ▸ a.2)⟩), ?_,
          Or.inl ⟨S₁, h1, hf₀_not, rfl⟩⟩
        intro x hx; rcases Finset.mem_image.mp hx with ⟨⟨f, hf⟩, _, rfl⟩
        rcases Finset.mem_image.mp hf with ⟨⟨f', hf'⟩, hf'm, rfl⟩
        exact (Finset.mem_filter.mp hf'm).2
      · -- c = 1: insert f₀ S₁ is a recovery of t₁, and S₂ is a recovery of t₂!
        rw [hc1, one_smul] at h1 h2
        have hS₂_rec : ∑ j ∈ S₂, g₂ j = t₂ := by
          have := congrArg (· + t₂) h2; simpa [add_assoc, zmod2_add_self_mod] using this
        have hS₁_rec : ∑ f ∈ insert f₀ S₁, g₁ f = t₁ := by
          rw [Finset.sum_insert hf₀_not, add_comm]; exact h1
        have herase : (insert f₀ S₁).erase f₀ = S₁ := Finset.erase_insert hf₀_not
        refine ⟨((insert f₀ S₁).erase f₀).attach.image (fun a => Sum.inl ⟨a.1, (Finset.mem_erase.mp a.2).1⟩) ∪
            S₂.image Sum.inr, ?_, Or.inr ⟨insert f₀ S₁, S₂, hS₁_rec, Finset.mem_insert_self _ _, hS₂_rec, rfl⟩⟩
        intro x hx; rcases Finset.mem_union.mp hx with hx1 | hx2
        · rcases Finset.mem_image.mp hx1 with ⟨⟨f, hf⟩, _, rfl⟩
          rw [herase] at hf
          rcases Finset.mem_image.mp hf with ⟨⟨f', hf'⟩, hf'm, rfl⟩
          exact (Finset.mem_filter.mp hf'm).2
        · rcases Finset.mem_image.mp hx2 with ⟨j, hj, rfl⟩
          exact (Finset.mem_filter.mp hj).2)
    (fun S hS => by
      refine ⟨S, Finset.Subset.refl _, ?_⟩
      change ∑ x ∈ S, twoSumCols g₁ f₀ g₂ t₂ φ x = (t₁, 0)
      rcases hS with ⟨S₁, hS₁, hf₀, hSeq⟩ | ⟨S₁, S₂, hS₁, hf₀, hS₂, hSeq⟩
      · rw [hSeq, hsum_two]
        have h1 : (Finset.univ.filter (fun f : {f : E₁ // f ≠ f₀} =>
            Sum.inl f ∈ S₁.attach.image (fun a => (Sum.inl ⟨a.1, fun h => hf₀ (h ▸ a.2)⟩ : {f : E₁ // f ≠ f₀} ⊕ E₂)))).image Subtype.val = S₁ := by
          ext f; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attach, Sum.inl.injEq]
          constructor
          · rintro ⟨⟨f', _⟩, ⟨⟨a, ha⟩, hEq⟩, rfl⟩; exact Subtype.mk.inj hEq ▸ ha
          · intro hf; exact ⟨⟨f, fun h => hf₀ (h ▸ hf)⟩, ⟨⟨f, hf⟩, rfl⟩, rfl⟩
        have h2 : Finset.univ.filter (fun j : E₂ =>
            Sum.inr j ∈ S₁.attach.image (fun a => (Sum.inl ⟨a.1, fun h => hf₀ (h ▸ a.2)⟩ : {f : E₁ // f ≠ f₀} ⊕ E₂))) = ∅ := by
          ext j; simp
        rw [h1, h2]; simp; exact hS₁
      · rw [hSeq, hsum_two]
        have h1 : (Finset.univ.filter (fun f : {f : E₁ // f ≠ f₀} =>
            Sum.inl f ∈ (S₁.erase f₀).attach.image (fun a => (Sum.inl ⟨a.1, (Finset.mem_erase.mp a.2).1⟩ : {f : E₁ // f ≠ f₀} ⊕ E₂)) ∪ S₂.image Sum.inr)).image Subtype.val =
            S₁.erase f₀ := by
          ext f; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_attach, Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false]
          constructor
          · rintro ⟨⟨f', _⟩, ⟨⟨a, ha⟩, hEq⟩, rfl⟩; exact Subtype.mk.inj hEq ▸ ha
          · intro hf; exact ⟨⟨f, (Finset.mem_erase.mp hf).1⟩, ⟨⟨f, hf⟩, rfl⟩, rfl⟩
        have h2 : Finset.univ.filter (fun j : E₂ =>
            Sum.inr j ∈ (S₁.erase f₀).attach.image (fun a => (Sum.inl ⟨a.1, (Finset.mem_erase.mp a.2).1⟩ : {f : E₁ // f ≠ f₀} ⊕ E₂)) ∪ S₂.image Sum.inr) = S₂ := by
          ext j; simp
        rw [h1, h2]
        have hc : ∑ j ∈ S₂, φ (g₂ j) = 1 := by rw [← map_sum, hS₂, hφ]
        rw [hc, one_smul, one_smul, hS₂, zmod2_add_self_mod, add_comm, Finset.add_sum_erase _ _ hf₀, hS₁])
    (fun B hB => by
      let B₁ : Finset E₁ := (Finset.univ.filter (fun f : {f : E₁ // f ≠ f₀} => Sum.inl f ∈ B)).image Subtype.val
      let B₂ : Finset E₂ := Finset.univ.filter (fun j : E₂ => Sum.inr j ∈ B)
      have hf₀_not : f₀ ∉ B₁ := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨⟨f, hf⟩, _, heq⟩; exact hf heq
      by_cases hB₂ : (linPortClutter g₂ t₂).isBlk B₂
      · -- B₂ blocks t₂, so insert f₀ B₁ must block t₁!
        have hB₁_blk : (linPortClutter g₁ t₁).isBlk (insert f₀ B₁) := by
          rintro ⟨R₁, hR₁sub, hR₁sum⟩
          apply hB
          have hf₀_not_R₁ : f₀ ∉ R₁ := fun h => (Finset.mem_sdiff.mp (hR₁sub h)).2 (Finset.mem_insert_self _ _)
          refine ⟨R₁.attach.image (fun a => Sum.inl ⟨a.1, fun h => hf₀_not_R₁ (h ▸ a.2)⟩), ?_, ?_⟩
          · intro x hx; rcases Finset.mem_image.mp hx with ⟨⟨f, hf⟩, _, rfl⟩
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
            have hfB₁ : f ∈ B₁ := Finset.mem_image.mpr ⟨⟨f, fun h => hf₀_not_R₁ (h ▸ hf)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
            exact (Finset.mem_sdiff.mp (hR₁sub hf)).2 (Finset.mem_insert_of_mem hfB₁)
          · rw [hsum_two]
            have h1 : (Finset.univ.filter (fun f : {f : E₁ // f ≠ f₀} =>
                Sum.inl f ∈ R₁.attach.image (fun a => (Sum.inl ⟨a.1, fun h => hf₀_not_R₁ (h ▸ a.2)⟩ : {f : E₁ // f ≠ f₀} ⊕ E₂)))).image Subtype.val = R₁ := by
              ext f; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attach, Sum.inl.injEq]
              constructor
              · rintro ⟨⟨f', _⟩, ⟨⟨a, ha⟩, hEq⟩, rfl⟩; exact Subtype.mk.inj hEq ▸ ha
              · intro hf; exact ⟨⟨f, fun h => hf₀_not_R₁ (h ▸ hf)⟩, ⟨⟨f, hf⟩, rfl⟩, rfl⟩
            have h2 : Finset.univ.filter (fun j : E₂ =>
                Sum.inr j ∈ R₁.attach.image (fun a => (Sum.inl ⟨a.1, fun h => hf₀_not_R₁ (h ▸ a.2)⟩ : {f : E₁ // f ≠ f₀} ⊕ E₂))) = ∅ := by
              ext j; simp
            rw [h1, h2]; simp [hR₁sum]
        have herase : (insert f₀ B₁).erase f₀ = B₁ := Finset.erase_insert hf₀_not
        refine ⟨((insert f₀ B₁).erase f₀).attach.image (fun a => Sum.inl ⟨a.1, (Finset.mem_erase.mp a.2).1⟩) ∪ B₂.image Sum.inr,
          ?_, Or.inr ⟨insert f₀ B₁, B₂, hB₁_blk, Finset.mem_insert_self _ _, hB₂, rfl⟩⟩
        intro x hx; rcases Finset.mem_union.mp hx with hx1 | hx2
        · rcases Finset.mem_image.mp hx1 with ⟨⟨f, hf⟩, _, rfl⟩
          rw [herase] at hf
          rcases Finset.mem_image.mp hf with ⟨⟨f', hf'⟩, hf'm, rfl⟩
          exact (Finset.mem_filter.mp hf'm).2
        · rcases Finset.mem_image.mp hx2 with ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2
      · -- B₂ does NOT block t₂, so B₁ itself must block t₁!
        have hR₂_ex : ∃ R₂ ⊆ Finset.univ \ B₂, ∑ j ∈ R₂, g₂ j = t₂ := by
          by_contra hnot; exact hB₂ hnot
        obtain ⟨R₂, hR₂sub, hR₂sum⟩ := hR₂_ex
        have hB₁_blk : (linPortClutter g₁ t₁).isBlk B₁ := by
          rintro ⟨R₁, hR₁sub, hR₁sum⟩
          apply hB
          by_cases hf₀_R₁ : f₀ ∈ R₁
          · refine ⟨(R₁.erase f₀).attach.image (fun a => Sum.inl ⟨a.1, (Finset.mem_erase.mp a.2).1⟩) ∪ R₂.image Sum.inr, ?_, ?_⟩
            · intro x hx; rcases Finset.mem_union.mp hx with hx1 | hx2
              · rcases Finset.mem_image.mp hx1 with ⟨⟨f, hf⟩, _, rfl⟩
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
                exact (Finset.mem_sdiff.mp (hR₁sub (Finset.mem_of_mem_erase hf))).2
                  (Finset.mem_image.mpr ⟨⟨f, (Finset.mem_erase.mp hf).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩)
              · rcases Finset.mem_image.mp hx2 with ⟨j, hj, rfl⟩
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
                exact (Finset.mem_sdiff.mp (hR₂sub hj)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
            · rw [hsum_two]
              have h1 : (Finset.univ.filter (fun f : {f : E₁ // f ≠ f₀} =>
                  Sum.inl f ∈ (R₁.erase f₀).attach.image (fun a => (Sum.inl ⟨a.1, (Finset.mem_erase.mp a.2).1⟩ : {f : E₁ // f ≠ f₀} ⊕ E₂)) ∪ R₂.image Sum.inr)).image Subtype.val =
                  R₁.erase f₀ := by
                ext f; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_attach, Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false]
                constructor
                · rintro ⟨⟨f', _⟩, ⟨⟨a, ha⟩, hEq⟩, rfl⟩; exact Subtype.mk.inj hEq ▸ ha
                · intro hf; exact ⟨⟨f, (Finset.mem_erase.mp hf).1⟩, ⟨⟨f, hf⟩, rfl⟩, rfl⟩
              have h2 : Finset.univ.filter (fun j : E₂ =>
                  Sum.inr j ∈ (R₁.erase f₀).attach.image (fun a => (Sum.inl ⟨a.1, (Finset.mem_erase.mp a.2).1⟩ : {f : E₁ // f ≠ f₀} ⊕ E₂)) ∪ R₂.image Sum.inr) = R₂ := by
                ext j; simp
              rw [h1, h2]
              have hc : ∑ j ∈ R₂, φ (g₂ j) = 1 := by rw [← map_sum, hR₂sum, hφ]
              rw [hc, one_smul, one_smul, hR₂sum, zmod2_add_self_mod, add_comm, Finset.add_sum_erase _ _ hf₀_R₁, hR₁sum]
          · refine ⟨R₁.attach.image (fun a => Sum.inl ⟨a.1, fun h => hf₀_R₁ (h ▸ a.2)⟩), ?_, ?_⟩
            · intro x hx; rcases Finset.mem_image.mp hx with ⟨⟨f, hf⟩, _, rfl⟩
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
              exact (Finset.mem_sdiff.mp (hR₁sub hf)).2
                (Finset.mem_image.mpr ⟨⟨f, fun h => hf₀_R₁ (h ▸ hf)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩)
            · rw [hsum_two]
              have h1 : (Finset.univ.filter (fun f : {f : E₁ // f ≠ f₀} =>
                  Sum.inl f ∈ R₁.attach.image (fun a => (Sum.inl ⟨a.1, fun h => hf₀_R₁ (h ▸ a.2)⟩ : {f : E₁ // f ≠ f₀} ⊕ E₂)))).image Subtype.val = R₁ := by
                ext f; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attach, Sum.inl.injEq]
                constructor
                · rintro ⟨⟨f', _⟩, ⟨⟨a, ha⟩, hEq⟩, rfl⟩; exact Subtype.mk.inj hEq ▸ ha
                · intro hf; exact ⟨⟨f, fun h => hf₀_R₁ (h ▸ hf)⟩, ⟨⟨f, hf⟩, rfl⟩, rfl⟩
              have h2 : Finset.univ.filter (fun j : E₂ =>
                  Sum.inr j ∈ R₁.attach.image (fun a => (Sum.inl ⟨a.1, fun h => hf₀_R₁ (h ▸ a.2)⟩ : {f : E₁ // f ≠ f₀} ⊕ E₂))) = ∅ := by
                ext j; simp
              rw [h1, h2]; simp [hR₁sum]
        refine ⟨B₁.attach.image (fun a => Sum.inl ⟨a.1, fun h => hf₀_not (h ▸ a.2)⟩), ?_,
          Or.inl ⟨B₁, hB₁_blk, hf₀_not, rfl⟩⟩
        intro x hx; rcases Finset.mem_image.mp hx with ⟨⟨f, hf⟩, _, rfl⟩
        rcases Finset.mem_image.mp hf with ⟨⟨f', hf'⟩, hf'm, rfl⟩
        exact (Finset.mem_filter.mp hf'm).2)
    (fun B hB => by
      refine ⟨B, Finset.Subset.refl _, ?_⟩
      rintro ⟨R, hRsub, hRsum⟩
      -- Every recovery R of twoSumCols contains a recovery R' of (P₁.twoSum f₀ P₂), which hits B!
      have hrec_hit : ∀ R', ((linPortClutter g₁ t₁).twoSum f₀ (linPortClutter g₂ t₂)).isRec R' → (R' ∩ B).Nonempty :=
        fun R' hR' => ((linPortClutter g₁ t₁).twoSum f₀ (linPortClutter g₂ t₂)).hit R' B hR' hB
      -- Extract R' ⊆ R from hRsum (same 5 lines as forward direction)
      rw [hsum_two R, Prod.mk.injEq] at hRsum
      rcases hRsum with ⟨h1, h2⟩
      set R₁ : Finset E₁ := (Finset.univ.filter (fun f : {f : E₁ // f ≠ f₀} => Sum.inl f ∈ R)).image Subtype.val
      set R₂ : Finset E₂ := Finset.univ.filter (fun j : E₂ => Sum.inr j ∈ R)
      set c : ZMod 2 := ∑ j ∈ R₂, φ (g₂ j)
      have hf₀_not : f₀ ∉ R₁ := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨⟨f, hf⟩, _, heq⟩; exact hf heq
      have hR'_ex : ∃ R' ⊆ R, ((linPortClutter g₁ t₁).twoSum f₀ (linPortClutter g₂ t₂)).isRec R' := by
        rcases zmod2_zero_or_one c with hc0 | hc1
        · rw [hc0, zero_smul, add_zero] at h1
          refine ⟨R₁.attach.image (fun a => Sum.inl ⟨a.1, fun h => hf₀_not (h ▸ a.2)⟩), ?_, Or.inl ⟨R₁, h1, hf₀_not, rfl⟩⟩
          intro x hx; rcases Finset.mem_image.mp hx with ⟨⟨f, hf⟩, _, rfl⟩
          rcases Finset.mem_image.mp hf with ⟨⟨f', _⟩, hf'm, rfl⟩; exact (Finset.mem_filter.mp hf'm).2
        · rw [hc1, one_smul] at h1 h2
          have hR₂_rec : ∑ j ∈ R₂, g₂ j = t₂ := by
            have := congrArg (· + t₂) h2; simpa [add_assoc, zmod2_add_self_mod] using this
          have hR₁_rec : ∑ f ∈ insert f₀ R₁, g₁ f = t₁ := by rw [Finset.sum_insert hf₀_not, add_comm]; exact h1
          have herase : (insert f₀ R₁).erase f₀ = R₁ := Finset.erase_insert hf₀_not
          refine ⟨((insert f₀ R₁).erase f₀).attach.image (fun a => Sum.inl ⟨a.1, (Finset.mem_erase.mp a.2).1⟩) ∪ R₂.image Sum.inr,
            ?_, Or.inr ⟨insert f₀ R₁, R₂, hR₁_rec, Finset.mem_insert_self _ _, hR₂_rec, rfl⟩⟩
          intro x hx; rcases Finset.mem_union.mp hx with hx1 | hx2
          · rcases Finset.mem_image.mp hx1 with ⟨⟨f, hf⟩, _, rfl⟩
            rw [herase] at hf; rcases Finset.mem_image.mp hf with ⟨⟨f', _⟩, hf'm, rfl⟩; exact (Finset.mem_filter.mp hf'm).2
          · rcases Finset.mem_image.mp hx2 with ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2
      obtain ⟨R', hR'sub, hR'rec⟩ := hR'_ex
      obtain ⟨x, hx⟩ := hrec_hit R' hR'rec
      rw [Finset.mem_inter] at hx
      exact (Finset.mem_sdiff.mp (hRsub (hR'sub hx.1))).2 hx.2)
  intro hrec
  have hrec₁ : ∃ S, (linPortClutter g₁ t₁).isRec S := by
    obtain ⟨_, h⟩ := heq.2.2.2 hrec
    rcases h with ⟨R, hR, _⟩ | ⟨R, _, hR, _⟩ <;> exact ⟨R, hR⟩
  exact heq.2.2.1.mpr (ideal_closure_two_sum (linPortClutter g₁ t₁) f₀ (linPortClutter g₂ t₂)
    hrec₁ hrec₂ (hI₁ hrec₁) (hI₂ hrec₂))

/-- **Proposition 2, Part 3 (Unconditional `w*` Multiplicativity on Binary Linear `fullSubstCols`):** -/
theorem wStar_fullSubstCols_mul {E₁ E₂ V₁ V₂ : Type*} [Fintype E₁] [DecidableEq E₁]
    [Fintype E₂] [DecidableEq E₂]
    [AddCommGroup V₁] [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    (g₁ : E₁ → V₁) (t₁ : V₁) (g₂ : E₂ → V₂) (t₂ : V₂)
    (φ : V₂ →ₗ[ZMod 2] ZMod 2) (hφ : φ t₂ = 1)
    (hrec₁ : ∃ R₁ : Finset E₁, ∑ a ∈ R₁, g₁ a = t₁)
    (hrec₂ : ∃ R₂ : Finset E₂, ∑ j ∈ R₂, g₂ j = t₂)
    (hblk₂ : ∃ B₂ : Finset E₂, (linPortClutter g₂ t₂).isBlk B₂) :
    (linPortClutter (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0)).wStar (fun _ => 1) =
      (linPortClutter g₁ t₁).wStar (fun _ => 1) * (linPortClutter g₂ t₂).wStar (fun _ => 1) := by
  -- Bridge linPortClutter (fullSubstCols ...) to (linPortClutter g₁ t₁).fullSubst (linPortClutter g₂ t₂)
  have heq := PortClutter.ideal_iff_of_equiv (linPortClutter (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0))
    ((linPortClutter g₁ t₁).fullSubst (linPortClutter g₂ t₂))
    (fun S hS => by
      dsimp only [linPortClutter] at hS
      rw [fullSubstCols_recovery_iff g₁ t₁ g₂ t₂ φ hφ S] at hS
      rcases hS with ⟨h1, h2⟩
      let S₁ : Finset E₁ := Finset.univ.filter (fun a => (∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ S), φ (g₂ j)) = 1)
      let S₂ : E₁ → Finset E₂ := fun a => Finset.univ.filter (fun j => (a, j) ∈ S)
      refine ⟨S₁.biUnion (fun a => (S₂ a).image (fun j => (a, j))), ?_, ⟨S₁, S₂, ?_, ?_, rfl⟩⟩
      · intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨a, _, hj⟩
        rcases Finset.mem_image.mp hj with ⟨j, hj', rfl⟩; exact (Finset.mem_filter.mp hj').2
      · change ∑ a ∈ S₁, g₁ a = t₁
        rw [← h1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        rcases zmod2_zero_or_one (∑ j ∈ S₂ a, φ (g₂ j)) with h0 | h1'
        · have h0' : (∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ S), φ (g₂ j)) = 0 := h0
          dsimp only; rw [h0']; simp
        · have h1'' : (∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ S), φ (g₂ j)) = 1 := h1'
          dsimp only; rw [h1'']; simp
      · intro a ha; have ha1 := (Finset.mem_filter.mp ha).2
        change ∑ j ∈ S₂ a, g₂ j = t₂
        have := h2 a; dsimp only at this; rw [ha1, one_smul] at this; exact this)
    (fun S ⟨S₁, S₂, hS₁, hS₂, hSeq⟩ => by
      refine ⟨S, Finset.Subset.refl _, ?_⟩
      change ∑ p ∈ S, fullSubstCols g₁ g₂ t₂ φ p = (t₁, 0)
      rw [hSeq, fullSubstCols_recovery_iff g₁ t₁ g₂ t₂ φ hφ]
      have hslice : ∀ a : E₁, Finset.univ.filter (fun j => (a, j) ∈ S₁.biUnion (fun a => (S₂ a).image (fun j => (a, j)))) =
          if a ∈ S₁ then S₂ a else ∅ := by
        intro a; ext j; by_cases ha : a ∈ S₁ <;> simp [ha]
      have hc : ∀ a : E₁, (∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ S₁.biUnion (fun a => (S₂ a).image (fun j => (a, j)))), φ (g₂ j)) =
          if a ∈ S₁ then 1 else 0 := by
        intro a; rw [hslice a]; split_ifs with ha
        · rw [← map_sum, hS₂ a ha, hφ]
        · simp
      constructor
      · dsimp only; simp_rw [hc, ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun a : E₁ => a ∈ S₁) = S₁ := by ext a; simp
        rw [hf]; exact hS₁
      · intro a; dsimp only; rw [hc a, hslice a]; split_ifs with ha
        · rw [one_smul]; exact hS₂ a ha
        · simp)
    (fun B hB => by
      dsimp only [linPortClutter] at hB
      rw [fullSubstCols_blocker_iff g₁ t₁ g₂ t₂ φ hφ B] at hB
      dsimp only at hB
      let B₁ : Finset E₁ := Finset.univ.filter (fun a => (linPortClutter g₂ t₂).isBlk (Finset.univ.filter (fun j => (a, j) ∈ B)))
      let B₂ : E₁ → Finset E₂ := fun a => Finset.univ.filter (fun j => (a, j) ∈ B)
      have hB₁_blk : (linPortClutter g₁ t₁).isBlk B₁ := by
        rintro ⟨R₁, hR₁sub, hR₁sum⟩; apply hB
        refine ⟨R₁, fun a ha => ?_, hR₁sum⟩
        have := hR₁sub ha; simpa [B₁, linPortClutter] using this
      refine ⟨B₁.biUnion (fun a => (B₂ a).image (fun j => (a, j))), ?_, ⟨B₁, B₂, hB₁_blk, fun a ha => (Finset.mem_filter.mp ha).2, rfl⟩⟩
      intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨a, _, hj⟩
      rcases Finset.mem_image.mp hj with ⟨j, hj', rfl⟩; exact (Finset.mem_filter.mp hj').2)
    (fun B ⟨B₁, B₂, hB₁, hB₂, hBeq⟩ => by
      refine ⟨B, Finset.Subset.refl _, ?_⟩
      change ¬ ∃ R ⊆ Finset.univ \ B, ∑ p ∈ R, fullSubstCols g₁ g₂ t₂ φ p = (t₁, 0)
      rw [hBeq, fullSubstCols_blocker_iff g₁ t₁ g₂ t₂ φ hφ]
      dsimp only
      rintro ⟨R₁, hR₁sub, hR₁sum⟩
      apply hB₁
      refine ⟨R₁, fun a ha => Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun haB₁ => ?_⟩, hR₁sum⟩
      have hnot := (Finset.mem_sdiff.mp (hR₁sub ha)).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      have hslice : Finset.univ.filter (fun j => (a, j) ∈ B₁.biUnion (fun a => (B₂ a).image (fun j => (a, j)))) = B₂ a := by
        ext j; simp [haB₁]
      rw [hslice] at hnot
      exact hB₂ a haB₁ hnot)
  rw [heq.2.1 (fun _ => 1) (fun _ => zero_le_one)]
  exact wStar_fullSubst_mul_unconditional (linPortClutter g₁ t₁) (linPortClutter g₂ t₂) hrec₁ hrec₂ hblk₂

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport
