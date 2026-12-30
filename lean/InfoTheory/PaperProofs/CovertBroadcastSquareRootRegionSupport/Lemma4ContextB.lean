import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.Lemma4Y2Markov
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.Lemma4IZDiff
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.Lemma4CtxMarg

open scoped BigOperators Topology
open InfoTheory Bridge

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section Lemma4

variable {T X Y1 Y2 Z : Type*} [Fintype T] [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- Product-marginalization helper for `lemma4_ctx_out1`:
    fixing `y1 i = y1i` and `vecPref i.2.le y2 = y2p` and summing over `(y1, y2)` gives
    `W1.trans (x i) y1i * ((dmcComp W1 M).power i.1).trans (vecPref i.2.le x) y2p`. -/
private lemma dmc_power_y1coord_y2pref [DecidableEq Y1] [DecidableEq Y2]
    (W1 : DMC X Y1) (M : DMC Y1 Y2) {n : ℕ} (i : Fin n)
    (x : Fin n → X) (y1i : Y1) (y2p : Fin i.1 → Y2) :
    (∑ y1 : Fin n → Y1, ∑ y2 : Fin n → Y2,
      if vecPref i.2.le y2 = y2p ∧ y1 i = y1i then
        (W1.power n).trans x y1 * (M.power n).trans y1 y2 else 0) =
    W1.trans (x i) y1i * ((dmcComp W1 M).power i.1).trans (vecPref i.2.le x) y2p := by
  classical
  -- Rewrite as a single sum over `p : Fin n → Y1 × Y2` via `Equiv.piProdEquiv`? Even simpler: `Fintype.prod_sum` on `y1` then `y2`!
  let f1 : (Fin n → Y2) → Fin n → Y1 → ℝ := fun y2 j v1 =>
    if j = i then (if v1 = y1i then W1.trans (x j) v1 * M.trans v1 (y2 j) else 0)
    else W1.trans (x j) v1 * M.trans v1 (y2 j)
  have hsum_y1 : ∀ y2 : Fin n → Y2,
      (∑ y1 : Fin n → Y1, if y1 i = y1i then (W1.power n).trans x y1 * (M.power n).trans y1 y2 else 0) =
      ∏ j : Fin n, if j = i then W1.trans (x i) y1i * M.trans y1i (y2 i) else (dmcComp W1 M).trans (x j) (y2 j) := fun y2 => by
    have ht : ∀ y1 : Fin n → Y1,
        (if y1 i = y1i then (W1.power n).trans x y1 * (M.power n).trans y1 y2 else 0) =
        ∏ j : Fin n, f1 y2 j (y1 j) := fun y1 => by
      by_cases h : y1 i = y1i
      · rw [if_pos h]
        simp only [DMC.power, ← Finset.prod_mul_distrib, f1]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · subst hj; simp [h]
        · simp [hj]
      · rw [if_neg h]; symm
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [f1, h]
    simp_rw [ht]
    rw [← Fintype.prod_sum (f1 y2)]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [f1]
    by_cases hj : j = i
    · subst hj; simp
    · simp only [hj, ↓reduceIte]; rfl
  have hstep1 : (∑ y1 : Fin n → Y1, ∑ y2 : Fin n → Y2,
      if vecPref i.2.le y2 = y2p ∧ y1 i = y1i then (W1.power n).trans x y1 * (M.power n).trans y1 y2 else 0) =
      ∑ y2 : Fin n → Y2, if vecPref i.2.le y2 = y2p then
        ∏ j : Fin n, (if j = i then W1.trans (x i) y1i * M.trans y1i (y2 i) else (dmcComp W1 M).trans (x j) (y2 j)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y2 _ => ?_
    by_cases hp : vecPref i.2.le y2 = y2p
    · rw [if_pos hp, ← hsum_y1 y2]
      refine Finset.sum_congr rfl fun y1 _ => by simp [hp]
    · rw [if_neg hp]
      exact Finset.sum_eq_zero fun y1 _ => by simp [hp]
  rw [hstep1]
  let f2 : Fin n → Y2 → ℝ := fun j v2 =>
    if h : j.1 < i.1 then (if v2 = y2p ⟨j.1, h⟩ then (dmcComp W1 M).trans (x j) v2 else 0)
    else if j = i then W1.trans (x i) y1i * M.trans y1i v2
    else (dmcComp W1 M).trans (x j) v2
  have ht2 : ∀ y2 : Fin n → Y2,
      (if vecPref i.2.le y2 = y2p then
        ∏ j : Fin n, (if j = i then W1.trans (x i) y1i * M.trans y1i (y2 i) else (dmcComp W1 M).trans (x j) (y2 j)) else 0) =
      ∏ j : Fin n, f2 j (y2 j) := fun y2 => by
    by_cases hp : vecPref i.2.le y2 = y2p
    · rw [if_pos hp]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [f2]
      by_cases hlt : j.1 < i.1
      · have hne : j ≠ i := fun h => absurd (congrArg Fin.val h) (Nat.ne_of_lt hlt)
        have hval : y2 j = y2p ⟨j.1, hlt⟩ := congrFun hp ⟨j.1, hlt⟩
        simp only [hlt, ↓reduceDIte, hne, ↓reduceIte, hval]
      · simp only [hlt, ↓reduceDIte]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
    · rw [if_neg hp]
      have hne : ∃ j : Fin i.1, y2 ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2.le⟩ ≠ y2p j := by
        by_contra hall; push Not at hall; exact hp (funext hall)
      obtain ⟨j0, hj0⟩ := hne
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨j0.1, Nat.lt_of_lt_of_le j0.2 i.2.le⟩ : Fin n)) ?_
      simp only [f2, j0.2, ↓reduceDIte, hj0, ↓reduceIte]
  simp_rw [ht2]
  rw [← Fintype.prod_sum f2]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => j.1 < i.1), mul_comm]
  congr 1
  · rw [Finset.prod_eq_single i]
    · simp only [f2, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, ← Finset.mul_sum, M.sum_one, mul_one]
    · intro j hj hji
      have hnj := (Finset.mem_filter.mp hj).2
      simp only [f2, hnj, ↓reduceDIte, hji, ↓reduceIte]
      exact (dmcComp W1 M).sum_one (x j)
    · intro hi; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.lt_irrefl i.1⟩) hi
  · simp only [DMC.power, vecPref]
    refine Finset.prod_bij (fun (j : Fin n) hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j1 _ j2 _ h => Fin.ext (Fin.mk.inj h))
      (fun j _ => ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 i.2.le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
      (fun j hj => by
        have hji := (Finset.mem_filter.mp hj).2
        simp only [f2, hji, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte])

lemma lemma4_ctx_out1
    (W1 : DMC X Y1) (M : DMC Y1 Y2) (WZ : DMC X Z) (x0 : X)
    {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) (i : Fin n) :
    let P := lemma4CoupledLaw W1 M WZ P_TX
    let P_ctx := lemma4CtxDist (dmcComp W1 M) WZ P_TX
    (∑ ab : (T × (Fin i.1 → Y2)) × (Fin (n - (i.1 + 1)) → Z),
      ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.1 i)).map fun p => (p.1, p.2.1)).pmf ab *
        klNats (condDistSnd ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.1 i)).map fun p => ((p.1, p.2.1), p.2.2)) ab) (dmcRow W1 x0)) =
    ∑ tu : T × ContextOut Y2 Z n i, ((P_ctx i).map Prod.fst).pmf tu * divFunc W1 x0 (condDistSnd (P_ctx i) tu) := by
  classical
  intro P P_ctx
  let eCtx := lemma4CtxEquiv T Y2 Z i
  have hctx_marg := lemma4_ctx_marg W1 M WZ P_TX i
  refine Fintype.sum_equiv eCtx _ _ fun ab => ?_
  rw [hctx_marg (eCtx ab), eCtx.symm_apply_apply]
  by_cases hp : ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.1 i)).map fun p => (p.1, p.2.1)).pmf ab ≤ 0
  · have hp0 := le_antisymm hp ((ProbDist.map _ _).nonneg _)
    rw [hp0, zero_mul, zero_mul]
  · push Not at hp
    congr 1; unfold divFunc; congr 1
    apply probDist_ext; intro y1i
    have hfst1 : (((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.1 i)).map fun p => ((p.1, p.2.1), p.2.2)).map Prod.fst) =
        ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.1 i)).map fun p => (p.1, p.2.1)) := by
      rw [probDist_map_map]; rfl
    have hp1 : 0 < (((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.1 i)).map fun p => ((p.1, p.2.1), p.2.2)).map Prod.fst).pmf ab := by
      rwa [hfst1]
    have hp2 : 0 < ((P_ctx i).map Prod.fst).pmf (eCtx ab) := by rw [hctx_marg, eCtx.symm_apply_apply]; exact hp
    rw [condDistSnd_pmf _ ab hp1 y1i, hfst1]
    simp only [outDist_pmf]
    have hcd2 : ∀ xk : X, (condDistSnd (P_ctx i) (eCtx ab)).pmf xk * W1.trans xk y1i =
        ((P_ctx i).pmf (eCtx ab, xk) * W1.trans xk y1i) / ((P_ctx i).map Prod.fst).pmf (eCtx ab) := fun xk => by
      rw [condDistSnd_pmf _ (eCtx ab) hp2 xk]; ring
    simp_rw [hcd2, ← Finset.sum_div]
    rw [hctx_marg (eCtx ab), eCtx.symm_apply_apply]
    congr 1
    rcases ab with ⟨⟨t, y2p⟩, zs⟩
    have he : eCtx ((t, y2p), zs) = (t, (y2p, zs)) := rfl
    rw [he, probDist_map_map]
    simp only [Function.comp_apply, ProbDist.map, Fintype.sum_prod_type, P, lemma4CoupledLaw, P_ctx, lemma4CtxDist]
    have hrhs_coll : (∑ xk : X, (∑ x : Fin n → X, if x i = xk then P_TX.pmf (t, x) * (contextDMC (dmcComp W1 M) WZ i).trans x (y2p, zs) else 0) * W1.trans xk y1i) =
        ∑ x : Fin n → X, P_TX.pmf (t, x) * (contextDMC (dmcComp W1 M) WZ i).trans x (y2p, zs) * W1.trans (x i) y1i := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (x i)]
      · simp
      · intro xk _ hxk; simp [Ne.symm hxk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrhs_coll, Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl fun x _ => ?_
      have hfactor : (∑ y1 : Fin n → Y1, ∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
          if (((t, vecPref i.2.le y2), vecSuff (i.1 + 1) z), y1 i) = (((t, y2p), zs), y1i) then
            P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
          P_TX.pmf (t, x) *
            (∑ y1 : Fin n → Y1, ∑ y2 : Fin n → Y2,
              if vecPref i.2.le y2 = y2p ∧ y1 i = y1i then (W1.power n).trans x y1 * (M.power n).trans y1 y2 else 0) *
            (∑ z : Fin n → Z, if vecSuff (i.1 + 1) z = zs then (WZ.power n).trans x z else 0) := by
        have h1 : ∀ (y1 : Fin n → Y1) (y2 : Fin n → Y2),
            (∑ z : Fin n → Z,
              if (((t, vecPref i.2.le y2), vecSuff (i.1 + 1) z), y1 i) = (((t, y2p), zs), y1i) then
                P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
            (P_TX.pmf (t, x) * (if vecPref i.2.le y2 = y2p ∧ y1 i = y1i then (W1.power n).trans x y1 * (M.power n).trans y1 y2 else 0)) *
              (∑ z : Fin n → Z, if vecSuff (i.1 + 1) z = zs then (WZ.power n).trans x z else 0) := fun y1 y2 => by
          by_cases h12 : vecPref i.2.le y2 = y2p ∧ y1 i = y1i
          · rw [if_pos h12, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hzs : vecSuff (i.1 + 1) z = zs
            · rw [if_pos (by simp [h12.1, h12.2, hzs]), if_pos hzs]; ring
            · rw [if_neg (fun h => hzs (congrArg (fun q => q.1.2) h)), if_neg hzs, mul_zero]
          · rw [if_neg h12, mul_zero, zero_mul]
            exact Finset.sum_eq_zero fun z _ => if_neg fun h => h12
              ⟨congrArg (fun q => q.1.1.2) h, congrArg Prod.snd h⟩
        simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hfactor, dmc_power_y1coord_y2pref, dmc_power_sum_vecSuff]
      simp only [contextDMC, DMC.power, vecPref]; ring
    · intro t' _ ht'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ht']
    · intro h; exact absurd (Finset.mem_univ _) h

lemma lemma4_ctx_out2
    (W1 : DMC X Y1) (M : DMC Y1 Y2) (WZ : DMC X Z) (x0 : X)
    {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) (i : Fin n) :
    let P := lemma4CoupledLaw W1 M WZ P_TX
    let P_ctx := lemma4CtxDist (dmcComp W1 M) WZ P_TX
    (∑ ab : (T × (Fin i.1 → Y2)) × (Fin (n - (i.1 + 1)) → Z),
      ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.2.1 i)).map fun p => (p.1, p.2.1)).pmf ab *
        klNats (condDistSnd ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.2.1 i)).map fun p => ((p.1, p.2.1), p.2.2)) ab) (dmcRow (dmcComp W1 M) x0)) =
    ∑ tu : T × ContextOut Y2 Z n i, ((P_ctx i).map Prod.fst).pmf tu * divFunc (dmcComp W1 M) x0 (condDistSnd (P_ctx i) tu) := by
  classical
  intro P P_ctx
  let eCtx := lemma4CtxEquiv T Y2 Z i
  have hctx_marg := lemma4_ctx_marg W1 M WZ P_TX i
  have hmarg_eq : ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.2.1 i)).map fun p => (p.1, p.2.1)) =
      ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.1 i)).map fun p => (p.1, p.2.1)) := by
    rw [probDist_map_map, probDist_map_map]; rfl
  rw [hmarg_eq]
  refine Fintype.sum_equiv eCtx _ _ fun ab => ?_
  rw [hctx_marg (eCtx ab), eCtx.symm_apply_apply]
  by_cases hp : ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.1 i)).map fun p => (p.1, p.2.1)).pmf ab ≤ 0
  · have hp0 := le_antisymm hp ((ProbDist.map _ _).nonneg _)
    rw [hp0, zero_mul, zero_mul]
  · push Not at hp
    congr 1; unfold divFunc; congr 1
    apply probDist_ext; intro y2i
    have hfst1 : (((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.2.1 i)).map fun p => ((p.1, p.2.1), p.2.2)).map Prod.fst) =
        ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.1 i)).map fun p => (p.1, p.2.1)) := by
      rw [probDist_map_map, probDist_map_map, probDist_map_map]; rfl
    have hp1 : 0 < (((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.2.1 i)).map fun p => ((p.1, p.2.1), p.2.2)).map Prod.fst).pmf ab := by
      rwa [hfst1]
    have hp2 : 0 < ((P_ctx i).map Prod.fst).pmf (eCtx ab) := by rw [hctx_marg, eCtx.symm_apply_apply]; exact hp
    rw [condDistSnd_pmf _ ab hp1 y2i, hfst1]
    simp only [outDist_pmf]
    have hcd2 : ∀ xk : X, (condDistSnd (P_ctx i) (eCtx ab)).pmf xk * (dmcComp W1 M).trans xk y2i =
        ((P_ctx i).pmf (eCtx ab, xk) * (dmcComp W1 M).trans xk y2i) / ((P_ctx i).map Prod.fst).pmf (eCtx ab) := fun xk => by
      rw [condDistSnd_pmf _ (eCtx ab) hp2 xk]; ring
    simp_rw [hcd2, ← Finset.sum_div]
    rw [hctx_marg (eCtx ab), eCtx.symm_apply_apply]
    congr 1
    rcases ab with ⟨⟨t, y2p⟩, zs⟩
    have he : eCtx ((t, y2p), zs) = (t, (y2p, zs)) := rfl
    rw [he, probDist_map_map]
    simp only [Function.comp_apply, ProbDist.map, Fintype.sum_prod_type, P, lemma4CoupledLaw, P_ctx, lemma4CtxDist]
    have hrhs_coll : (∑ xk : X, (∑ x : Fin n → X, if x i = xk then P_TX.pmf (t, x) * (contextDMC (dmcComp W1 M) WZ i).trans x (y2p, zs) else 0) * (dmcComp W1 M).trans xk y2i) =
        ∑ x : Fin n → X, P_TX.pmf (t, x) * (contextDMC (dmcComp W1 M) WZ i).trans x (y2p, zs) * (dmcComp W1 M).trans (x i) y2i := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (x i)]
      · simp
      · intro xk _ hxk; simp [Ne.symm hxk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrhs_coll, Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl fun x _ => ?_
      have hlhs : (∑ y1 : Fin n → Y1, ∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
          if (((t, vecPref i.2.le y2), vecSuff (i.1 + 1) z), y2 i) = (((t, y2p), zs), y2i) then
            P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
          P_TX.pmf (t, x) *
            (∑ y2 : Fin n → Y2, if vecPref i.2.le y2 = y2p ∧ y2 i = y2i then ((dmcComp W1 M).power n).trans x y2 else 0) *
            (∑ z : Fin n → Z, if vecSuff (i.1 + 1) z = zs then (WZ.power n).trans x z else 0) := by
        rw [Finset.sum_comm]
        have h2 : ∀ y2 : Fin n → Y2, (∑ y1 : Fin n → Y1, ∑ z : Fin n → Z,
            if (((t, vecPref i.2.le y2), vecSuff (i.1 + 1) z), y2 i) = (((t, y2p), zs), y2i) then
              P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
            (if vecPref i.2.le y2 = y2p ∧ y2 i = y2i then P_TX.pmf (t, x) * ((dmcComp W1 M).power n).trans x y2 else 0) *
            (∑ z : Fin n → Z, if vecSuff (i.1 + 1) z = zs then (WZ.power n).trans x z else 0) := fun y2 => by
          rw [Finset.sum_comm]
          have h3 : ∀ z : Fin n → Z, (∑ y1 : Fin n → Y1,
              if (((t, vecPref i.2.le y2), vecSuff (i.1 + 1) z), y2 i) = (((t, y2p), zs), y2i) then
                P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
              (if vecPref i.2.le y2 = y2p ∧ y2 i = y2i then P_TX.pmf (t, x) * ((dmcComp W1 M).power n).trans x y2 else 0) *
              (if vecSuff (i.1 + 1) z = zs then (WZ.power n).trans x z else 0) := fun z => by
            by_cases h2p : vecPref i.2.le y2 = y2p ∧ y2 i = y2i
            · by_cases hzs : vecSuff (i.1 + 1) z = zs
              · have heq : (((t, vecPref i.2.le y2), vecSuff (i.1 + 1) z), y2 i) = (((t, y2p), zs), y2i) := by
                  rw [h2p.1, h2p.2, hzs]
                rw [if_pos h2p, if_pos hzs]; simp_rw [if_pos heq]
                have h4 : ∀ y1, P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z =
                    (P_TX.pmf (t, x) * (WZ.power n).trans x z) * ((W1.power n).trans x y1 * (M.power n).trans y1 y2) := fun _ => by ring
                simp_rw [h4, ← Finset.mul_sum, dmc_power_comp_sum]; ring
              · have hne : (((t, vecPref i.2.le y2), vecSuff (i.1 + 1) z), y2 i) ≠ (((t, y2p), zs), y2i) :=
                  fun h => hzs (Prod.mk.inj (Prod.mk.inj h).1).2
                rw [if_neg hzs, mul_zero]; simp_rw [if_neg hne, Finset.sum_const_zero]
            · have hne : (((t, vecPref i.2.le y2), vecSuff (i.1 + 1) z), y2 i) ≠ (((t, y2p), zs), y2i) :=
                fun h => h2p ⟨(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).1).2, (Prod.mk.inj h).2⟩
              rw [if_neg h2p, zero_mul]; simp_rw [if_neg hne, Finset.sum_const_zero]
          simp_rw [h3, ← Finset.mul_sum]
        simp_rw [h2, ← Finset.sum_mul]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y2 _ => by split_ifs <;> ring
      rw [hlhs, dmc_power_sum_vecPref_coord, dmc_power_sum_vecSuff]
      simp only [contextDMC, DMC.power, vecPref]; ring
    · intro t' _ ht'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ht']
    · intro h; exact absurd (Finset.mem_univ _) h

end Lemma4

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
