import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.DmcPowerMarginal

open scoped BigOperators Topology
open InfoTheory

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section Lemma4

variable {T X Y1 Y2 Z : Type*} [Fintype T] [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

lemma lemma4_ctx_marg
    (W1 : DMC X Y1) (M : DMC Y1 Y2) (WZ : DMC X Z)
    {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) (i : Fin n) (tu : T × ContextOut Y2 Z n i) :
    let P := lemma4CoupledLaw W1 M WZ P_TX
    let P_ctx := lemma4CtxDist (dmcComp W1 M) WZ P_TX
    ((P_ctx i).map Prod.fst).pmf tu =
    ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.1 i)).map fun p => (p.1, p.2.1)).pmf ((lemma4CtxEquiv T Y2 Z i).symm tu) := by
  classical
  intro P P_ctx
  let eCtx := lemma4CtxEquiv T Y2 Z i
  change ((P_ctx i).map Prod.fst).pmf tu = ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.1 i)).map fun p => (p.1, p.2.1)).pmf (eCtx.symm tu)
  rcases tu with ⟨t, ⟨y2p, zs⟩⟩
  have h1 : ((P_ctx i).map Prod.fst).pmf (t, (y2p, zs)) =
      ∑ x : Fin n → X, P_TX.pmf (t, x) * (contextDMC (dmcComp W1 M) WZ i).trans x (y2p, zs) := by
    rw [← fst_pmf_eq_map]; simp only [ProbDist.fst, P_ctx, lemma4CtxDist]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by simp
  rw [h1, probDist_map_map]
  have he : eCtx.symm (t, (y2p, zs)) = ((t, y2p), zs) := rfl
  rw [he]
  simp only [Function.comp_apply, ProbDist.map, Fintype.sum_prod_type, P, lemma4CoupledLaw]
  rw [Finset.sum_eq_single t]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have hrhs_y1 : (∑ y1 : Fin n → Y1, ∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
        if ((t, vecPref i.2.le y2), vecSuff (i.1 + 1) z) = ((t, y2p), zs) then
          P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
        P_TX.pmf (t, x) *
          (∑ y2 : Fin n → Y2, if vecPref i.2.le y2 = y2p then ((dmcComp W1 M).power n).trans x y2 else 0) *
          (∑ z : Fin n → Z, if vecSuff (i.1 + 1) z = zs then (WZ.power n).trans x z else 0) := by
      rw [Finset.sum_comm]
      have h2 : ∀ y2 : Fin n → Y2, (∑ y1 : Fin n → Y1, ∑ z : Fin n → Z,
          if ((t, vecPref i.2.le y2), vecSuff (i.1 + 1) z) = ((t, y2p), zs) then
            P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
          (if vecPref i.2.le y2 = y2p then P_TX.pmf (t, x) * ((dmcComp W1 M).power n).trans x y2 else 0) *
          (∑ z : Fin n → Z, if vecSuff (i.1 + 1) z = zs then (WZ.power n).trans x z else 0) := fun y2 => by
        rw [Finset.sum_comm]
        have h3 : ∀ z : Fin n → Z, (∑ y1 : Fin n → Y1,
            if ((t, vecPref i.2.le y2), vecSuff (i.1 + 1) z) = ((t, y2p), zs) then
              P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
            (if vecPref i.2.le y2 = y2p then P_TX.pmf (t, x) * ((dmcComp W1 M).power n).trans x y2 else 0) *
            (if vecSuff (i.1 + 1) z = zs then (WZ.power n).trans x z else 0) := fun z => by
          by_cases h2p : vecPref i.2.le y2 = y2p
          · by_cases hzs : vecSuff (i.1 + 1) z = zs
            · have heq : ((t, vecPref i.2.le y2), vecSuff (i.1 + 1) z) = ((t, y2p), zs) := by rw [h2p, hzs]
              rw [if_pos h2p, if_pos hzs]; simp_rw [if_pos heq]
              have h4 : ∀ y1, P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z =
                  (P_TX.pmf (t, x) * (WZ.power n).trans x z) * ((W1.power n).trans x y1 * (M.power n).trans y1 y2) := fun _ => by ring
              simp_rw [h4, ← Finset.mul_sum, dmc_power_comp_sum]; ring
            · have hne : ((t, vecPref i.2.le y2), vecSuff (i.1 + 1) z) ≠ ((t, y2p), zs) :=
                fun h => hzs (Prod.mk.inj h).2
              rw [if_neg hzs, mul_zero]; simp_rw [if_neg hne, Finset.sum_const_zero]
          · have hne : ((t, vecPref i.2.le y2), vecSuff (i.1 + 1) z) ≠ ((t, y2p), zs) :=
              fun h => h2p (Prod.mk.inj (Prod.mk.inj h).1).2
            rw [if_neg h2p, zero_mul]; simp_rw [if_neg hne, Finset.sum_const_zero]
        simp_rw [h3, ← Finset.mul_sum]
      simp_rw [h2, ← Finset.sum_mul]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y2 _ => by split_ifs <;> ring
    rw [hrhs_y1, dmc_power_sum_vecPref, dmc_power_sum_vecSuff, mul_assoc]
    rfl
  · intro t' _ ht'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ht']
  · intro h; exact absurd (Finset.mem_univ _) h

end Lemma4

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
