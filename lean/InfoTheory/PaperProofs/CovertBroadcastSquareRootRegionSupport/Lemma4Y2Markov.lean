import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.DmcPowerMarginal

open scoped BigOperators Topology
open InfoTheory

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section Lemma4

variable {T X Y1 Y2 Z : Type*} [Fintype T] [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

lemma lemma4_Y2_pref_markov
    (W1 : DMC X Y1) (M : DMC Y1 Y2) (WZ : DMC X Z)
    {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) (i : Fin n) :
    let P := lemma4CoupledLaw W1 M WZ P_TX
    condMI (P.map fun q => ((q.1, vecPref i.2.le q.2.2.1), vecPref i.2.le q.2.2.2.1, q.2.2.1 i)) = 0 := by
  classical
  intro P
  rw [← condMI_symm]
  let PAB : ProbDist ((T × (Fin i.1 → Y1)) × Y1) :=
    P.map fun q => ((q.1, vecPref i.2.le q.2.2.1), q.2.2.1 i)
  let Mp : DMC (T × (Fin i.1 → Y1)) (Fin i.1 → Y2) :=
    { trans := fun a y2p => (M.power i.1).trans a.2 y2p
      nonneg := fun a y2p => (M.power i.1).nonneg _ _
      sum_one := fun a => (M.power i.1).sum_one _ }
  have hmk : ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.1), vecPref i.2.le q.2.2.2.1, q.2.2.1 i)).map fun p => (p.1, p.2.2, p.2.1)) =
      { pmf := fun p => PAB.pmf (p.1, p.2.1) * Mp.trans p.1 p.2.2
        nonneg := fun p => mul_nonneg (PAB.nonneg _) (Mp.nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          have h1 : ∀ a, (∑ p : Y1 × (Fin i.1 → Y2), PAB.pmf (a, p.1) * Mp.trans a p.2) = ∑ y1, PAB.pmf (a, y1) := fun a => by
            rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, Mp.sum_one, mul_one]
          simp_rw [h1]; rw [← Fintype.sum_prod_type]; exact PAB.sum_one } := by
    rw [probDist_map_map]
    apply probDist_ext; rintro ⟨a, y1i, y2p⟩
    simp only [PAB, Mp, Function.comp_apply, ProbDist.map, Fintype.sum_prod_type, P, lemma4CoupledLaw]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y1 _ => ?_
    by_cases hc : ((t, vecPref i.2.le y1), y1 i) = (a, y1i)
    · have ha2 : vecPref i.2.le y1 = a.2 := congrArg (fun q => q.1.2) hc
      simp only [hc, ↓reduceIte]
      have hlhs : (∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
          if ((t, vecPref i.2.le y1), y1 i, vecPref i.2.le y2) = (a, y1i, y2p) then
            P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
          P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power i.1).trans a.2 y2p := by
        have h1 : ∀ y2 : Fin n → Y2, (∑ z : Fin n → Z,
            if ((t, vecPref i.2.le y1), y1 i, vecPref i.2.le y2) = (a, y1i, y2p) then
              P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
            (P_TX.pmf (t, x) * (W1.power n).trans x y1) *
              (if vecPref i.2.le y2 = y2p then (M.power n).trans y1 y2 else 0) := fun y2 => by
          by_cases h2 : vecPref i.2.le y2 = y2p
          · have heq : ((t, vecPref i.2.le y1), y1 i, vecPref i.2.le y2) = (a, y1i, y2p) :=
              Prod.ext (Prod.mk.inj hc).1 (Prod.ext (Prod.mk.inj hc).2 h2)
            rw [if_pos h2]; simp_rw [if_pos heq, ← Finset.mul_sum, (WZ.power n).sum_one, mul_one]
          · have hne : ((t, vecPref i.2.le y1), y1 i, vecPref i.2.le y2) ≠ (a, y1i, y2p) :=
              fun h => h2 (Prod.mk.inj (Prod.mk.inj h).2).2
            simp only [hne, h2, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        simp_rw [h1, ← Finset.mul_sum, dmc_power_sum_vecPref, ha2]
      have hrhs : (∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
          P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z *
          (M.power i.1).trans a.2 y2p) =
          P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power i.1).trans a.2 y2p := by
        have h1 : ∀ y2, (∑ z : Fin n → Z,
            P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z *
            (M.power i.1).trans a.2 y2p) =
            (P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power i.1).trans a.2 y2p) * (M.power n).trans y1 y2 := fun y2 => by
          have h2 : ∀ z, P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z *
              (M.power i.1).trans a.2 y2p =
              ((P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power i.1).trans a.2 y2p) * (M.power n).trans y1 y2) *
                (WZ.power n).trans x z := fun _ => by ring
          simp_rw [h2, ← Finset.mul_sum, (WZ.power n).sum_one, mul_one]
        simp_rw [h1, ← Finset.mul_sum, (M.power n).sum_one, mul_one]
      rw [hlhs, hrhs]
    · simp only [hc, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      exact Finset.sum_eq_zero fun y2 _ => Finset.sum_eq_zero fun _ _ =>
        if_neg fun h => hc (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
  rw [hmk]; exact condMI_eq_zero_of_markov PAB Mp

end Lemma4

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
