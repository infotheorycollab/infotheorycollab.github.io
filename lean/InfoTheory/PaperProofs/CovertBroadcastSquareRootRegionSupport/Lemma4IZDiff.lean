import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.DmcPowerMarginal

open scoped BigOperators Topology
open InfoTheory

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section Lemma4

variable {T X Y1 Y2 Z : Type*} [Fintype T] [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- Helper 1 for `lemma4_IZ_diff`: `I(Z_{>i}; Y_{2,i} | T, Y_2^{<i}, Y_{1,i}) = 0`. -/
private lemma lemma4_Y2i_markov
    (W1 : DMC X Y1) (M : DMC Y1 Y2) (WZ : DMC X Z)
    {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) (i : Fin n) :
    let P := lemma4CoupledLaw W1 M WZ P_TX
    condMI (P.map fun q => (((q.1, vecPref i.2.le q.2.2.2.1), q.2.2.1 i), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.2.1 i)) = 0 := by
  classical
  intro P
  let PAB : ProbDist (((T × (Fin i.1 → Y2)) × Y1) × (Fin (n - (i.1 + 1)) → Z)) :=
    P.map fun q => (((q.1, vecPref i.2.le q.2.2.2.1), q.2.2.1 i), vecSuff (i.1 + 1) q.2.2.2.2)
  let M' : DMC ((T × (Fin i.1 → Y2)) × Y1) Y2 :=
    { trans := fun a y2 => M.trans a.2 y2, nonneg := fun _ _ => M.nonneg _ _, sum_one := fun _ => M.sum_one _ }
  have hmk : (P.map fun q => (((q.1, vecPref i.2.le q.2.2.2.1), q.2.2.1 i), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.2.1 i)) =
      { pmf := fun p => PAB.pmf (p.1, p.2.1) * M'.trans p.1 p.2.2
        nonneg := fun p => mul_nonneg (PAB.nonneg _) (M'.nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          have h1 : ∀ a, (∑ p : (Fin (n - (i.1 + 1)) → Z) × Y2, PAB.pmf (a, p.1) * M'.trans a p.2) = ∑ b, PAB.pmf (a, b) := fun a => by
            rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, M'.sum_one, mul_one]
          simp_rw [h1]; rw [← Fintype.sum_prod_type]; exact PAB.sum_one } := by
    apply probDist_ext; rintro ⟨⟨⟨t0, y2p⟩, y1i⟩, zs, y2i⟩
    simp only [PAB, M', ProbDist.map, Fintype.sum_prod_type, P, lemma4CoupledLaw]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y1 _ => ?_
    rw [Finset.sum_comm]
    have hrhs_swap : (∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
        (if (((t, vecPref i.2.le y2), y1 i), vecSuff (i.1 + 1) z) = (((t0, y2p), y1i), zs) then
          P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) * M.trans y1i y2i) =
        ∑ z : Fin n → Z, (∑ y2 : Fin n → Y2,
          if (((t, vecPref i.2.le y2), y1 i), vecSuff (i.1 + 1) z) = (((t0, y2p), y1i), zs) then
            P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) * M.trans y1i y2i := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
    rw [hrhs_swap]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hbase : t = t0 ∧ y1 i = y1i ∧ vecSuff (i.1 + 1) z = zs
    · rcases hbase with ⟨rfl, hy1, hzs⟩
      have hlhs : (∑ y2 : Fin n → Y2,
          if (((t, vecPref i.2.le y2), y1 i), vecSuff (i.1 + 1) z, y2 i) = (((t, y2p), y1i), zs, y2i) then
            P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
          (P_TX.pmf (t, x) * (W1.power n).trans x y1 * (WZ.power n).trans x z) *
            (∑ y2 : Fin n → Y2, if vecPref i.2.le y2 = y2p ∧ y2 i = y2i then (M.power n).trans y1 y2 else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y2 _ => ?_
        by_cases h2 : vecPref i.2.le y2 = y2p ∧ y2 i = y2i
        · have heq : (((t, vecPref i.2.le y2), y1 i), vecSuff (i.1 + 1) z, y2 i) = (((t, y2p), y1i), zs, y2i) := by
            rw [h2.1, hy1, hzs, h2.2]
          rw [if_pos heq, if_pos h2]; ring
        · have hne : (((t, vecPref i.2.le y2), y1 i), vecSuff (i.1 + 1) z, y2 i) ≠ (((t, y2p), y1i), zs, y2i) :=
            fun h => h2 ⟨Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).1 |>.2, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
          simp only [hne, h2, ↓reduceIte, mul_zero]
      have hrhs : (∑ y2 : Fin n → Y2,
          if (((t, vecPref i.2.le y2), y1 i), vecSuff (i.1 + 1) z) = (((t, y2p), y1i), zs) then
            P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
          (P_TX.pmf (t, x) * (W1.power n).trans x y1 * (WZ.power n).trans x z) *
            (∑ y2 : Fin n → Y2, if vecPref i.2.le y2 = y2p then (M.power n).trans y1 y2 else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y2 _ => ?_
        by_cases h2 : vecPref i.2.le y2 = y2p
        · have heq : (((t, vecPref i.2.le y2), y1 i), vecSuff (i.1 + 1) z) = (((t, y2p), y1i), zs) := by
            rw [h2, hy1, hzs]
          rw [if_pos heq, if_pos h2]; ring
        · have hne : (((t, vecPref i.2.le y2), y1 i), vecSuff (i.1 + 1) z) ≠ (((t, y2p), y1i), zs) :=
            fun h => h2 (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).1).2
          simp only [hne, h2, ↓reduceIte, mul_zero]
      rw [hlhs, hrhs, dmc_power_sum_vecPref_coord, dmc_power_sum_vecPref, hy1]; ring
    · have h0l : (∑ y2 : Fin n → Y2,
          if (((t, vecPref i.2.le y2), y1 i), vecSuff (i.1 + 1) z, y2 i) = (((t0, y2p), y1i), zs, y2i) then
            P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => if_neg fun h => hbase
          ⟨(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).1).1, (Prod.mk.inj (Prod.mk.inj h).1).2, (Prod.mk.inj (Prod.mk.inj h).2).1⟩
      have h0r : (∑ y2 : Fin n → Y2,
          if (((t, vecPref i.2.le y2), y1 i), vecSuff (i.1 + 1) z) = (((t0, y2p), y1i), zs) then
            P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => if_neg fun h => hbase
          ⟨(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).1).1, (Prod.mk.inj (Prod.mk.inj h).1).2, (Prod.mk.inj h).2⟩
      rw [h0l, h0r, zero_mul]
  rw [hmk]; exact condMI_eq_zero_of_markov PAB M'

/-- Helper 2 for `lemma4_IZ_diff`: relabel `(T, Y_2^{<i}, Y_{2,i})` to `(T, Y_2^{≤i})`. -/
private lemma lemma4_IZ_relabel
    (W1 : DMC X Y1) (M : DMC Y1 Y2) (WZ : DMC X Z)
    {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) (i : Fin n) :
    let P := lemma4CoupledLaw W1 M WZ P_TX
    condMI (P.map fun q => (((q.1, vecPref i.2.le q.2.2.2.1), q.2.2.2.1 i), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.1 i)) =
    condMI (P.map fun q => ((q.1, vecPref i.2 q.2.2.2.1), q.2.2.1 i, vecSuff (i.1 + 1) q.2.2.2.2)) := by
  intro P
  rw [← condMI_symm]
  let eA : ((T × (Fin i.1 → Y2)) × Y2) ≃ (T × (Fin (i.1 + 1) → Y2)) :=
    { toFun := fun p => (p.1.1, prefSnocEquiv Y2 i.1 (p.1.2, p.2))
      invFun := fun p => ((p.1, ((prefSnocEquiv Y2 i.1).symm p.2).1), ((prefSnocEquiv Y2 i.1).symm p.2).2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => by simp
      right_inv := fun ⟨_, _⟩ => by simp }
  rw [← condMI_map_equiv _ eA (Equiv.refl _) (Equiv.refl _)]
  congr 1; rw [probDist_map_map, probDist_map_map]
  congr 1; funext q
  refine Prod.ext (Prod.ext rfl (funext fun j => ?_)) rfl
  by_cases hj : j.1 < i.1
  · simp [eA, prefSnocEquiv, vecPref, hj]
  · have hje : j.1 = i.1 := by omega
    simp [eA, prefSnocEquiv, vecPref, hje]

private lemma condMI_sub_of_markov_zero {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (Q : ProbDist (A × B × C × D))
    (hzero : condMI (Q.map fun q => ((q.1, q.2.2.1), q.2.1, q.2.2.2)) = 0) :
    condMI (Q.map fun q => (q.1, q.2.1, q.2.2.1)) -
    condMI (Q.map fun q => (q.1, q.2.1, q.2.2.2)) =
    condMI (Q.map fun q => ((q.1, q.2.2.2), q.2.1, q.2.2.1)) := by
  have hc1 := condMI_chain (Q.map fun q => (q.1, q.2.1, (q.2.2.1, q.2.2.2)))
  have hc2 := condMI_chain (Q.map fun q => (q.1, q.2.1, (q.2.2.2, q.2.2.1)))
  have hswap : condMI (Q.map fun q => (q.1, q.2.1, (q.2.2.1, q.2.2.2))) =
      condMI (Q.map fun q => (q.1, q.2.1, (q.2.2.2, q.2.2.1))) := by
    rw [← condMI_map_equiv _ (Equiv.refl _) (Equiv.refl _) (Equiv.prodComm _ _)]
    congr 1; rw [probDist_map_map]; rfl
  have hm1 : ((Q.map fun q => (q.1, q.2.1, (q.2.2.1, q.2.2.2))).map fun p => (p.1, p.2.1, p.2.2.1)) =
      Q.map fun q => (q.1, q.2.1, q.2.2.1) := by rw [probDist_map_map]; rfl
  have hm2 : ((Q.map fun q => (q.1, q.2.1, (q.2.2.1, q.2.2.2))).map fun p => ((p.1, p.2.2.1), p.2.1, p.2.2.2)) =
      Q.map fun q => ((q.1, q.2.2.1), q.2.1, q.2.2.2) := by rw [probDist_map_map]; rfl
  have hm3 : ((Q.map fun q => (q.1, q.2.1, (q.2.2.2, q.2.2.1))).map fun p => (p.1, p.2.1, p.2.2.1)) =
      Q.map fun q => (q.1, q.2.1, q.2.2.2) := by rw [probDist_map_map]; rfl
  have hm4 : ((Q.map fun q => (q.1, q.2.1, (q.2.2.2, q.2.2.1))).map fun p => ((p.1, p.2.2.1), p.2.1, p.2.2.2)) =
      Q.map fun q => ((q.1, q.2.2.2), q.2.1, q.2.2.1) := by rw [probDist_map_map]; rfl
  rw [hm1, hm2, hzero, add_zero] at hc1
  rw [hm3, hm4] at hc2
  linarith

lemma lemma4_IZ_diff
    (W1 : DMC X Y1) (M : DMC Y1 Y2) (WZ : DMC X Z)
    {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) (i : Fin n) :
    let P := lemma4CoupledLaw W1 M WZ P_TX
    condMI (P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.1 i)) -
    condMI (P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.2.1 i)) =
    condMI (P.map fun q => ((q.1, vecPref i.2 q.2.2.2.1), q.2.2.1 i, vecSuff (i.1 + 1) q.2.2.2.2)) := by
  intro P
  let Q : ProbDist ((T × (Fin i.1 → Y2)) × (Fin (n - (i.1 + 1)) → Z) × Y1 × Y2) :=
    P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.1 i, q.2.2.2.1 i)
  have hzero : condMI (Q.map fun q => ((q.1, q.2.2.1), q.2.1, q.2.2.2)) = 0 := by
    dsimp only [Q]; rw [probDist_map_map]; exact lemma4_Y2i_markov W1 M WZ P_TX i
  have hsub := condMI_sub_of_markov_zero Q hzero
  dsimp only [Q] at hsub
  simp only [probDist_map_map] at hsub
  exact hsub.trans (lemma4_IZ_relabel W1 M WZ P_TX i)

end Lemma4

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
