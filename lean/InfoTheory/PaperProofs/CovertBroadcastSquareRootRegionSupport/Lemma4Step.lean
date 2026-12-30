import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.DmcPowerMarginal

open scoped BigOperators Topology
open InfoTheory

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section Lemma4

variable {T X Y1 Y2 Z : Type*} [Fintype T] [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- Abstract double chain rule swap:
    `I(B; C | A) + I(B; D | A, C) = I(B; D | A) + I(B; C | A, D)`. -/
private lemma condMI_chain_swap {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (Q : ProbDist (A × B × C × D)) :
    condMI (Q.map fun q => (q.1, q.2.1, q.2.2.1)) +
    condMI (Q.map fun q => ((q.1, q.2.2.1), q.2.1, q.2.2.2)) =
    condMI (Q.map fun q => (q.1, q.2.1, q.2.2.2)) +
    condMI (Q.map fun q => ((q.1, q.2.2.2), q.2.1, q.2.2.1)) := by
  have hc1 := condMI_chain (Q.map fun q => (q.1, q.2.1, (q.2.2.1, q.2.2.2)))
  have hc2 := condMI_chain (Q.map fun q => (q.1, q.2.1, (q.2.2.2, q.2.2.1)))
  have hsw : condMI (Q.map fun q => (q.1, q.2.1, (q.2.2.1, q.2.2.2))) =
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
  rw [hm1, hm2] at hc1; rw [hm3, hm4] at hc2
  linarith

/-- Helper 1: drop `Y_{2,k}` from conditioning using Markovity `Y_{2,k} — Y_{1,k} — (T, Y_2^{<k}, Y_1^{<k}, Z_{>k})`. -/
private lemma lemma4_step_drop_Y2k
    (W1 : DMC X Y1) (M : DMC Y1 Y2) (WZ : DMC X Z)
    {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) (ik : Fin n) :
    let P := lemma4CoupledLaw W1 M WZ P_TX
    condMI (P.map fun q => (((q.1, vecPref ik.2 q.2.2.2.1), q.2.2.1 ik), vecPref ik.2.le q.2.2.1, vecSuff (ik.1 + 1) q.2.2.2.2)) =
    condMI (P.map fun q => (((q.1, vecPref ik.2.le q.2.2.2.1), q.2.2.1 ik), vecPref ik.2.le q.2.2.1, vecSuff (ik.1 + 1) q.2.2.2.2)) := by
  classical
  intro P
  let eA : ((T × (Fin (ik.1 + 1) → Y2)) × Y1) ≃ (((T × (Fin ik.1 → Y2)) × Y1) × Y2) :=
    { toFun := fun p => (((p.1.1, ((prefSnocEquiv Y2 ik.1).symm p.1.2).1), p.2), ((prefSnocEquiv Y2 ik.1).symm p.1.2).2)
      invFun := fun p => ((p.1.1.1, prefSnocEquiv Y2 ik.1 (p.1.1.2, p.2)), p.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => by simp
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => by simp }
  let Q : ProbDist (((T × (Fin ik.1 → Y2)) × Y1) × (Fin ik.1 → Y1) × (Fin (n - (ik.1 + 1)) → Z) × Y2) :=
    P.map fun q => (((q.1, vecPref ik.2.le q.2.2.2.1), q.2.2.1 ik),
      vecPref ik.2.le q.2.2.1, vecSuff (ik.1 + 1) q.2.2.2.2, q.2.2.2.1 ik)
  have hLHS_eq : condMI (P.map fun q => (((q.1, vecPref ik.2 q.2.2.2.1), q.2.2.1 ik), vecPref ik.2.le q.2.2.1, vecSuff (ik.1 + 1) q.2.2.2.2)) =
      condMI (Q.map fun p => ((p.1, p.2.2.2), p.2.1, p.2.2.1)) := by
    rw [← condMI_map_equiv _ eA (Equiv.refl _) (Equiv.refl _)]
    congr 1; dsimp only [Q]; rw [probDist_map_map, probDist_map_map]; rfl
  have hRHS_eq : condMI (P.map fun q => (((q.1, vecPref ik.2.le q.2.2.2.1), q.2.2.1 ik), vecPref ik.2.le q.2.2.1, vecSuff (ik.1 + 1) q.2.2.2.2)) =
      condMI (Q.map fun p => (p.1, p.2.1, p.2.2.1)) := by
    congr 1; dsimp only [Q]; rw [probDist_map_map]; rfl
  rw [hLHS_eq, hRHS_eq]
  apply condMI_drop_markov Q
  rw [← condMI_symm]
  let PAB : ProbDist (((T × (Fin ik.1 → Y2)) × Y1) × ((Fin ik.1 → Y1) × (Fin (n - (ik.1 + 1)) → Z))) :=
    P.map fun q => (((q.1, vecPref ik.2.le q.2.2.2.1), q.2.2.1 ik),
      (vecPref ik.2.le q.2.2.1, vecSuff (ik.1 + 1) q.2.2.2.2))
  let M' : DMC ((T × (Fin ik.1 → Y2)) × Y1) Y2 :=
    { trans := fun a y2 => M.trans a.2 y2, nonneg := fun _ _ => M.nonneg _ _, sum_one := fun _ => M.sum_one _ }
  have hmarkov_eq : ((Q.map fun p => (p.1, p.2.2.2, (p.2.1, p.2.2.1))).map fun p => (p.1, p.2.2, p.2.1)) =
      { pmf := fun p => PAB.pmf (p.1, p.2.1) * M'.trans p.1 p.2.2
        nonneg := fun p => mul_nonneg (PAB.nonneg _) (M'.nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          have h1 : ∀ a, (∑ p : ((Fin ik.1 → Y1) × (Fin (n - (ik.1 + 1)) → Z)) × Y2, PAB.pmf (a, p.1) * M'.trans a p.2) =
              ∑ b, PAB.pmf (a, b) := fun a => by
            rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, M'.sum_one, mul_one]
          simp_rw [h1]; rw [← Fintype.sum_prod_type]; exact PAB.sum_one } := by
    rw [probDist_map_map]; dsimp only [Q]; rw [probDist_map_map]
    apply probDist_ext; rintro ⟨⟨⟨t0, y2p⟩, y1k⟩, ⟨y1p, zs⟩, y2k⟩
    simp only [PAB, M', Function.comp_apply, ProbDist.map, Fintype.sum_prod_type, P, lemma4CoupledLaw]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y1 _ => ?_
    rw [Finset.sum_comm]
    have hrhs_sw : (∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
        (if (((t, vecPref ik.2.le y2), y1 ik), (vecPref ik.2.le y1, vecSuff (ik.1 + 1) z)) = (((t0, y2p), y1k), (y1p, zs)) then
          P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) * M.trans y1k y2k) =
        ∑ z : Fin n → Z, (∑ y2 : Fin n → Y2,
          if (((t, vecPref ik.2.le y2), y1 ik), (vecPref ik.2.le y1, vecSuff (ik.1 + 1) z)) = (((t0, y2p), y1k), (y1p, zs)) then
            P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) * M.trans y1k y2k := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
    rw [hrhs_sw]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hbase : t = t0 ∧ y1 ik = y1k ∧ vecPref ik.2.le y1 = y1p ∧ vecSuff (ik.1 + 1) z = zs
    · rcases hbase with ⟨rfl, hy1k, hy1p, hzs⟩
      have hlhs : (∑ y2 : Fin n → Y2,
          if (((t, vecPref ik.2.le y2), y1 ik), (vecPref ik.2.le y1, vecSuff (ik.1 + 1) z), y2 ik) = (((t, y2p), y1k), (y1p, zs), y2k) then
            P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
          (P_TX.pmf (t, x) * (W1.power n).trans x y1 * (WZ.power n).trans x z) *
            (∑ y2 : Fin n → Y2, if vecPref ik.2.le y2 = y2p ∧ y2 ik = y2k then (M.power n).trans y1 y2 else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y2 _ => ?_
        by_cases h2 : vecPref ik.2.le y2 = y2p ∧ y2 ik = y2k
        · have heq : (((t, vecPref ik.2.le y2), y1 ik), (vecPref ik.2.le y1, vecSuff (ik.1 + 1) z), y2 ik) = (((t, y2p), y1k), (y1p, zs), y2k) := by
            rw [h2.1, hy1k, hy1p, hzs, h2.2]
          rw [if_pos heq, if_pos h2]; ring
        · have hne : (((t, vecPref ik.2.le y2), y1 ik), (vecPref ik.2.le y1, vecSuff (ik.1 + 1) z), y2 ik) ≠ (((t, y2p), y1k), (y1p, zs), y2k) :=
            fun h => h2 ⟨(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).1).2, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
          rw [if_neg hne, if_neg h2, mul_zero]
      have hrhs : (∑ y2 : Fin n → Y2,
          if (((t, vecPref ik.2.le y2), y1 ik), (vecPref ik.2.le y1, vecSuff (ik.1 + 1) z)) = (((t, y2p), y1k), (y1p, zs)) then
            P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
          (P_TX.pmf (t, x) * (W1.power n).trans x y1 * (WZ.power n).trans x z) *
            (∑ y2 : Fin n → Y2, if vecPref ik.2.le y2 = y2p then (M.power n).trans y1 y2 else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y2 _ => ?_
        by_cases h2 : vecPref ik.2.le y2 = y2p
        · have heq : (((t, vecPref ik.2.le y2), y1 ik), (vecPref ik.2.le y1, vecSuff (ik.1 + 1) z)) = (((t, y2p), y1k), (y1p, zs)) := by
            rw [h2, hy1k, hy1p, hzs]
          rw [if_pos heq, if_pos h2]; ring
        · have hne : (((t, vecPref ik.2.le y2), y1 ik), (vecPref ik.2.le y1, vecSuff (ik.1 + 1) z)) ≠ (((t, y2p), y1k), (y1p, zs)) :=
            fun h => h2 (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).1).2
          rw [if_neg hne, if_neg h2, mul_zero]
      rw [hlhs, hrhs, dmc_power_sum_vecPref_coord, dmc_power_sum_vecPref, hy1k]; ring
    · have h0l : (∑ y2 : Fin n → Y2,
          if (((t, vecPref ik.2.le y2), y1 ik), (vecPref ik.2.le y1, vecSuff (ik.1 + 1) z), y2 ik) = (((t0, y2p), y1k), (y1p, zs), y2k) then
            P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => if_neg fun h => hbase
          ⟨(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).1).1, (Prod.mk.inj (Prod.mk.inj h).1).2,
           (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).1, (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).2⟩
      have h0r : (∑ y2 : Fin n → Y2,
          if (((t, vecPref ik.2.le y2), y1 ik), (vecPref ik.2.le y1, vecSuff (ik.1 + 1) z)) = (((t0, y2p), y1k), (y1p, zs)) then
            P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => if_neg fun h => hbase
          ⟨(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).1).1, (Prod.mk.inj (Prod.mk.inj h).1).2,
           (Prod.mk.inj (Prod.mk.inj h).2).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
      rw [h0l, h0r, zero_mul]
  rw [hmarkov_eq]; exact condMI_eq_zero_of_markov PAB M'

/-- Base marginalization over `(y1, y2, z)` for `lemma4_step_ln`. -/
private lemma lemma4_step_base_eval [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Z]
    (W1 : DMC X Y1) (M : DMC Y1 Y2) (WZ : DMC X Z)
    {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) (ik : Fin n)
    (t : T) (x : Fin n → X) (y2p : Fin ik.1 → Y2) (zs : Fin (n - (ik.1 + 1)) → Z) (y1p : Fin ik.1 → Y1) :
    (∑ y1 : Fin n → Y1, ∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
      if vecPref ik.2.le y2 = y2p ∧ vecSuff (ik.1 + 1) z = zs ∧ vecPref ik.2.le y1 = y1p then
        P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
    P_TX.pmf (t, x) * (W1.power ik.1).trans (vecPref ik.2.le x) y1p * (M.power ik.1).trans y1p y2p *
      ∏ j : Fin (n - (ik.1 + 1)), WZ.trans (x ⟨ik.1 + 1 + j.1, by omega⟩) (zs j) := by
  classical
  have h1 : ∀ (y1 : Fin n → Y1) (y2 : Fin n → Y2),
      (∑ z : Fin n → Z,
        if vecPref ik.2.le y2 = y2p ∧ vecSuff (ik.1 + 1) z = zs ∧ vecPref ik.2.le y1 = y1p then
          P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
      (P_TX.pmf (t, x) * (if vecPref ik.2.le y1 = y1p then (W1.power n).trans x y1 else 0) *
        (if vecPref ik.2.le y2 = y2p then (M.power n).trans y1 y2 else 0)) *
        (∑ z : Fin n → Z, if vecSuff (ik.1 + 1) z = zs then (WZ.power n).trans x z else 0) := fun y1 y2 => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp_all <;> ring
  simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, dmc_power_sum_vecPref, dmc_power_sum_vecSuff]
  have h2 : ∀ y1 : Fin n → Y1,
      P_TX.pmf (t, x) * (if vecPref ik.2.le y1 = y1p then (W1.power n).trans x y1 else 0) * (M.power ik.1).trans (vecPref ik.2.le y1) y2p =
      (P_TX.pmf (t, x) * (M.power ik.1).trans y1p y2p) * (if vecPref ik.2.le y1 = y1p then (W1.power n).trans x y1 else 0) := fun y1 => by
    by_cases hy1 : vecPref ik.2.le y1 = y1p
    · simp only [hy1, ↓reduceIte]; ring
    · simp [hy1]
  simp_rw [h2, ← Finset.mul_sum, dmc_power_sum_vecPref]; ring

/-- Abstract pushforward of the third coordinate of `R : ProbDist (A × B × X)` through `W : DMC X C`. -/
private noncomputable def pushChannel3 {A B X C : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype C]
    (R : ProbDist (A × B × X)) (W : DMC X C) : ProbDist (A × B × C) where
  pmf p := ∑ xk : X, R.pmf (p.1, p.2.1, xk) * W.trans xk p.2.2
  nonneg _ := Finset.sum_nonneg fun _ _ => mul_nonneg (R.nonneg _) (W.nonneg _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ a : A, (∑ p : B × C, ∑ xk : X, R.pmf (a, p.1, xk) * W.trans xk p.2) =
        ∑ b : B, ∑ xk : X, R.pmf (a, b, xk) := fun a => by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, W.sum_one, mul_one]
    simp_rw [h1]
    have h2 : (∑ a : A, ∑ b : B, ∑ xk : X, R.pmf (a, b, xk)) = ∑ p : A × B × X, R.pmf p := by
      symm; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _
    rw [h2]; exact R.sum_one

/-- Helper 2a: `P_{ctx, Y_1^{<k}, Y_{1,k}}` equals passing `X_k` through `W1`. -/
private lemma lemma4_step_ln_P1
    (W1 : DMC X Y1) (M : DMC Y1 Y2) (WZ : DMC X Z)
    {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) (ik : Fin n) :
    let P := lemma4CoupledLaw W1 M WZ P_TX
    let PABX : ProbDist (((T × (Fin ik.1 → Y2)) × (Fin (n - (ik.1 + 1)) → Z)) × (Fin ik.1 → Y1) × X) :=
      P.map fun q => (((q.1, vecPref ik.2.le q.2.2.2.1), vecSuff (ik.1 + 1) q.2.2.2.2), vecPref ik.2.le q.2.2.1, q.2.1 ik)
    (P.map fun q =>
      (((q.1, vecPref ik.2.le q.2.2.2.1), vecSuff (ik.1 + 1) q.2.2.2.2), vecPref ik.2.le q.2.2.1, q.2.2.1 ik)) =
      pushChannel3 PABX W1 := by
  classical
  intro P PABX
  apply probDist_ext; rintro ⟨⟨⟨t0, y2p⟩, zs⟩, y1p, y1k⟩
  simp only [pushChannel3, PABX, ProbDist.map, Fintype.sum_prod_type, P, lemma4CoupledLaw]
  have hcoll : (∑ xk : X, (∑ t : T, ∑ x : Fin n → X, ∑ y1 : Fin n → Y1, ∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
      if (((t, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, x ik) = (((t0, y2p), zs), y1p, xk) then
        P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) * W1.trans xk y1k) =
      ∑ x : Fin n → X, (∑ y1 : Fin n → Y1, ∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
        if vecPref ik.2.le y2 = y2p ∧ vecSuff (ik.1 + 1) z = zs ∧ vecPref ik.2.le y1 = y1p then
          P_TX.pmf (t0, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) * W1.trans (x ik) y1k := by
    have hsplit : ∀ xk : X, (∑ t : T, ∑ x : Fin n → X, ∑ y1 : Fin n → Y1, ∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
        if (((t, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, x ik) = (((t0, y2p), zs), y1p, xk) then
          P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) * W1.trans xk y1k =
        ∑ x : Fin n → X, if x ik = xk then
          (∑ y1 : Fin n → Y1, ∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
            if vecPref ik.2.le y2 = y2p ∧ vecSuff (ik.1 + 1) z = zs ∧ vecPref ik.2.le y1 = y1p then
              P_TX.pmf (t0, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) * W1.trans xk y1k
        else 0 := fun xk => by
      rw [Finset.sum_eq_single t0]
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ik = xk
        · rw [if_pos hx]; congr 1
          refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun z _ => ?_
          by_cases h : vecPref ik.2.le y2 = y2p ∧ vecSuff (ik.1 + 1) z = zs ∧ vecPref ik.2.le y1 = y1p
          · have heq : (((t0, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, x ik) = (((t0, y2p), zs), y1p, xk) := by
              rw [h.1, h.2.1, h.2.2, hx]
            rw [if_pos heq, if_pos h]
          · have hne : (((t0, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, x ik) ≠ (((t0, y2p), zs), y1p, xk) :=
              fun hc => h ⟨(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hc).1).1).2, (Prod.mk.inj (Prod.mk.inj hc).1).2, (Prod.mk.inj (Prod.mk.inj hc).2).1⟩
            rw [if_neg hne, if_neg h]
        · rw [if_neg hx]
          have h0 : (∑ y1 : Fin n → Y1, ∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
              if (((t0, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, x ik) = (((t0, y2p), zs), y1p, xk) then
                P_TX.pmf (t0, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              if_neg fun h => hx (Prod.mk.inj (Prod.mk.inj h).2).2
          rw [h0, zero_mul]
      · intro t' _ ht'
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => if_neg fun h => ht' (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).1).1
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsplit]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => by simp
  rw [hcoll, Finset.sum_eq_single t0]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [lemma4_step_base_eval W1 M WZ P_TX ik t0 x y2p zs y1p]
    have h1 : ∀ (y1 : Fin n → Y1) (y2 : Fin n → Y2),
        (∑ z : Fin n → Z,
          if (((t0, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, y1 ik) = (((t0, y2p), zs), y1p, y1k) then
            P_TX.pmf (t0, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
        (P_TX.pmf (t0, x) * (if vecPref ik.2.le y1 = y1p ∧ y1 ik = y1k then (W1.power n).trans x y1 else 0) *
          (if vecPref ik.2.le y2 = y2p then (M.power n).trans y1 y2 else 0)) *
          (∑ z : Fin n → Z, if vecSuff (ik.1 + 1) z = zs then (WZ.power n).trans x z else 0) := fun y1 y2 => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
        by_cases h12 : vecPref ik.2.le y1 = y1p ∧ y1 ik = y1k
        · by_cases h2p : vecPref ik.2.le y2 = y2p
          · by_cases hzs : vecSuff (ik.1 + 1) z = zs
            · have heq : (((t0, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, y1 ik) = (((t0, y2p), zs), y1p, y1k) := by
                rw [h2p, hzs, h12.1, h12.2]
              rw [if_pos heq, if_pos h12, if_pos h2p, if_pos hzs]
            · have hne : (((t0, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, y1 ik) ≠ (((t0, y2p), zs), y1p, y1k) :=
                fun h => hzs (Prod.mk.inj (Prod.mk.inj h).1).2
              rw [if_neg hne, if_neg hzs, mul_zero]
          · have hne : (((t0, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, y1 ik) ≠ (((t0, y2p), zs), y1p, y1k) :=
              fun h => h2p (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).1).2
            rw [if_neg hne, if_neg h2p, mul_zero, zero_mul]
        · have hne : (((t0, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, y1 ik) ≠ (((t0, y2p), zs), y1p, y1k) :=
            fun h => h12 ⟨(Prod.mk.inj (Prod.mk.inj h).2).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
          rw [if_neg hne, if_neg h12, mul_zero, zero_mul, zero_mul]
    simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, dmc_power_sum_vecPref, dmc_power_sum_vecSuff]
    have h2 : ∀ y1 : Fin n → Y1,
        P_TX.pmf (t0, x) * (if vecPref ik.2.le y1 = y1p ∧ y1 ik = y1k then (W1.power n).trans x y1 else 0) * (M.power ik.1).trans (vecPref ik.2.le y1) y2p =
        (P_TX.pmf (t0, x) * (M.power ik.1).trans y1p y2p) * (if vecPref ik.2.le y1 = y1p ∧ y1 ik = y1k then (W1.power n).trans x y1 else 0) := fun y1 => by
      by_cases hy1 : vecPref ik.2.le y1 = y1p ∧ y1 ik = y1k
      · simp only [hy1, ↓reduceIte]; ring
      · simp [hy1]
    simp_rw [h2, ← Finset.mul_sum, dmc_power_sum_vecPref_coord]; ring
  · intro t' _ ht'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ht']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper 2b: `P_{ctx, Y_1^{<k}, Z_k}` equals passing `X_k` through `WZ`. -/
private lemma lemma4_step_ln_PZ
    (W1 : DMC X Y1) (M : DMC Y1 Y2) (WZ : DMC X Z)
    {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) (ik : Fin n) :
    let P := lemma4CoupledLaw W1 M WZ P_TX
    let PABX : ProbDist (((T × (Fin ik.1 → Y2)) × (Fin (n - (ik.1 + 1)) → Z)) × (Fin ik.1 → Y1) × X) :=
      P.map fun q => (((q.1, vecPref ik.2.le q.2.2.2.1), vecSuff (ik.1 + 1) q.2.2.2.2), vecPref ik.2.le q.2.2.1, q.2.1 ik)
    (P.map fun q =>
      (((q.1, vecPref ik.2.le q.2.2.2.1), vecSuff (ik.1 + 1) q.2.2.2.2), vecPref ik.2.le q.2.2.1, q.2.2.2.2 ik)) =
      pushChannel3 PABX WZ := by
  classical
  intro P PABX
  apply probDist_ext; rintro ⟨⟨⟨t0, y2p⟩, zs⟩, y1p, zk⟩
  simp only [pushChannel3, PABX, ProbDist.map, Fintype.sum_prod_type, P, lemma4CoupledLaw]
  have hcoll : (∑ xk : X, (∑ t : T, ∑ x : Fin n → X, ∑ y1 : Fin n → Y1, ∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
      if (((t, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, x ik) = (((t0, y2p), zs), y1p, xk) then
        P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) * WZ.trans xk zk) =
      ∑ x : Fin n → X, (∑ y1 : Fin n → Y1, ∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
        if vecPref ik.2.le y2 = y2p ∧ vecSuff (ik.1 + 1) z = zs ∧ vecPref ik.2.le y1 = y1p then
          P_TX.pmf (t0, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) * WZ.trans (x ik) zk := by
    have hsplit : ∀ xk : X, (∑ t : T, ∑ x : Fin n → X, ∑ y1 : Fin n → Y1, ∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
        if (((t, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, x ik) = (((t0, y2p), zs), y1p, xk) then
          P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) * WZ.trans xk zk =
        ∑ x : Fin n → X, if x ik = xk then
          (∑ y1 : Fin n → Y1, ∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
            if vecPref ik.2.le y2 = y2p ∧ vecSuff (ik.1 + 1) z = zs ∧ vecPref ik.2.le y1 = y1p then
              P_TX.pmf (t0, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) * WZ.trans xk zk
        else 0 := fun xk => by
      rw [Finset.sum_eq_single t0]
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ik = xk
        · rw [if_pos hx]; congr 1
          refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun z _ => ?_
          by_cases h : vecPref ik.2.le y2 = y2p ∧ vecSuff (ik.1 + 1) z = zs ∧ vecPref ik.2.le y1 = y1p
          · have heq : (((t0, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, x ik) = (((t0, y2p), zs), y1p, xk) := by
              rw [h.1, h.2.1, h.2.2, hx]
            rw [if_pos heq, if_pos h]
          · have hne : (((t0, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, x ik) ≠ (((t0, y2p), zs), y1p, xk) :=
              fun hc => h ⟨(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hc).1).1).2, (Prod.mk.inj (Prod.mk.inj hc).1).2, (Prod.mk.inj (Prod.mk.inj hc).2).1⟩
            rw [if_neg hne, if_neg h]
        · rw [if_neg hx]
          have h0 : (∑ y1 : Fin n → Y1, ∑ y2 : Fin n → Y2, ∑ z : Fin n → Z,
              if (((t0, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, x ik) = (((t0, y2p), zs), y1p, xk) then
                P_TX.pmf (t0, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              if_neg fun h => hx (Prod.mk.inj (Prod.mk.inj h).2).2
          rw [h0, zero_mul]
      · intro t' _ ht'
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => if_neg fun h => ht' (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).1).1
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsplit]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => by simp
  rw [hcoll, Finset.sum_eq_single t0]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [lemma4_step_base_eval W1 M WZ P_TX ik t0 x y2p zs y1p]
    have h1 : ∀ (y1 : Fin n → Y1) (y2 : Fin n → Y2),
        (∑ z : Fin n → Z,
          if (((t0, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, z ik) = (((t0, y2p), zs), y1p, zk) then
            P_TX.pmf (t0, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2 * (WZ.power n).trans x z else 0) =
        (P_TX.pmf (t0, x) * (if vecPref ik.2.le y1 = y1p then (W1.power n).trans x y1 else 0) *
          (if vecPref ik.2.le y2 = y2p then (M.power n).trans y1 y2 else 0)) *
          (∑ z : Fin n → Z, if vecSuff (ik.1 + 1) z = zs ∧ z ik = zk then (WZ.power n).trans x z else 0) := fun y1 y2 => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hy1 : vecPref ik.2.le y1 = y1p
        · by_cases h2p : vecPref ik.2.le y2 = y2p
          · by_cases hzs : vecSuff (ik.1 + 1) z = zs ∧ z ik = zk
            · have heq : (((t0, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, z ik) = (((t0, y2p), zs), y1p, zk) := by
                rw [h2p, hzs.1, hy1, hzs.2]
              rw [if_pos heq, if_pos hy1, if_pos h2p, if_pos hzs]
            · have hne : (((t0, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, z ik) ≠ (((t0, y2p), zs), y1p, zk) :=
                fun h => hzs ⟨(Prod.mk.inj (Prod.mk.inj h).1).2, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
              rw [if_neg hne, if_neg hzs, mul_zero]
          · have hne : (((t0, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, z ik) ≠ (((t0, y2p), zs), y1p, zk) :=
              fun h => h2p (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).1).2
            rw [if_neg hne, if_neg h2p, mul_zero, zero_mul]
        · have hne : (((t0, vecPref ik.2.le y2), vecSuff (ik.1 + 1) z), vecPref ik.2.le y1, z ik) ≠ (((t0, y2p), zs), y1p, zk) :=
            fun h => hy1 (Prod.mk.inj (Prod.mk.inj h).2).1
          rw [if_neg hne, if_neg hy1, mul_zero, zero_mul, zero_mul]
    simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, dmc_power_sum_vecPref, dmc_power_sum_vecSuff_coord]
    have h2 : ∀ y1 : Fin n → Y1,
        P_TX.pmf (t0, x) * (if vecPref ik.2.le y1 = y1p then (W1.power n).trans x y1 else 0) * (M.power ik.1).trans (vecPref ik.2.le y1) y2p =
        (P_TX.pmf (t0, x) * (M.power ik.1).trans y1p y2p) * (if vecPref ik.2.le y1 = y1p then (W1.power n).trans x y1 else 0) := fun y1 => by
      by_cases hy1 : vecPref ik.2.le y1 = y1p
      · simp only [hy1, ↓reduceIte]; ring
      · simp [hy1]
    simp_rw [h2, ← Finset.mul_sum, dmc_power_sum_vecPref]; ring
  · intro t' _ ht'
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ht']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper 2: less-noisy inequality at coordinate `ik`. -/
private lemma lemma4_step_ln
    (W1 : DMC X Y1) (M : DMC Y1 Y2) (WZ : DMC X Z) (hln : LessNoisy W1 WZ)
    {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) (ik : Fin n) :
    let P := lemma4CoupledLaw W1 M WZ P_TX
    condMI (P.map fun q => (((q.1, vecPref ik.2.le q.2.2.2.1), vecSuff (ik.1 + 1) q.2.2.2.2), vecPref ik.2.le q.2.2.1, q.2.2.2.2 ik)) ≤
    condMI (P.map fun q => (((q.1, vecPref ik.2.le q.2.2.2.1), vecSuff (ik.1 + 1) q.2.2.2.2), vecPref ik.2.le q.2.2.1, q.2.2.1 ik)) := by
  intro P
  let PABX : ProbDist (((T × (Fin ik.1 → Y2)) × (Fin (n - (ik.1 + 1)) → Z)) × (Fin ik.1 → Y1) × X) :=
    P.map fun q => (((q.1, vecPref ik.2.le q.2.2.2.1), vecSuff (ik.1 + 1) q.2.2.2.2), vecPref ik.2.le q.2.2.1, q.2.1 ik)
  have hln_applied := condMI_lessNoisy PABX W1 WZ hln
  dsimp only at hln_applied
  have h1 := lemma4_step_ln_P1 W1 M WZ P_TX ik
  have h2 := lemma4_step_ln_PZ W1 M WZ P_TX ik
  dsimp only at h1 h2
  rw [h1, h2]
  exact hln_applied

lemma lemma4_backward_step
    (W1 : DMC X Y1) (M : DMC Y1 Y2) (WZ : DMC X Z)
    (hln : LessNoisy W1 WZ)
    {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) :
    let P := lemma4CoupledLaw W1 M WZ P_TX
    let I1 (i : Fin n) : ℝ :=
      condMI (P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecPref i.2.le q.2.2.1, q.2.2.1 i))
    let IZ (i : Fin n) : ℝ :=
      condMI (P.map fun q => ((q.1, vecPref i.2 q.2.2.2.1), q.2.2.1 i, vecSuff (i.1 + 1) q.2.2.2.2))
    let B (k : ℕ) (hk : k ≤ n) : ℝ :=
      condMI (P.map fun q => ((q.1, vecPref hk q.2.2.2.1), vecPref hk q.2.2.1, vecSuff k q.2.2.2.2))
    ∀ (m : ℕ) (hm : m ≤ n),
      let k := n - m
      (∑ i : Fin n, if k ≤ i.1 then IZ i else 0) + B k (Nat.sub_le n m) ≤
        ∑ i : Fin n, if k ≤ i.1 then I1 i else 0 := by
  classical
  intro P I1 IZ B m
  induction m with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    have h0 : ∀ i : Fin n, ¬ (n ≤ i.1) := fun i => not_le.mpr i.2
    simp only [h0, ↓reduceIte, Finset.sum_const_zero, zero_add]
    have hBn : B n le_rfl = 0 := by
      dsimp only [B]
      haveI : Subsingleton (Fin (n - n) → Z) := by rw [Nat.sub_self]; infer_instance
      exact condMI_subsingleton_right _
    rw [hBn]
  | succ m ih =>
    intro hm
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    have hIH := ih hm'
    set k := n - (m + 1)
    have hk_lt : k < n := by omega
    have hk_succ : k + 1 = n - m := by omega
    let ik : Fin n := ⟨k, hk_lt⟩
    have hsum_IZ : (∑ i : Fin n, if k ≤ i.1 then IZ i else 0) =
        IZ ik + ∑ i : Fin n, if n - m ≤ i.1 then IZ i else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ik)]
      have hik1 : (if k ≤ ik.1 then IZ ik else 0) = IZ ik := by simp [ik]
      rw [hik1]; congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ik)]
      have hik2 : (if n - m ≤ ik.1 then IZ ik else 0) = 0 := by simp [ik, show ¬ (n - m ≤ k) by omega]
      rw [hik2, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i.1 ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hiff : k ≤ i.1 ↔ n - m ≤ i.1 := by omega
      simp only [hiff]
    have hsum_I1 : (∑ i : Fin n, if k ≤ i.1 then I1 i else 0) =
        I1 ik + ∑ i : Fin n, if n - m ≤ i.1 then I1 i else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ik)]
      have hik1 : (if k ≤ ik.1 then I1 ik else 0) = I1 ik := by simp [ik]
      rw [hik1]; congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ik)]
      have hik2 : (if n - m ≤ ik.1 then I1 ik else 0) = 0 := by simp [ik, show ¬ (n - m ≤ k) by omega]
      rw [hik2, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i.1 ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hiff : k ≤ i.1 ↔ n - m ≤ i.1 := by omega
      simp only [hiff]
    dsimp only
    rw [hsum_IZ, hsum_I1]
    suffices hstep_ineq : IZ ik + B k (Nat.sub_le n (m + 1)) ≤ I1 ik + B (n - m) (Nat.sub_le n m) by linarith
    have hB_split : B (n - m) (Nat.sub_le n m) = IZ ik +
        condMI (P.map fun q => (((q.1, vecPref ik.2 q.2.2.2.1), q.2.2.1 ik), vecPref ik.2.le q.2.2.1, vecSuff (ik.1 + 1) q.2.2.2.2)) := by
      have hB_eq : B (n - m) (Nat.sub_le n m) =
          condMI (P.map fun q => ((q.1, vecPref ik.2 q.2.2.2.1), vecSuff (ik.1 + 1) q.2.2.2.2, (q.2.2.1 ik, vecPref ik.2.le q.2.2.1))) := by
        dsimp only [B]
        rw [← condMI_symm]
        let eY2 : (Fin (n - m) → Y2) ≃ (Fin (ik.1 + 1) → Y2) := Equiv.piCongrLeft' (fun _ => Y2) (finCongr hk_succ.symm)
        let eY1 : (Fin (n - m) → Y1) ≃ (Y1 × (Fin ik.1 → Y1)) :=
          (Equiv.piCongrLeft' (fun _ => Y1) (finCongr hk_succ.symm)).trans
            ((prefSnocEquiv Y1 ik.1).symm.trans (Equiv.prodComm _ _))
        let eZ : (Fin (n - (n - m)) → Z) ≃ (Fin (n - (ik.1 + 1)) → Z) :=
          Equiv.piCongrLeft' (fun _ => Z) (finCongr (by dsimp [ik]; omega))
        rw [← condMI_map_equiv _ (Equiv.prodCongr (Equiv.refl T) eY2) eZ eY1]
        congr 1; rw [probDist_map_map, probDist_map_map]
        congr 1; funext q
        refine Prod.ext (Prod.ext rfl (funext fun j => ?_)) (Prod.ext (funext fun j => ?_) (Prod.ext ?_ (funext fun j => ?_)))
        · simp [eY2, vecPref, finCongr]
        · simp [eZ, vecSuff, finCongr]; exact congrArg q.2.2.2.2 (Fin.ext (by dsimp [ik]; omega))
        · simp only [Function.comp_apply, eY1, Equiv.trans_apply, Equiv.piCongrLeft'_apply, finCongr_symm,
            finCongr_apply, Equiv.prodComm_apply, Prod.fst_swap, prefSnocEquiv, Equiv.coe_fn_symm_mk, vecPref,
            Fin.cast_mk, ik]
        · simp [eY1, prefSnocEquiv, vecPref, finCongr]
      rw [hB_eq, condMI_chain]
      congr 1
      · rw [← condMI_symm]; congr 1; rw [probDist_map_map, probDist_map_map]; rfl
      · rw [← condMI_symm]; congr 1; rw [probDist_map_map, probDist_map_map]; rfl
    have hdrop_Y2k := lemma4_step_drop_Y2k W1 M WZ P_TX ik
    have hchain_swap :
        I1 ik + condMI (P.map fun q => (((q.1, vecPref ik.2.le q.2.2.2.1), q.2.2.1 ik), vecPref ik.2.le q.2.2.1, vecSuff (ik.1 + 1) q.2.2.2.2)) =
        condMI (P.map fun q => ((q.1, vecPref ik.2.le q.2.2.2.1), vecPref ik.2.le q.2.2.1, vecSuff (ik.1 + 1) q.2.2.2.2)) +
        condMI (P.map fun q => (((q.1, vecPref ik.2.le q.2.2.2.1), vecSuff (ik.1 + 1) q.2.2.2.2), vecPref ik.2.le q.2.2.1, q.2.2.1 ik)) := by
      let Q : ProbDist ((T × (Fin ik.1 → Y2)) × (Fin ik.1 → Y1) × Y1 × (Fin (n - (ik.1 + 1)) → Z)) :=
        P.map fun q => ((q.1, vecPref ik.2.le q.2.2.2.1), vecPref ik.2.le q.2.2.1, q.2.2.1 ik, vecSuff (ik.1 + 1) q.2.2.2.2)
      have hc := condMI_chain_swap Q
      dsimp only [Q] at hc
      simp only [probDist_map_map] at hc
      exact hc
    have hBk_split : B k (Nat.sub_le n (m + 1)) =
        condMI (P.map fun q => ((q.1, vecPref ik.2.le q.2.2.2.1), vecPref ik.2.le q.2.2.1, vecSuff (ik.1 + 1) q.2.2.2.2)) +
        condMI (P.map fun q => (((q.1, vecPref ik.2.le q.2.2.2.1), vecSuff (ik.1 + 1) q.2.2.2.2), vecPref ik.2.le q.2.2.1, q.2.2.2.2 ik)) := by
      have hBk_eq : B k (Nat.sub_le n (m + 1)) =
          condMI (P.map fun q => ((q.1, vecPref ik.2.le q.2.2.2.1), vecPref ik.2.le q.2.2.1, (vecSuff (ik.1 + 1) q.2.2.2.2, q.2.2.2.2 ik))) := by
        dsimp only [B]
        let eZ : (Fin (n - k) → Z) ≃ ((Fin (n - (ik.1 + 1)) → Z) × Z) :=
          (suffConsEquiv Z hk_lt).symm.trans (Equiv.prodComm _ _)
        rw [← condMI_map_equiv _ (Equiv.refl _) (Equiv.refl _) eZ]
        congr 1; rw [probDist_map_map]
        congr 1; funext q
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun j => ?_) ?_))
        · simp only [Function.comp_apply, eZ, Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, suffConsEquiv,
            Equiv.coe_fn_symm_mk, vecSuff]
          exact congrArg q.2.2.2.2 (Fin.ext (by dsimp [ik]; omega))
        · simp only [Function.comp_apply, eZ, Equiv.trans_apply, Equiv.prodComm_apply, Prod.snd_swap, suffConsEquiv,
            Equiv.coe_fn_symm_mk, vecSuff, ik, Nat.add_zero]
      rw [hBk_eq, condMI_chain]
      congr 1
      · congr 1; rw [probDist_map_map]; rfl
      · congr 1; rw [probDist_map_map]; rfl
    have hln_step := lemma4_step_ln W1 M WZ hln P_TX ik
    dsimp only at hdrop_Y2k hln_step
    linarith

end Lemma4

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
