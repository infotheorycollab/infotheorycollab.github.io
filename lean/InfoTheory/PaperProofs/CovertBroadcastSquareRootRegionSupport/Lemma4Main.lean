import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.Lemma4Discrepancy

open scoped BigOperators Topology
open InfoTheory Bridge

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section Lemma4

variable {T X Y1 Y2 Z : Type*} [Fintype T] [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- **Lemma 4 (Backward Induction for Degraded + Less-Noisy Channels, eq. (24)):**
    If `W_2` is stochastically degraded from `W_1` and `W_1` is less noisy than `W_Z`, then
    `F_1 - F_2 ≥ ∑ i : Fin n, E[D_1(p_i) - D_2(p_i)]` where `p_i = P_{X_i | T, Y_2^{<i}, Z_{>i}}`. -/
theorem lemma4_backward_induction
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hac1 : ∀ x, AbsCont (dmcRow W1 x) (dmcRow W1 x0))
    (hac2 : ∀ x, AbsCont (dmcRow W2 x) (dmcRow W2 x0))
    (hdeg : StochDegraded W1 W2) (hln : LessNoisy W1 WZ)
    {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) :
    let P_Y1 : ProbDist (T × (Fin n → Y1)) :=
      { pmf := fun ty => ∑ x : Fin n → X, P_TX.pmf (ty.1, x) * (W1.power n).trans x ty.2
        nonneg := fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (P_TX.nonneg _) ((W1.power n).nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          have h1 : ∀ t, (∑ y, ∑ x, P_TX.pmf (t, x) * (W1.power n).trans x y) = ∑ x, P_TX.pmf (t, x) := fun t => by
            rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (W1.power n).sum_one, mul_one]
          simp_rw [h1]; rw [← Fintype.sum_prod_type]; exact P_TX.sum_one }
    let P_Y2 : ProbDist (T × (Fin n → Y2)) :=
      { pmf := fun ty => ∑ x : Fin n → X, P_TX.pmf (ty.1, x) * (W2.power n).trans x ty.2
        nonneg := fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (P_TX.nonneg _) ((W2.power n).nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          have h1 : ∀ t, (∑ y, ∑ x, P_TX.pmf (t, x) * (W2.power n).trans x y) = ∑ x, P_TX.pmf (t, x) := fun t => by
            rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (W2.power n).sum_one, mul_one]
          simp_rw [h1]; rw [← Fintype.sum_prod_type]; exact P_TX.sum_one }
    let F1 := ∑ t : T, (P_Y1.map Prod.fst).pmf t * klNats (condDistSnd P_Y1 t) (Bridge.iidDist (dmcRow W1 x0) n)
    let F2 := ∑ t : T, (P_Y2.map Prod.fst).pmf t * klNats (condDistSnd P_Y2 t) (Bridge.iidDist (dmcRow W2 x0) n)
    let P_ctx (i : Fin n) : ProbDist ((T × ContextOut Y2 Z n i) × X) :=
      { pmf := fun p => ∑ x : Fin n → X, if x i = p.2 then P_TX.pmf (p.1.1, x) * (contextDMC W2 WZ i).trans x p.1.2 else 0
        nonneg := fun _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact mul_nonneg (P_TX.nonneg _) ((contextDMC W2 WZ i).nonneg _ _); exact le_rfl]
        sum_one := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          have h1 : ∀ t u, (∑ a : X, ∑ x : Fin n → X, if x i = a then P_TX.pmf (t, x) * (contextDMC W2 WZ i).trans x u else 0) =
              ∑ x : Fin n → X, P_TX.pmf (t, x) * (contextDMC W2 WZ i).trans x u := fun t u => by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by simp
          simp_rw [h1]
          have h2 : ∀ t, (∑ u, ∑ x, P_TX.pmf (t, x) * (contextDMC W2 WZ i).trans x u) = ∑ x, P_TX.pmf (t, x) := fun t => by
            rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (contextDMC W2 WZ i).sum_one, mul_one]
          simp_rw [h2]; rw [← Fintype.sum_prod_type]; exact P_TX.sum_one }
    ∑ i : Fin n, ∑ tu : T × ContextOut Y2 Z n i,
      ((P_ctx i).map Prod.fst).pmf tu *
        (divFunc W1 x0 (condDistSnd (P_ctx i) tu) - divFunc W2 x0 (condDistSnd (P_ctx i) tu)) ≤ F1 - F2 := by
  rcases hdeg with ⟨M, rfl⟩
  classical
  intro P_Y1 P_Y2 F1 F2 P_ctx
  set P := lemma4CoupledLaw W1 M WZ P_TX
  have hP_Y1 : (P.map fun q => (q.1, q.2.2.1)) = P_Y1 := by
    apply probDist_ext; rintro ⟨t, y1⟩
    simp only [ProbDist.map, Fintype.sum_prod_type, P, lemma4CoupledLaw, P_Y1]
    rw [Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single y1]
      · simp only [↓reduceIte, ← Finset.mul_sum, (WZ.power n).sum_one, mul_one, (M.power n).sum_one, mul_one]
      · intro y1' _ hy1'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hy1']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro t' _ ht'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ht']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_Y2 : (P.map fun q => (q.1, q.2.2.2.1)) = P_Y2 := by
    apply probDist_ext; rintro ⟨t, y2⟩
    simp only [ProbDist.map, Fintype.sum_prod_type, P, lemma4CoupledLaw, P_Y2]
    rw [Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : (∑ y1 : Fin n → Y1, ∑ y2' : Fin n → Y2, ∑ z : Fin n → Z,
          if (t, y2') = (t, y2) then P_TX.pmf (t, x) * (W1.power n).trans x y1 * (M.power n).trans y1 y2' * (WZ.power n).trans x z else 0) =
          P_TX.pmf (t, x) * ∑ y1 : Fin n → Y1, (W1.power n).trans x y1 * (M.power n).trans y1 y2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y1 _ => ?_
        rw [Finset.sum_eq_single y2]
        · simp only [↓reduceIte, ← Finset.mul_sum, (WZ.power n).sum_one, mul_one]; ring
        · intro y2' _ hy2'; exact Finset.sum_eq_zero fun _ _ => by simp [hy2']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]
      have hcomp : (∑ y1 : Fin n → Y1, (W1.power n).trans x y1 * (M.power n).trans y1 y2) =
          ((dmcComp W1 M).power n).trans x y2 := by
        simp only [DMC.power, dmcComp]
        have h2 : ∀ y1 : Fin n → Y1, (∏ i, W1.trans (x i) (y1 i)) * (∏ i, M.trans (y1 i) (y2 i)) =
            ∏ i, W1.trans (x i) (y1 i) * M.trans (y1 i) (y2 i) := fun y1 => (Finset.prod_mul_distrib).symm
        simp_rw [h2]
        exact (Fintype.prod_sum (fun (i : Fin n) (a : Y1) => W1.trans (x i) a * M.trans a (y2 i))).symm
      rw [hcomp]
    · intro t' _ ht'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ht']
    · intro h; exact absurd (Finset.mem_univ _) h
  let I1 (i : Fin n) : ℝ :=
    condMI (P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecPref i.2.le q.2.2.1, q.2.2.1 i))
  let IZ (i : Fin n) : ℝ :=
    condMI (P.map fun q => ((q.1, vecPref i.2 q.2.2.2.1), q.2.2.1 i, vecSuff (i.1 + 1) q.2.2.2.2))
  have hsum_ineq : (∑ i : Fin n, IZ i) ≤ ∑ i : Fin n, I1 i := by
    have h0 := lemma4_backward_step W1 M WZ hln P_TX n le_rfl
    dsimp only at h0
    have h1 : ∀ i : Fin n, n - n ≤ i.1 := fun i => by omega
    simp only [h1, ↓reduceIte] at h0
    have hB0 : condMI (P.map fun q => ((q.1, vecPref (Nat.sub_le n n) q.2.2.2.1),
        vecPref (Nat.sub_le n n) q.2.2.1, vecSuff (n - n) q.2.2.2.2)) = 0 := by
      have : Subsingleton (Fin (n - n) → Y1) := by rw [Nat.sub_self]; infer_instance
      exact condMI_subsingleton_left _
    dsimp only [P] at hB0
    rw [hB0, add_zero] at h0
    exact h0
  have hac1_marg : ∀ i : Fin n, AbsCont (P_Y1.map fun p => p.2 i) (dmcRow W1 x0) := fun i y1 hy1 => by
    simp only [ProbDist.map, Fintype.sum_prod_type, P_Y1]
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun y _ => ?_
    split_ifs with h
    · refine Finset.sum_eq_zero fun x _ => ?_
      have h0 : W1.trans (x i) (y i) = 0 := by rw [h]; exact hac1 (x i) y1 hy1
      have hp0 : (W1.power n).trans x y = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
      rw [hp0, mul_zero]
    · rfl
  have hac2_marg : ∀ i : Fin n, AbsCont (P_Y2.map fun p => p.2 i) (dmcRow (dmcComp W1 M) x0) := fun i y2 hy2 => by
    simp only [ProbDist.map, Fintype.sum_prod_type, P_Y2]
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun y _ => ?_
    split_ifs with h
    · refine Finset.sum_eq_zero fun x _ => ?_
      have h0 : (dmcComp W1 M).trans (x i) (y i) = 0 := by rw [h]; exact hac2 (x i) y2 hy2
      have hp0 : ((dmcComp W1 M).power n).trans x y = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
      rw [hp0, mul_zero]
    · rfl
  have hF1_chain : F1 = ∑ i : Fin n, ∑ ty : T × (Fin i.1 → Y1),
      (P.map fun q => (q.1, vecPref i.2.le q.2.2.1)).pmf ty *
        klNats (condDistSnd (P.map fun q => ((q.1, vecPref i.2.le q.2.2.1), q.2.2.1 i)) ty) (dmcRow W1 x0) := by
    dsimp only [F1]
    rw [klNats_iid_chain P_Y1 (dmcRow W1 x0) hac1_marg]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ty _ => ?_
    rw [← hP_Y1]
    have h1 : ((P.map fun q => (q.1, q.2.2.1)).map fun p => (p.1, vecPref i.2.le p.2)) =
        P.map fun q => (q.1, vecPref i.2.le q.2.2.1) := by
      rw [probDist_map_map]; rfl
    have h2 : ((P.map fun q => (q.1, q.2.2.1)).map fun p => ((p.1, vecPref i.2.le p.2), p.2 i)) =
        P.map fun q => ((q.1, vecPref i.2.le q.2.2.1), q.2.2.1 i) := by
      rw [probDist_map_map]; rfl
    rw [h1, h2]
  have hF2_chain : F2 = ∑ i : Fin n, ∑ ty : T × (Fin i.1 → Y2),
      (P.map fun q => (q.1, vecPref i.2.le q.2.2.2.1)).pmf ty *
        klNats (condDistSnd (P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), q.2.2.2.1 i)) ty) (dmcRow (dmcComp W1 M) x0) := by
    dsimp only [F2]
    rw [klNats_iid_chain P_Y2 (dmcRow (dmcComp W1 M) x0) hac2_marg]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ty _ => ?_
    rw [← hP_Y2]
    have h1 : ((P.map fun q => (q.1, q.2.2.2.1)).map fun p => (p.1, vecPref i.2.le p.2)) =
        P.map fun q => (q.1, vecPref i.2.le q.2.2.2.1) := by
      rw [probDist_map_map]; rfl
    have h2 : ((P.map fun q => (q.1, q.2.2.2.1)).map fun p => ((p.1, vecPref i.2.le p.2), p.2 i)) =
        P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), q.2.2.2.1 i) := by
      rw [probDist_map_map]; rfl
    rw [h1, h2]
  have hdisc_i : ∀ i : Fin n,
      (∑ ty : T × (Fin i.1 → Y1),
        (P.map fun q => (q.1, vecPref i.2.le q.2.2.1)).pmf ty *
          klNats (condDistSnd (P.map fun q => ((q.1, vecPref i.2.le q.2.2.1), q.2.2.1 i)) ty) (dmcRow W1 x0)) -
      (∑ ty : T × (Fin i.1 → Y2),
        (P.map fun q => (q.1, vecPref i.2.le q.2.2.2.1)).pmf ty *
          klNats (condDistSnd (P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), q.2.2.2.1 i)) ty) (dmcRow (dmcComp W1 M) x0)) =
      (∑ tu : T × ContextOut Y2 Z n i,
        ((P_ctx i).map Prod.fst).pmf tu *
          (divFunc W1 x0 (condDistSnd (P_ctx i) tu) - divFunc (dmcComp W1 M) x0 (condDistSnd (P_ctx i) tu))) +
      I1 i - IZ i := fun i => by
    have hac1_i : AbsCont (P.map fun q => q.2.2.1 i) (dmcRow W1 x0) := by
      have h : (P.map fun q => q.2.2.1 i) = P_Y1.map fun p => p.2 i := by
        rw [← hP_Y1]; rw [probDist_map_map]; rfl
      rw [h]; exact hac1_marg i
    have hac2_i : AbsCont (P.map fun q => q.2.2.2.1 i) (dmcRow (dmcComp W1 M) x0) := by
      have h : (P.map fun q => q.2.2.2.1 i) = P_Y2.map fun p => p.2 i := by
        rw [← hP_Y2]; rw [probDist_map_map]; rfl
      rw [h]; exact hac2_marg i
    exact lemma4_discrepancy_coord W1 M WZ x0 P_TX i hac1_i hac2_i
  rw [hF1_chain, hF2_chain, ← Finset.sum_sub_distrib]
  simp_rw [hdisc_i, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcomb : ∀ a b c : ℝ, c ≤ b → a ≤ a + b - c := fun _ _ _ h => by linarith
  exact hcomb _ _ _ hsum_ineq

end Lemma4


end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
