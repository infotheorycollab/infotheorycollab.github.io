import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.ThreeBit
import InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion

/-!
# Proposition 4: the entropy-penalty bound of the three-bit source is positive

`threeBit_UGA_ge : 1 / (450000 * Real.log 2) ≤ gohariAnantharamBound binaryEveSource`, where
`gohariAnantharamBound P = inf_U [I(X; Y ↓ Z U) + I(U; X Y | Z)]` is the first expression of
eq. (5) of the paper. The argument is the paper's: decouple `U` from `(X, Y)` given `Z`; then
`Z̄` is a degradation of `Z`, so the uniform total-variation bound `1/300` of Proposition 3
applies; the triangle inequality, Pinsker and `(x + 3t)² ≤ 10 (x² + t²)` finish. This ports the
PGR-specific proof `pgr_bound_ge` (constant `1/108`) to this source.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory InfoTheory.Bridge InfoTheory.Solutions.IntrinsicVsSecretKeyGap
open InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion
open InfoTheory.Problems.SecretKeyCapacityPublicDiscussion

section Markov

variable {X Y Z U J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype J]

lemma tb_map_pmf_equiv_apply {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (e : A ≃ B) (a : A) : (P.map e).pmf (e a) = P.pmf a := by
  classical
  rw [ivsk_map_pmf]
  simp only [e.injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma tb_auxOrder_pmf (Q : ProbDist ((X × Y × Z) × U)) (u : U) (x : X) (y : Y) (z : Z) :
    (auxOrder Q).pmf (u, (x, y), z) = Q.pmf ((x, y, z), u) := by
  let e : ((X × Y × Z) × U) ≃ U × (X × Y) × Z :=
    { toFun := fun t => (t.2, (t.1.1, t.1.2.1), t.1.2.2)
      invFun := fun t => ((t.2.1.1, t.2.1.2, t.2.2), t.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact tb_map_pmf_equiv_apply Q e ((x, y, z), u)

lemma tb_combineSide_pmf (P : ProbDist (U × (X × Y) × Z)) (x : X) (y : Y) (z : Z) (u : U) :
    (combineSide P).pmf (x, y, (z, u)) = P.pmf (u, (x, y), z) := by
  let e : (U × (X × Y) × Z) ≃ X × Y × (Z × U) :=
    { toFun := fun t => (t.2.1.1, t.2.1.2, (t.2.2, t.1))
      invFun := fun t => (t.2.2.2, (t.1, t.2.1), t.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact tb_map_pmf_equiv_apply P e (u, (x, y), z)

end Markov

variable {U J : Type*} [Fintype U] [Fintype J]

/-- After decoupling the auxiliary given `Z`, the channel on `(Z, U)` is a degradation of `Z`. -/
theorem tb_degrade_markov_witness (Q : ProbDist ((Fin 2 × Fin 2 × Fin 2) × U))
    (hQ : Q.fst = binaryEveSource) (W : DMC (Fin 2 × U) J) :
    ∃ W' : DMC (Fin 2) J, ∀ x y j,
      (degrade (combineSide (condIndepDist (auxOrder Q))) W).pmf (x, y, j) =
        ∑ z, binaryEveSource.pmf (x, y, z) * W'.trans z j := by
  classical
  let R := auxOrder Q
  let pZ (z : Fin 2) := ∑ x : Fin 2, ∑ y : Fin 2, binaryEveSource.pmf (x, y, z)
  let pUZ (u : U) (z : Fin 2) := ∑ xy : Fin 2 × Fin 2, R.pmf (u, xy, z)
  have hxy (x y : Fin 2) (z : Fin 2) :
      (∑ u : U, R.pmf (u, (x, y), z)) = binaryEveSource.pmf (x, y, z) := by
    simp_rw [R, tb_auxOrder_pmf]
    change Q.fst.pmf (x, y, z) = _
    rw [hQ]
  have hmass (z : Fin 2) : (∑ u : U, pUZ u z) = pZ z := by
    change (∑ u : U, ∑ xy : Fin 2 × Fin 2, R.pmf (u, xy, z)) = pZ z
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    simp_rw [hxy]
    rfl
  have hpZ (z : Fin 2) : 0 < pZ z := by
    fin_cases z <;> norm_num [pZ, Fin.sum_univ_two, tb_pmf, tbEntry]
  let W' : DMC (Fin 2) J :=
    { trans := fun z j => ∑ u : U, pUZ u z / pZ z * W.trans (z, u) j
      nonneg := fun z j => Finset.sum_nonneg fun u _ => mul_nonneg
        (div_nonneg (Finset.sum_nonneg fun xy _ => R.nonneg (u, xy, z)) (hpZ z).le)
        (W.nonneg _ _)
      sum_one := fun z => by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, W.sum_one, mul_one]
        rw [← Finset.sum_div, hmass, div_self (hpZ z).ne'] }
  refine ⟨W', fun x y j => ?_⟩
  change (∑ k : Fin 2 × U, (combineSide (condIndepDist R)).pmf (x, y, k) * W.trans k j) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  change (∑ u : U, (combineSide (condIndepDist R)).pmf (x, y, (z, u)) * W.trans (z, u) j) =
    binaryEveSource.pmf (x, y, z) * ∑ u : U, pUZ u z / pZ z * W.trans (z, u) j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [tb_combineSide_pmf, ivsk_condIndep_pmf]
  change ivskCI (∑ a : U, pUZ a z) (pUZ u z) (∑ a : U, R.pmf (a, (x, y), z)) *
      W.trans (z, u) j = _
  rw [hmass, hxy, ivskCI, ite_eq_right (hpZ z).ne']
  ring

theorem tb_pinsker_condIndep_sq {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (P : ProbDist (X × Y × Z)) :
    2 * tvDistance P (condIndepDist P) ^ 2 ≤ Real.log 2 * condMutualInfo P := by
  rw [condMutualInfo_eq_klDivergence]
  exact pinsker_inequality P _ (absCont_condIndepDist P)

theorem tb_cost_ge_of_distances {x t a b : ℝ}
    (hsum : (1 : ℝ) / 300 ≤ x + 3 * t)
    (hx : 2 * x ^ 2 ≤ Real.log 2 * a) (ht : 2 * t ^ 2 ≤ Real.log 2 * b) :
    1 / (450000 * Real.log 2) ≤ a + b := by
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 300) hsum 2
  have hcauchy : (x + 3 * t) ^ 2 ≤ 10 * (x ^ 2 + t ^ 2) := by
    nlinarith only [sq_nonneg (3 * x - t)]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hx, ht, hsq.trans hcauchy]

theorem tb_auxiliary_cost_ge {kU kJ : ℕ}
    (Q : ProbDist ((Fin 2 × Fin 2 × Fin 2) × Fin kU)) (hQ : Q.fst = binaryEveSource)
    (W : DMC (Fin 2 × Fin kU) (Fin kJ)) :
    1 / (450000 * Real.log 2) ≤
      condMutualInfo (degrade (combineSide (auxOrder Q)) W) + condMutualInfo (auxOrder Q) := by
  let R := auxOrder Q
  let A := degrade (combineSide R) W
  let A' := degrade (combineSide (condIndepDist R)) W
  obtain ⟨W', hW'⟩ := tb_degrade_markov_witness Q hQ W
  have hlower : (1 : ℝ) / 300 ≤ tvDistance A' (condIndepDist A') :=
    binaryEve_tv_ge W' A' hW'
  have hchange : tvDistance A A' ≤ tvDistance R (condIndepDist R) :=
    (tvDistance_degrade_le (combineSide R) (combineSide (condIndepDist R)) W).trans
      (auxOrder_tv_le R (condIndepDist R))
  have hJ := degrade_markov_third_eq Q W
  have hcomp : tvDistance A' (condIndepDist A') ≤
      tvDistance A (condIndepDist A) + 3 * tvDistance A A' := by
    have hfirst := tvDistance_triangle A' A (condIndepDist A')
    rw [tvDistance_comm A' A] at hfirst
    have hsecond := tvDistance_triangle A (condIndepDist A) (condIndepDist A')
    have hthird := tvDistance_condIndepDist_le A A' hJ
    linarith only [hfirst, hsecond, hthird]
  have hsum : (1 : ℝ) / 300 ≤
      tvDistance A (condIndepDist A) + 3 * tvDistance R (condIndepDist R) := by
    linarith only [hlower, hcomp, hchange]
  exact tb_cost_ge_of_distances hsum (tb_pinsker_condIndep_sq A) (tb_pinsker_condIndep_sq R)

/-- The constant channel. -/
def tbConstChannel (Z : Type*) [Fintype Z] : DMC Z (Fin 1) where
  trans _ _ := 1
  nonneg _ _ := zero_le_one
  sum_one _ := by simp

theorem tb_auxiliary_ge {kU : ℕ}
    (Q : ProbDist ((Fin 2 × Fin 2 × Fin 2) × Fin kU)) (hQ : Q.fst = binaryEveSource) :
    1 / (450000 * Real.log 2) ≤
      intrinsicInfo (combineSide (auxOrder Q)) + condMutualInfo (auxOrder Q) := by
  apply sub_le_iff_le_add.mp
  unfold intrinsicInfo
  apply le_csInf
  · exact ⟨_, 1, tbConstChannel _, rfl⟩
  · rintro r ⟨kJ, W, hr⟩
    dsimp only at hr
    rw [hr]
    exact sub_le_iff_le_add.mpr (tb_auxiliary_cost_ge Q hQ W)

/-- The source with a trivial auxiliary. -/
def tbAddTrivialAuxiliary {X : Type*} [Fintype X] (P : ProbDist X) : ProbDist (X × Fin 1) where
  pmf t := P.pmf t.1
  nonneg t := P.nonneg t.1
  sum_one := by simp [Fintype.sum_prod_type, P.sum_one]

/-- **Proposition 4.** `U_GA(X; Y ‖ Z) ≥ 1/(450000 ln 2)` bits for the three-bit source. -/
theorem threeBit_UGA_ge : 1 / (450000 * Real.log 2) ≤ gohariAnantharamBound binaryEveSource := by
  unfold gohariAnantharamBound
  apply le_csInf
  · refine ⟨_, 1, tbAddTrivialAuxiliary binaryEveSource, ?_, rfl⟩
    apply InfoTheory.Known.Operational.probDist_eq_of_pmf
    intro s
    simp [ProbDist.fst, tbAddTrivialAuxiliary]
  · rintro r ⟨kU, Q, hQ, rfl⟩
    rw [← combineSide_auxOrder Q]
    exact tb_auxiliary_ge Q hQ

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper
