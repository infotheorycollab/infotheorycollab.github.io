import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.FlowObjective
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SubadditivityAndBracket
import InfoTheory.Bridge.ChannelCoding

/-! # Single-letter concave-envelope bound for a directed flow edge -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.InsertionDeletionJensenViolations (probDist_map_pair_fst probDist_map_pair_snd)

private def flowSignalJoint {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y]
    (T : DMC X Y) (R : ProbDist (A × X)) : ProbDist (A × Y) where
  pmf ay := ∑ x, R.pmf (ay.1, x) * T.trans x ay.2
  nonneg ay := Finset.sum_nonneg fun x _ => mul_nonneg (R.nonneg _) (T.nonneg _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun y x => R.pmf (_, x) * T.trans x y)]
    simp_rw [← Finset.mul_sum, T.sum_one, mul_one]
    rw [← Fintype.sum_prod_type]
    exact R.sum_one

private noncomputable def flowConditionOn {A X : Type*} [Fintype A] [Fintype X]
    (R : ProbDist (A × X)) (a : A) (ha : R.fst.pmf a ≠ 0) : ProbDist X where
  pmf x := R.pmf (a, x) / R.fst.pmf a
  nonneg x := div_nonneg (R.nonneg (a, x)) (R.fst.nonneg a)
  sum_one := by rw [← Finset.sum_div]; exact div_self ha

private noncomputable def flowFibreAverage {A X : Type*} [Fintype A] [Fintype X]
    (R : ProbDist (A × X)) (f : ProbDist X → ℝ) : ℝ :=
  ∑ a, if ha : R.fst.pmf a = 0 then 0 else R.fst.pmf a * f (flowConditionOn R a ha)

private lemma flow_mi_signal_joint {I A X Y : Type*} [Fintype I] [Fintype A] [Fintype X] [Fintype Y]
    (T : DMC X Y) (P : ProbDist I) (a : I → A) (x : I → X) :
    mutualInfo (((dmcPrecomp T x).joint P).map (fun t => (a t.1, t.2))) +
      flowFibreAverage (P.map (fun i => (a i, x i))) T.mutualInfo = T.mutualInfo (P.map x) := by
  classical
  let R := P.map (fun i => (a i, x i))
  have hMap : ((dmcPrecomp T x).joint P).map (fun t => (a t.1, t.2)) = flowSignalJoint T R := by
    refine probDist_eq_of_pmf_eq fun ⟨a₀, y₀⟩ => ?_
    let k (ay : A × X) := if ay.1 = a₀ then T.trans ay.2 y₀ else 0
    simp only [ProbDist.map, DMC.joint, dmcPrecomp]
    calc
      _ = ∑ i : I, P.pmf i * k (a i, x i) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : a i = a₀
        · simp only [Prod.mk.injEq, hi, true_and, k, ite_true]
          rw [Finset.sum_eq_single y₀] <;> simp +contextual
        · simp [k, hi]
      _ = ∑ z : A × X, R.pmf z * k z := sum_pmf_mul_comp P (fun i => (a i, x i)) k
      _ = _ := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a₀]
        · simp [k, flowSignalJoint]
        · intro b _ hb; simp [k, hb]
        · simp
  rw [hMap]
  have hSnd : R.snd = P.map x := probDist_map_pair_snd P a x
  rw [← hSnd]
  exact dmc_mutualInfo_markov_decomp T R

private lemma flow_fibre_average_linear {A X : Type*} [Fintype A] [Fintype X]
    (R : ProbDist (A × X)) (f g : ProbDist X → ℝ) (c d : ℝ) :
    flowFibreAverage R (fun p => c * f p + d * g p) =
      c * flowFibreAverage R f + d * flowFibreAverage R g := by
  classical
  unfold flowFibreAverage
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : R.fst.pmf a = 0
  · simp [ha]
  · simp only [dite_eq_right ha]
    ring

private lemma flow_fibre_average_le_envelope {A X : Type*} [Fintype A] [Fintype X]
    (R : ProbDist (A × X)) {f : ProbDist X → ℝ} (hB : BddAbove (Set.range f)) :
    flowFibreAverage R f ≤ concaveEnv f R.snd := by
  classical
  let e := Fintype.equivFin A
  let w (i : Fin (Fintype.card A)) := R.fst.pmf (e.symm i)
  let q (i : Fin (Fintype.card A)) := if hi : w i = 0 then R.snd else flowConditionOn R (e.symm i) hi
  have hWeight : ∑ i, w i = 1 := by
    rw [Fintype.sum_equiv e.symm w R.fst.pmf (fun _ => rfl)]
    exact R.fst.sum_one
  have hProb (a : A) (x : X) : R.pmf (a, x) ≤ R.fst.pmf a :=
    Finset.single_le_sum (fun y _ => R.nonneg (a, y)) (Finset.mem_univ x)
  have hMean (x : X) : ∑ i, w i * (q i).pmf x = R.snd.pmf x := by
    change _ = ∑ a, R.pmf (a, x)
    refine Fintype.sum_equiv e.symm _ _ fun i => ?_
    by_cases hi : w i = 0
    · simp only [hi, zero_mul]
      exact (le_antisymm ((hProb (e.symm i) x).trans_eq hi) (R.nonneg _)).symm
    · simp only [q, dite_eq_right hi]
      change w i * (R.pmf (e.symm i, x) / w i) = R.pmf (e.symm i, x)
      field_simp [hi]
  have hLinear : flowFibreAverage R f = ∑ i, w i * f (q i) := by
    unfold flowFibreAverage
    refine Fintype.sum_equiv e _ _ fun a => ?_
    unfold q w
    rw [Equiv.symm_apply_apply]
    by_cases ha : R.fst.pmf a = 0 <;> simp [ha]
  rw [hLinear]
  exact convexComb_le_concaveEnv hB _ w q (fun i => R.fst.nonneg (e.symm i)) hWeight hMean

private lemma flow_fibre_nested_le_envelope {A B X : Type*} [Fintype A] [Fintype B] [Fintype X]
    (R : ProbDist ((A × B) × X)) (S : ProbDist (A × X))
    (hGroup : ∀ a x, S.pmf (a, x) = ∑ b, R.pmf ((a, b), x))
    {f : ProbDist X → ℝ} (hF : BddAbove (Set.range f)) :
    flowFibreAverage R f ≤ flowFibreAverage S (concaveEnv f) := by
  classical
  have hWeights (a : A) : S.fst.pmf a = ∑ b, R.fst.pmf (a, b) := by
    change (∑ x, S.pmf (a, x)) = ∑ b, ∑ x, R.pmf ((a, b), x)
    simp only [hGroup]
    exact Finset.sum_comm
  unfold flowFibreAverage
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : S.fst.pmf a = 0
  · have h0 (b : B) : R.fst.pmf (a, b) = 0 := by
      have hle : R.fst.pmf (a, b) ≤ ∑ c, R.fst.pmf (a, c) :=
        Finset.single_le_sum (fun c _ => R.fst.nonneg (a, c)) (Finset.mem_univ b)
      rw [← hWeights, ha] at hle
      exact le_antisymm hle (R.fst.nonneg _)
    simp [ha, h0]
  · let Q : ProbDist (B × X) :=
      { pmf := fun bx => R.pmf ((a, bx.1), bx.2) / S.fst.pmf a
        nonneg := fun bx => div_nonneg (R.nonneg ((a, bx.1), bx.2)) (S.fst.nonneg a)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.sum_div]
          change (∑ b, R.fst.pmf (a, b)) / S.fst.pmf a = 1
          rw [← hWeights, div_self ha] }
    have hQSnd : Q.snd = flowConditionOn S a ha := by
      refine probDist_eq_of_pmf_eq fun x => ?_
      change (∑ b, R.pmf ((a, b), x) / S.fst.pmf a) = S.pmf (a, x) / S.fst.pmf a
      rw [← Finset.sum_div, ← hGroup]
    have hQFst (b : B) : Q.fst.pmf b = R.fst.pmf (a, b) / S.fst.pmf a := by
      change (∑ x, R.pmf ((a, b), x) / S.fst.pmf a) = _
      rw [← Finset.sum_div]
      rfl
    have hScale : (∑ b, if hb : R.fst.pmf (a, b) = 0 then 0 else
        R.fst.pmf (a, b) * f (flowConditionOn R (a, b) hb)) = S.fst.pmf a * flowFibreAverage Q f := by
      unfold flowFibreAverage
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : R.fst.pmf (a, b) = 0
      · simp [hb, hQFst]
      · have hqb : Q.fst.pmf b ≠ 0 := by rw [hQFst]; exact div_ne_zero hb ha
        have hCond : flowConditionOn Q b hqb = flowConditionOn R (a, b) hb := by
          refine probDist_eq_of_pmf_eq fun x => ?_
          change (R.pmf ((a, b), x) / S.fst.pmf a) / Q.fst.pmf b =
            R.pmf ((a, b), x) / R.fst.pmf (a, b)
          rw [hQFst]
          field_simp [ha, hb]
        rw [dite_eq_right hb, dite_eq_right hqb, hCond, hQFst]
        field_simp [ha]
    rw [dite_eq_right ha, hScale, ← hQSnd]
    exact mul_le_mul_of_nonneg_left (flow_fibre_average_le_envelope Q hF) (S.fst.nonneg a)

private lemma flow_mi_weighted_bdd {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (U V : DMC X Y) (u v : ℝ) :
    ∀ p : ProbDist X, u * U.mutualInfo p + v * V.mutualInfo p ≤
      (|u| + |v|) * log2 (Fintype.card X) := by
  intro p
  have hTerm (T : DMC X Y) (c : ℝ) : c * T.mutualInfo p ≤ |c| * log2 (Fintype.card X) := by
    calc
      _ ≤ |c * T.mutualInfo p| := le_abs_self _
      _ = |c| * T.mutualInfo p := by rw [abs_mul, abs_of_nonneg (Known.dmc_mutualInfo_nonneg T p)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Known.dmc_mutualInfo_le_log_card_input T p) (abs_nonneg c)
  rw [add_mul]
  exact add_le_add (hTerm U u) (hTerm V v)

private lemma flow_edge_conditional_mi {I W M Y : Type*}
    [Fintype I] [Fintype W] [Fintype M] [Fintype Y]
    (J : ProbDist I) (w : I → W) (m : I → M) (y : I → Y) :
    condMutualInfo (J.map (fun j => (m j, y j, w j))) =
      mutualInfo (J.map (fun j => ((w j, m j), y j))) - mutualInfo (J.map (fun j => (w j, y j))) := by
  let e : ((W × M) × Y) ≃ (M × Y × W) :=
    ((Equiv.prodAssoc W M Y).trans (Equiv.prodComm W (M × Y))).trans (Equiv.prodAssoc M Y W)
  let c : W × M ≃ M × W := Equiv.prodComm W M
  let d : W × Y ≃ Y × W := Equiv.prodComm W Y
  have hWM : J.map (fun j => (m j, w j)) = (J.map (fun j => (w j, m j))).map c := by
    rw [map_comp_eq]
    rfl
  have hWY : J.map (fun j => (y j, w j)) = (J.map (fun j => (w j, y j))).map d := by
    rw [map_comp_eq]
    rfl
  have hAll : J.map (fun j => (m j, y j, w j)) = (J.map (fun j => ((w j, m j), y j))).map e := by
    rw [map_comp_eq]
    rfl
  unfold mutualInfo condMutualInfo
  dsimp only
  simp only [map_comp_eq, Function.comp_def, probDist_map_pair_fst, probDist_map_pair_snd]
  rw [hWM, hWY, hAll, shannonEntropy_map_equiv c, shannonEntropy_map_equiv d, shannonEntropy_map_equiv e]
  ring

/-- Single-letter concave-envelope bound on a directed edge `(u, v)` under Markov chains
`(W, M) - X - U` and `(W, M) - X - V`. -/
theorem edge_concaveEnv_le {X Ω W M : Type*}
    [Fintype X] [Fintype Ω] [Fintype W] [Fintype M]
    (chU chV : DMC X Ω) (P : ProbDist (W × M × X))
    {f s t g : ℝ} :
    let J_U : ProbDist ((W × M × X) × Ω) :=
      { pmf := fun z => P.pmf z.1 * chU.trans z.1.2.2 z.2
        nonneg := fun z => mul_nonneg (P.nonneg _) (chU.nonneg _ _)
        sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, chU.sum_one, mul_one, P.sum_one] }
    let J_V : ProbDist ((W × M × X) × Ω) :=
      { pmf := fun z => P.pmf z.1 * chV.trans z.1.2.2 z.2
        nonneg := fun z => mul_nonneg (P.nonneg _) (chV.nonneg _ _)
        sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, chV.sum_one, mul_one, P.sum_one] }
    let pX := P.map (fun a => a.2.2)
    (g + s) * mutualInfo (J_U.map (fun z => (z.1.1, z.2))) +
    (t - g) * mutualInfo (J_V.map (fun z => (z.1.1, z.2))) +
    (f + s) * condMutualInfo (J_U.map (fun z => (z.1.2.1, z.2, z.1.1))) +
    (t - f) * condMutualInfo (J_V.map (fun z => (z.1.2.1, z.2, z.1.1))) ≤
    (g + s) * chU.mutualInfo pX + (t - g) * chV.mutualInfo pX +
    concaveEnv (fun q => (f - g) * (chU.mutualInfo q - chV.mutualInfo q) +
      concaveEnv (fun r => (f - t) * chV.mutualInfo r - (f + s) * chU.mutualInfo r) q) pX := by
  classical
  intro J_U J_V pX
  let R := P.map (fun p => ((p.1, p.2.1), p.2.2))
  let S := P.map (fun p => (p.1, p.2.2))
  let U := chU.mutualInfo
  let V := chV.mutualInfo
  let h (p : ProbDist X) := (f - t) * V p - (f + s) * U p
  let o (p : ProbDist X) := (f - g) * (U p - V p)
  have hProj : R.map (fun p => (p.1.1, p.2)) = S := by
    unfold R S
    rw [map_comp_eq]
    rfl
  have hGroup (w : W) (x : X) : S.pmf (w, x) = ∑ m, R.pmf ((w, m), x) := by
    rw [← hProj]
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single w]
    · refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Prod.mk.injEq, eq_self, true_and]
      rw [Finset.sum_eq_single x] <;> simp +contextual
    · intro w' _ hw
      simp only [Prod.mk.injEq, hw, false_and, ite_false, Finset.sum_const_zero]
    · simp
  have hS : S.snd = pX := probDist_map_pair_snd _ _ _
  have hU₁ : mutualInfo (J_U.map (fun z => (z.1.1, z.2))) + flowFibreAverage S U = U pX :=
    flow_mi_signal_joint chU P (fun p => p.1) (fun p => p.2.2)
  have hV₁ : mutualInfo (J_V.map (fun z => (z.1.1, z.2))) + flowFibreAverage S V = V pX :=
    flow_mi_signal_joint chV P (fun p => p.1) (fun p => p.2.2)
  have hU₂ : mutualInfo (J_U.map (fun z => ((z.1.1, z.1.2.1), z.2))) + flowFibreAverage R U = U pX :=
    flow_mi_signal_joint chU P (fun p => (p.1, p.2.1)) (fun p => p.2.2)
  have hV₂ : mutualInfo (J_V.map (fun z => ((z.1.1, z.1.2.1), z.2))) + flowFibreAverage R V = V pX :=
    flow_mi_signal_joint chV P (fun p => (p.1, p.2.1)) (fun p => p.2.2)
  have hO : flowFibreAverage S o = (f - g) * flowFibreAverage S U + (g - f) * flowFibreAverage S V := by
    have heq : o = fun p => (f - g) * U p + (g - f) * V p := by
      funext p
      unfold o
      ring
    rw [heq, flow_fibre_average_linear]
  have hI : flowFibreAverage R h = (t - f) * (-flowFibreAverage R V) - (f + s) * flowFibreAverage R U := by
    have heq : h = fun p => (f - t) * V p + (-(f + s)) * U p := by
      funext p
      unfold h
      ring
    rw [heq, flow_fibre_average_linear]
    ring
  have hX : Nonempty X := by
    by_contra hn
    haveI : IsEmpty X := not_nonempty_iff.mp hn
    simpa using pX.sum_one
  letI := hX
  let C := log2 (Fintype.card X)
  let hMax := (|f - t| + |-(f + s)|) * C
  let oMax := (|f - g| + |g - f|) * C
  have hH (p : ProbDist X) : h p ≤ hMax := by
    have hbound := flow_mi_weighted_bdd chV chU (f - t) (-(f + s)) p
    dsimp only [h, hMax, C, U, V]
    linarith only [hbound]
  have hB : BddAbove (Set.range h) := ⟨hMax, by rintro _ ⟨p, rfl⟩; exact hH p⟩
  have hO₁ (p : ProbDist X) : o p ≤ oMax := by
    have hbound := flow_mi_weighted_bdd chU chV (f - g) (g - f) p
    dsimp only [o, oMax, C, U, V]
    linarith only [hbound]
  have hB₂ : BddAbove (Set.range (fun p => o p + concaveEnv h p)) :=
    ⟨oMax + hMax, by
      rintro _ ⟨p, rfl⟩
      exact add_le_add (hO₁ p) (concaveEnv_le_const hH p)⟩
  have hNested := flow_fibre_nested_le_envelope R S hGroup hB
  have hOuter := flow_fibre_average_le_envelope S hB₂
  rw [hS] at hOuter
  have hAdd : flowFibreAverage S (fun p => o p + concaveEnv h p) =
      flowFibreAverage S o + flowFibreAverage S (concaveEnv h) := by
    simpa only [one_mul] using flow_fibre_average_linear S o (concaveEnv h) 1 1
  let base := (g + s) * U pX + (t - g) * V pX
  calc
    _ = base + (flowFibreAverage S o + flowFibreAverage R h) := by
      rw [flow_edge_conditional_mi, flow_edge_conditional_mi, hO, hI]
      dsimp only [base]
      linear_combination (g - f) * hU₁ + (f - g) * hV₁ + (f + s) * hU₂ + (t - f) * hV₂
    _ ≤ base + flowFibreAverage S (fun p => o p + concaveEnv h p) := by
      rw [hAdd]
      exact add_le_add le_rfl (add_le_add le_rfl hNested)
    _ ≤ _ := add_le_add le_rfl hOuter

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  let result := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.edge_concaveEnv_le
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
