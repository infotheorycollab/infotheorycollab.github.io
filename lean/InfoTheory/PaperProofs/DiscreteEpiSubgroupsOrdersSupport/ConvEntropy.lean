import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Convolution Entropy Inequalities for `GroupPMF`

Proves the fundamental properties of Shannon entropy under discrete convolution on any
additive commutative group `G`:
- `hasFiniteEntropy_conv` and `entropy_conv_le_add`: `H(X + Y) ≤ H(X) + H(Y)`
- `entropy_conv_ge_left` and `entropy_conv_ge_right`: `H(X + Y) ≥ H(X)`
- `entropy_conv_submodular`: `H(A + B + C) + H(A) ≤ H(A + B) + H(A + C)`
- `convPow_add`, `convPow_mul`, `deltaSeq_nonneg`, `deltaSeq_antitone`
-/

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open scoped BigOperators

namespace GroupPMF

@[ext]
lemma ext {α : Type*} {P Q : GroupPMF α} (h : ∀ x, P.pmf x = Q.pmf x) : P = Q := by
  cases P; cases Q
  congr
  funext x
  exact h x

private lemma tsum_prod_mul_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) :
    (∑' p : α × β, f p.1 * g p.2) = (∑' x, f x) * (∑' y, g y) :=
  (tsum_mul_tsum_of_summable_norm hf.norm hg.norm).symm

variable {G : Type*} [AddCommGroup G]

lemma conv_comm (P Q : GroupPMF G) : P.conv Q = Q.conv P := by
  ext z
  rw [conv_pmf_eq, conv_pmf_eq]
  let e : G ≃ G := Equiv.subLeft z
  rw [← e.tsum_eq]
  refine tsum_congr fun x => ?_
  simp [e, mul_comm]

lemma conv_assoc (P Q R : GroupPMF G) : (P.conv Q).conv R = P.conv (Q.conv R) := by
  ext z
  rw [conv_pmf_eq, conv_pmf_eq]
  have hL : (∑' x, (P.conv Q).pmf x * R.pmf (z - x)) =
      ∑' x, ∑' a, P.pmf a * Q.pmf (x - a) * R.pmf (z - x) := by
    refine tsum_congr fun x => ?_
    rw [conv_pmf_eq, ← tsum_mul_right]
  have hR : (∑' a, P.pmf a * (Q.conv R).pmf (z - a)) =
      ∑' a, ∑' b, P.pmf a * (Q.pmf b * R.pmf (z - a - b)) := by
    refine tsum_congr fun a => ?_
    rw [conv_pmf_eq, ← tsum_mul_left]
  rw [hL, hR]
  have hsum1 : Summable (fun p : G × G => P.pmf p.2 * Q.pmf (p.1 - p.2) * R.pmf (z - p.1)) := by
    have hprod : Summable (fun p : G × G => P.pmf p.2 * Q.pmf (p.1 - p.2)) := by
      let e : G × G ≃ G × G :=
        { toFun := fun p => (p.2, p.1 - p.2)
          invFun := fun p => (p.1 + p.2, p.1)
          left_inv := fun ⟨x, a⟩ => by simp
          right_inv := fun ⟨a, b⟩ => by simp }
      exact (e.summable_iff).mpr (P.summable.mul_of_nonneg Q.summable P.nonneg Q.nonneg)
    refine Summable.of_nonneg_of_le (fun p => mul_nonneg (mul_nonneg (P.nonneg _) (Q.nonneg _)) (R.nonneg _))
      (fun p => mul_le_of_le_one_right (mul_nonneg (P.nonneg _) (Q.nonneg _)) (R.le_one _)) hprod
  have hsum1' : Summable (fun p : G × G => P.pmf p.1 * Q.pmf (p.2 - p.1) * R.pmf (z - p.2)) :=
    ((Equiv.prodComm G G).summable_iff).mp hsum1
  rw [← hsum1.tsum_prod, ← (Equiv.prodComm G G).tsum_eq]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [hsum1'.tsum_prod]
  refine tsum_congr fun a => ?_
  let e : G ≃ G := Equiv.addLeft a
  rw [← e.tsum_eq]
  refine tsum_congr fun b => ?_
  simp [e, mul_assoc, sub_sub]

lemma conv_dirac_zero [DecidableEq G] (P : GroupPMF G) : P.conv (dirac 0) = P := by
  ext z
  rw [conv_pmf_eq, tsum_eq_single z]
  · simp [dirac]
  · intro x hx
    have hne : z - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    simp [dirac, hne]

lemma dirac_zero_conv [DecidableEq G] (P : GroupPMF G) : (dirac 0).conv P = P := by
  rw [conv_comm, conv_dirac_zero]

lemma convPow_one [DecidableEq G] (P : GroupPMF G) : P.convPow 1 = P := by
  simp [convPow, dirac_zero_conv]

lemma convPow_add [DecidableEq G] (P : GroupPMF G) (m n : ℕ) :
    P.convPow (m + n) = (P.convPow m).conv (P.convPow n) := by
  induction n with
  | zero => simp [convPow, conv_dirac_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, convPow, ih, conv_assoc, convPow]

lemma convPow_mul [DecidableEq G] (P : GroupPMF G) (m n : ℕ) :
    (P.convPow m).convPow n = P.convPow (m * n) := by
  induction n with
  | zero => simp [convPow]
  | succ n ih =>
    rw [convPow, ih, Nat.mul_succ, convPow_add]

lemma conv_pmf_ge_mul (P Q : GroupPMF G) (x y : G) :
    P.pmf x * Q.pmf y ≤ (P.conv Q).pmf (x + y) := by
  rw [conv_pmf_eq]
  have hsumm : Summable (fun a : G => P.pmf a * Q.pmf (x + y - a)) :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg (P.nonneg a) (Q.nonneg _))
      (fun a => mul_le_of_le_one_right (P.nonneg a) (Q.le_one _)) P.summable
  have h := hsumm.le_tsum x (fun a _ => mul_nonneg (P.nonneg a) (Q.nonneg _))
  simpa [add_sub_cancel_left] using h

lemma conv_pmf_pos_of_pos {P Q : GroupPMF G} {x y : G}
    (hx : 0 < P.pmf x) (hy : 0 < Q.pmf y) : 0 < (P.conv Q).pmf (x + y) :=
  lt_of_lt_of_le (mul_pos hx hy) (conv_pmf_ge_mul P Q x y)

private lemma conv_term_summable_and_tsum (P Q : GroupPMF G)
    (hPQ : (P.conv Q).HasFiniteEntropy) :
    Summable (fun p : G × G =>
      if (P.conv Q).pmf (p.1 + p.2) ≤ 0 then 0
      else -(P.pmf p.1 * Q.pmf p.2) * Real.log ((P.conv Q).pmf (p.1 + p.2))) ∧
    (∑' p : G × G,
      if (P.conv Q).pmf (p.1 + p.2) ≤ 0 then 0
      else -(P.pmf p.1 * Q.pmf p.2) * Real.log ((P.conv Q).pmf (p.1 + p.2))) =
      (P.conv Q).entropy := by
  let f : G × G → ℝ := fun p =>
    if (P.conv Q).pmf (p.1 + p.2) ≤ 0 then 0
    else -(P.pmf p.1 * Q.pmf p.2) * Real.log ((P.conv Q).pmf (p.1 + p.2))
  let e : G × G ≃ G × G :=
    { toFun := fun p => (p.1 + p.2, p.1)
      invFun := fun p => (p.2, p.1 - p.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨z, a⟩ => by simp }
  have hf_nonneg : ∀ p : G × G, 0 ≤ f p := by
    intro p; dsimp only [f]
    split_ifs with h
    · exact le_rfl
    · have hpos : 0 < (P.conv Q).pmf (p.1 + p.2) := lt_of_not_ge h
      have hlog : Real.log ((P.conv Q).pmf (p.1 + p.2)) ≤ 0 :=
        Real.log_nonpos hpos.le ((P.conv Q).le_one _)
      nlinarith [mul_nonneg (P.nonneg p.1) (Q.nonneg p.2)]
  have hinner_eq : ∀ z a : G, f (e.symm (z, a)) =
      (if (P.conv Q).pmf z ≤ 0 then 0 else -Real.log ((P.conv Q).pmf z)) *
        (P.pmf a * Q.pmf (z - a)) := by
    intro z a
    dsimp only [f, e, Equiv.coe_fn_symm_mk]
    have hza : a + (z - a) = z := add_sub_cancel a z
    rw [hza]; split_ifs <;> ring
  have hbase : ∀ z : G, Summable (fun a : G => P.pmf a * Q.pmf (z - a)) := fun z =>
    Summable.of_nonneg_of_le (fun a => mul_nonneg (P.nonneg a) (Q.nonneg _))
      (fun a => mul_le_of_le_one_right (P.nonneg a) (Q.le_one _)) P.summable
  have hinner_summ : ∀ z : G, Summable (fun a : G => f (e.symm (z, a))) := by
    intro z
    simp_rw [hinner_eq z]
    exact (hbase z).mul_left _
  have hinner_tsum : ∀ z : G, (∑' a : G, f (e.symm (z, a))) = entTerm ((P.conv Q).pmf z) := by
    intro z
    simp_rw [hinner_eq z]
    rw [tsum_mul_left, ← conv_pmf_eq]
    unfold entTerm
    split_ifs <;> ring
  have hprod_summ : Summable (fun p : G × G => f (e.symm p)) :=
    (summable_prod_of_nonneg (fun p => hf_nonneg (e.symm p))).mpr
      ⟨hinner_summ, hPQ.congr fun z => (hinner_tsum z).symm⟩
  refine ⟨(e.symm.summable_iff).mp hprod_summ, ?_⟩
  change ∑' p : G × G, f p = (P.conv Q).entropy
  rw [← e.symm.tsum_eq f, hprod_summ.tsum_prod]
  simp_rw [hinner_tsum]
  rfl

/-- `H(X + Y) ≤ H(X) + H(Y)` and finite entropy is preserved under convolution. -/
theorem hasFiniteEntropy_conv_and_le (P Q : GroupPMF G)
    (hP : P.HasFiniteEntropy) (hQ : Q.HasFiniteEntropy) :
    (P.conv Q).HasFiniteEntropy ∧ (P.conv Q).entropy ≤ P.entropy + Q.entropy := by
  have h1_summ : Summable (fun p : G × G => entTerm (P.pmf p.1) * Q.pmf p.2) :=
    hP.mul_of_nonneg Q.summable (fun x => entTerm_nonneg (P.nonneg x) (P.le_one x)) Q.nonneg
  have h2_summ : Summable (fun p : G × G => P.pmf p.1 * entTerm (Q.pmf p.2)) :=
    P.summable.mul_of_nonneg hQ P.nonneg (fun y => entTerm_nonneg (Q.nonneg y) (Q.le_one y))
  let g : G × G → ℝ := fun p => entTerm (P.pmf p.1) * Q.pmf p.2 + P.pmf p.1 * entTerm (Q.pmf p.2)
  have hg_summ : Summable g := h1_summ.add h2_summ
  have hg_tsum : ∑' p : G × G, g p = P.entropy + Q.entropy := by
    rw [h1_summ.tsum_add h2_summ, tsum_prod_mul_of_nonneg hP Q.summable,
        tsum_prod_mul_of_nonneg P.summable hQ, Q.tsum_one, P.tsum_one, mul_one, one_mul]
    rfl
  let f : G × G → ℝ := fun p =>
    if (P.conv Q).pmf (p.1 + p.2) ≤ 0 then 0
    else -(P.pmf p.1 * Q.pmf p.2) * Real.log ((P.conv Q).pmf (p.1 + p.2))
  have hf_le_g : ∀ p : G × G, f p ≤ g p := by
    intro ⟨x, y⟩; dsimp only [f, g]
    split_ifs with h
    · exact add_nonneg (mul_nonneg (entTerm_nonneg (P.nonneg x) (P.le_one x)) (Q.nonneg y))
        (mul_nonneg (P.nonneg x) (entTerm_nonneg (Q.nonneg y) (Q.le_one y)))
    · by_cases hx : P.pmf x ≤ 0
      · have hx0 : P.pmf x = 0 := le_antisymm hx (P.nonneg x)
        simp [hx0, entTerm_zero]
      · by_cases hy : Q.pmf y ≤ 0
        · have hy0 : Q.pmf y = 0 := le_antisymm hy (Q.nonneg y)
          simp [hy0, entTerm_zero]
        · have hxpos : 0 < P.pmf x := lt_of_not_ge hx
          have hypos : 0 < Q.pmf y := lt_of_not_ge hy
          have hlog : Real.log (P.pmf x * Q.pmf y) ≤ Real.log ((P.conv Q).pmf (x + y)) :=
            Real.log_le_log (mul_pos hxpos hypos) (conv_pmf_ge_mul P Q x y)
          rw [Real.log_mul hxpos.ne' hypos.ne'] at hlog
          unfold entTerm
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc hx),
              ite_eq_right_iff.mpr (fun hc => absurd hc hy)]
          nlinarith [mul_pos hxpos hypos]
  have hf_nonneg : ∀ p : G × G, 0 ≤ f p := by
    intro p; dsimp only [f]
    split_ifs with h
    · exact le_rfl
    · have hpos : 0 < (P.conv Q).pmf (p.1 + p.2) := lt_of_not_ge h
      have hlog : Real.log ((P.conv Q).pmf (p.1 + p.2)) ≤ 0 :=
        Real.log_nonpos hpos.le ((P.conv Q).le_one _)
      nlinarith [mul_nonneg (P.nonneg p.1) (Q.nonneg p.2)]
  have hf_summ : Summable f := Summable.of_nonneg_of_le hf_nonneg hf_le_g hg_summ
  let e : G × G ≃ G × G :=
    { toFun := fun p => (p.1 + p.2, p.1)
      invFun := fun p => (p.2, p.1 - p.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨z, a⟩ => by simp }
  have hf_e_summ : Summable (fun p : G × G => f (e.symm p)) := (e.symm.summable_iff).mpr hf_summ
  have hinner_tsum : ∀ z : G, (∑' a : G, f (e.symm (z, a))) = entTerm ((P.conv Q).pmf z) := by
    intro z
    have hcongr : ∀ a : G, f (e.symm (z, a)) =
        (if (P.conv Q).pmf z ≤ 0 then 0 else -Real.log ((P.conv Q).pmf z)) *
          (P.pmf a * Q.pmf (z - a)) := by
      intro a; dsimp only [f, e, Equiv.coe_fn_symm_mk]
      rw [add_sub_cancel]; split_ifs <;> ring
    simp_rw [hcongr]
    rw [tsum_mul_left, ← conv_pmf_eq]
    unfold entTerm; split_ifs <;> ring
  have hPQ : (P.conv Q).HasFiniteEntropy := by
    have hsigma : Summable (fun z : G => ∑' a : G, f (e.symm (z, a))) :=
      ((summable_prod_of_nonneg (fun p => hf_nonneg (e.symm p))).mp hf_e_summ).2
    exact hsigma.congr hinner_tsum
  refine ⟨hPQ, ?_⟩
  have hconv := conv_term_summable_and_tsum P Q hPQ
  rw [← hconv.2, ← hg_tsum]
  exact hf_summ.tsum_le_tsum hf_le_g hg_summ

lemma hasFiniteEntropy_conv (P Q : GroupPMF G) (hP : P.HasFiniteEntropy) (hQ : Q.HasFiniteEntropy) :
    (P.conv Q).HasFiniteEntropy :=
  (hasFiniteEntropy_conv_and_le P Q hP hQ).1

lemma entropy_conv_le_add (P Q : GroupPMF G) (hP : P.HasFiniteEntropy) (hQ : Q.HasFiniteEntropy) :
    (P.conv Q).entropy ≤ P.entropy + Q.entropy :=
  (hasFiniteEntropy_conv_and_le P Q hP hQ).2

lemma hasFiniteEntropy_convPow [DecidableEq G] (P : GroupPMF G) (hP : P.HasFiniteEntropy) (n : ℕ) :
    (P.convPow n).HasFiniteEntropy := by
  induction n with
  | zero =>
    apply hasFiniteEntropy_of_finite_support
    refine (Set.finite_singleton (0 : G)).subset ?_
    intro x hx
    change 0 < (if x = 0 then (1 : ℝ) else 0) at hx
    by_contra hne
    have hne' : x ≠ 0 := hne
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne')] at hx
    exact lt_irrefl 0 hx
  | succ n ih => exact hasFiniteEntropy_conv _ _ ih hP

/-- `H(X) ≤ H(X + Y)` for independent `X, Y` on `G`. -/
theorem entropy_conv_ge_left (P Q : GroupPMF G)
    (hP : P.HasFiniteEntropy) (hQ : Q.HasFiniteEntropy) :
    P.entropy ≤ (P.conv Q).entropy := by
  have hPQ := hasFiniteEntropy_conv P Q hP hQ
  have hf := conv_term_summable_and_tsum P Q hPQ
  let g1 : G × G → ℝ := fun p => entTerm (P.pmf p.1) * Q.pmf p.2
  have hg1_summ : Summable g1 :=
    hP.mul_of_nonneg Q.summable (fun x => entTerm_nonneg (P.nonneg x) (P.le_one x)) Q.nonneg
  have hg1_tsum : ∑' p : G × G, g1 p = P.entropy := by
    rw [tsum_prod_mul_of_nonneg hP Q.summable, Q.tsum_one, mul_one]; rfl
  let hA : G × G → ℝ := fun p => Q.pmf p.2 * (P.conv Q).pmf (p.1 + p.2)
  let hB : G × G → ℝ := fun p => P.pmf p.1 * Q.pmf p.2
  let e : G × G ≃ G × G :=
    { toFun := fun p => (p.2, p.1 + p.2)
      invFun := fun p => (p.2 - p.1, p.1)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨b, z⟩ => by simp }
  have hA_summ : Summable hA :=
    (e.summable_iff).mpr (Q.summable.mul_of_nonneg (P.conv Q).summable Q.nonneg (P.conv Q).nonneg)
  have hB_summ : Summable hB := P.summable.mul_of_nonneg Q.summable P.nonneg Q.nonneg
  have hA_tsum : ∑' p : G × G, hA p = 1 := by
    rw [← e.symm.tsum_eq hA]
    have hEq : (fun p : G × G => hA (e.symm p)) = fun p => Q.pmf p.1 * (P.conv Q).pmf p.2 := by
      funext ⟨b, z⟩; dsimp only [hA, e, Equiv.coe_fn_symm_mk]; rw [sub_add_cancel]
    rw [hEq, tsum_prod_mul_of_nonneg Q.summable (P.conv Q).summable, Q.tsum_one, (P.conv Q).tsum_one, mul_one]
  have hB_tsum : ∑' p : G × G, hB p = 1 := by
    rw [tsum_prod_mul_of_nonneg P.summable Q.summable, P.tsum_one, Q.tsum_one, mul_one]
  have hpoint : ∀ p : G × G, g1 p - (if (P.conv Q).pmf (p.1 + p.2) ≤ 0 then 0
      else -(P.pmf p.1 * Q.pmf p.2) * Real.log ((P.conv Q).pmf (p.1 + p.2))) ≤ hA p - hB p := by
    intro ⟨x, y⟩; dsimp only [g1, hA, hB]
    by_cases hx : P.pmf x ≤ 0
    · have hx0 : P.pmf x = 0 := le_antisymm hx (P.nonneg x)
      simp only [hx0, entTerm_zero, zero_mul, neg_zero, ite_self, sub_zero]
      exact mul_nonneg (Q.nonneg y) ((P.conv Q).nonneg _)
    · by_cases hy : Q.pmf y ≤ 0
      · have hy0 : Q.pmf y = 0 := le_antisymm hy (Q.nonneg y)
        simp [hy0]
      · have hxpos : 0 < P.pmf x := lt_of_not_ge hx
        have hypos : 0 < Q.pmf y := lt_of_not_ge hy
        have hpos : 0 < (P.conv Q).pmf (x + y) := conv_pmf_pos_of_pos hxpos hypos
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc (not_le.mpr hpos))]
        unfold entTerm
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc hx)]
        have hlog : Real.log ((P.conv Q).pmf (x + y) / P.pmf x) ≤
            (P.conv Q).pmf (x + y) / P.pmf x - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hpos hxpos)
        rw [Real.log_div hpos.ne' hxpos.ne'] at hlog
        have hstep := mul_le_mul_of_nonneg_left hlog (mul_pos hxpos hypos).le
        have hEq : P.pmf x * Q.pmf y * ((P.conv Q).pmf (x + y) / P.pmf x - 1) =
            Q.pmf y * (P.conv Q).pmf (x + y) - P.pmf x * Q.pmf y := by
          field_simp [hxpos.ne']
        linarith
  have htsum := (hg1_summ.sub hf.1).tsum_le_tsum hpoint (hA_summ.sub hB_summ)
  rw [hg1_summ.tsum_sub hf.1, hg1_tsum, hf.2, hA_summ.tsum_sub hB_summ, hA_tsum, hB_tsum, sub_self] at htsum
  linarith

lemma entropy_conv_ge_right (P Q : GroupPMF G)
    (hP : P.HasFiniteEntropy) (hQ : Q.HasFiniteEntropy) :
    Q.entropy ≤ (P.conv Q).entropy := by
  rw [conv_comm]
  exact entropy_conv_ge_left Q P hQ hP

lemma deltaSeq_nonneg [DecidableEq G] (P : GroupPMF G) (hP : P.HasFiniteEntropy) (n : ℕ) :
    0 ≤ P.deltaSeq n := by
  unfold deltaSeq
  have h1 := entropy_conv_ge_left (P.convPow n) P (hasFiniteEntropy_convPow P hP n) hP
  change (P.convPow n).entropy ≤ (P.convPow (n + 1)).entropy at h1
  linarith

/-- Submodularity of entropy of independent sums:
    `H(A + B + C) + H(A) ≤ H(A + B) + H(A + C)`. -/
theorem entropy_conv_submodular (A B C : GroupPMF G)
    (hA : A.HasFiniteEntropy) (hB : B.HasFiniteEntropy) (hC : C.HasFiniteEntropy) :
    ((A.conv B).conv C).entropy + A.entropy ≤ (A.conv B).entropy + (A.conv C).entropy := by
  have hAB := hasFiniteEntropy_conv A B hA hB
  have hAC := hasFiniteEntropy_conv A C hA hC
  have hABC := hasFiniteEntropy_conv (A.conv B) C hAB hC
  let P3 : G × G × G → ℝ := fun p => A.pmf p.1 * (B.pmf p.2.1 * C.pmf p.2.2)
  have hBC_summ : Summable (fun q : G × G => B.pmf q.1 * C.pmf q.2) :=
    B.summable.mul_of_nonneg C.summable B.nonneg C.nonneg
  have hBC_tsum : ∑' q : G × G, B.pmf q.1 * C.pmf q.2 = 1 := by
    rw [tsum_prod_mul_of_nonneg B.summable C.summable, B.tsum_one, C.tsum_one, mul_one]
  have hP3_summ : Summable P3 :=
    A.summable.mul_of_nonneg hBC_summ A.nonneg (fun q => mul_nonneg (B.nonneg _) (C.nonneg _))
  have hP3_tsum : ∑' p, P3 p = 1 := by
    rw [tsum_prod_mul_of_nonneg A.summable hBC_summ, A.tsum_one, hBC_tsum, mul_one]
  let fABC : G × G × G → ℝ := fun p =>
    if ((A.conv B).conv C).pmf (p.1 + p.2.1 + p.2.2) ≤ 0 then 0
    else -P3 p * Real.log (((A.conv B).conv C).pmf (p.1 + p.2.1 + p.2.2))
  let fA : G × G × G → ℝ := fun p => entTerm (A.pmf p.1) * (B.pmf p.2.1 * C.pmf p.2.2)
  let fAB : G × G × G → ℝ := fun p =>
    if (A.conv B).pmf (p.1 + p.2.1) ≤ 0 then 0 else -P3 p * Real.log ((A.conv B).pmf (p.1 + p.2.1))
  let fAC : G × G × G → ℝ := fun p =>
    if (A.conv C).pmf (p.1 + p.2.2) ≤ 0 then 0 else -P3 p * Real.log ((A.conv C).pmf (p.1 + p.2.2))
  let U : G × G × G → ℝ := fun p =>
    if ((A.conv B).conv C).pmf (p.1 + p.2.1 + p.2.2) ≤ 0 then 0
    else B.pmf p.2.1 * C.pmf p.2.2 * (A.conv B).pmf (p.1 + p.2.1) * (A.conv C).pmf (p.1 + p.2.2) /
      ((A.conv B).conv C).pmf (p.1 + p.2.1 + p.2.2)
  have hU_nonneg : ∀ p, 0 ≤ U p := fun p => by
    dsimp only [U]; split_ifs with h
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (B.nonneg _) (C.nonneg _))
        ((A.conv B).nonneg _)) ((A.conv C).nonneg _)) (lt_of_not_ge h).le
  -- Bijection `(a, b, c) ↦ (w, u, v) = (a+b+c, a+b, a+c)`
  let e : G × G × G ≃ G × G × G :=
    { toFun := fun ⟨a, b, c⟩ => (a + b + c, a + b, a + c)
      invFun := fun ⟨w, u, v⟩ => (u + v - w, w - v, w - u)
      left_inv := fun ⟨a, b, c⟩ => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> abel_nf
      right_inv := fun ⟨w, u, v⟩ => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> abel_nf }
  have hU_summ_and_tsum : Summable U ∧ ∑' p, U p = 1 := by
    let U' : G × G × G → ℝ := fun p => U (e.symm p)
    have hU'_eq : ∀ w u v : G, U' (w, u, v) =
        (if ((A.conv B).conv C).pmf w ≤ 0 then 0 else (((A.conv B).conv C).pmf w)⁻¹) *
          (((A.conv B).pmf u * C.pmf (w - u)) * ((A.conv C).pmf v * B.pmf (w - v))) := by
      intro w u v; dsimp only [U', U, e, Equiv.coe_fn_symm_mk]
      have h1 : u + v - w + (w - v) + (w - u) = w := by abel
      have h2 : u + v - w + (w - v) = u := by abel
      have h3 : u + v - w + (w - u) = v := by abel
      rw [h1, h2, h3]; split_ifs <;> ring
    have hsub1 : ∀ w : G, Summable (fun u : G => (A.conv B).pmf u * C.pmf (w - u)) := fun w =>
      Summable.of_nonneg_of_le (fun u => mul_nonneg ((A.conv B).nonneg u) (C.nonneg _))
        (fun u => mul_le_of_le_one_right ((A.conv B).nonneg u) (C.le_one _)) (A.conv B).summable
    have hsub2 : ∀ w : G, Summable (fun v : G => (A.conv C).pmf v * B.pmf (w - v)) := fun w =>
      Summable.of_nonneg_of_le (fun v => mul_nonneg ((A.conv C).nonneg v) (B.nonneg _))
        (fun v => mul_le_of_le_one_right ((A.conv C).nonneg v) (B.le_one _)) (A.conv C).summable
    have hinner_summ : ∀ w : G, Summable (fun uv : G × G => U' (w, uv.1, uv.2)) := by
      intro w
      have hprod := (hsub1 w).mul_of_nonneg (hsub2 w)
        (fun u => mul_nonneg ((A.conv B).nonneg u) (C.nonneg _))
        (fun v => mul_nonneg ((A.conv C).nonneg v) (B.nonneg _))
      have hEq : (fun uv : G × G => U' (w, uv.1, uv.2)) = fun uv =>
          (if ((A.conv B).conv C).pmf w ≤ 0 then 0 else (((A.conv B).conv C).pmf w)⁻¹) *
            (((A.conv B).pmf uv.1 * C.pmf (w - uv.1)) * ((A.conv C).pmf uv.2 * B.pmf (w - uv.2))) := by
        funext ⟨u, v⟩; exact hU'_eq w u v
      rw [hEq]; exact hprod.mul_left _
    have hinner_tsum : ∀ w : G, (∑' uv : G × G, U' (w, uv.1, uv.2)) = ((A.conv B).conv C).pmf w := by
      intro w
      have hEq : (fun uv : G × G => U' (w, uv.1, uv.2)) = fun uv =>
          (if ((A.conv B).conv C).pmf w ≤ 0 then 0 else (((A.conv B).conv C).pmf w)⁻¹) *
            (((A.conv B).pmf uv.1 * C.pmf (w - uv.1)) * ((A.conv C).pmf uv.2 * B.pmf (w - uv.2))) := by
        funext ⟨u, v⟩; exact hU'_eq w u v
      rw [hEq, tsum_mul_left, tsum_prod_mul_of_nonneg (hsub1 w) (hsub2 w)]
      have hs1 : (∑' u : G, (A.conv B).pmf u * C.pmf (w - u)) = ((A.conv B).conv C).pmf w :=
        (conv_pmf_eq (A.conv B) C w).symm
      have hs2 : (∑' v : G, (A.conv C).pmf v * B.pmf (w - v)) = ((A.conv B).conv C).pmf w := by
        have heq : (A.conv C).conv B = (A.conv B).conv C := by
          rw [conv_assoc, conv_comm C B, ← conv_assoc]
        rw [← conv_pmf_eq (A.conv C) B w, heq]
      rw [hs1, hs2]
      split_ifs with h
      · rw [zero_mul]; exact (le_antisymm h (((A.conv B).conv C).nonneg w)).symm
      · have hpos : 0 < ((A.conv B).conv C).pmf w := lt_of_not_ge h
        field_simp [hpos.ne']
    have hU'_summ : Summable U' :=
      (summable_prod_of_nonneg (fun p => hU_nonneg (e.symm p))).mpr
        ⟨hinner_summ, ((A.conv B).conv C).summable.congr fun w => (hinner_tsum w).symm⟩
    refine ⟨(e.symm.summable_iff).mp hU'_summ, ?_⟩
    rw [← e.symm.tsum_eq U]
    change ∑' p : G × G × G, U' p = 1
    rw [hU'_summ.tsum_prod]
    simp_rw [hinner_tsum]
    exact ((A.conv B).conv C).tsum_one
  -- Summability & values for fA, fAB, fAC, fABC
  have hfA : Summable fA ∧ ∑' p, fA p = A.entropy := by
    have hA' : Summable (fun a : G => entTerm (A.pmf a)) := hA
    have hsA := hA'.mul_of_nonneg hBC_summ (fun a => entTerm_nonneg (A.nonneg a) (A.le_one a))
      (fun q => mul_nonneg (B.nonneg q.1) (C.nonneg q.2))
    refine ⟨hsA, ?_⟩
    exact (tsum_prod_mul_of_nonneg hA' hBC_summ).trans (by rw [hBC_tsum, mul_one]; rfl)
  have hfAB : Summable fAB ∧ ∑' p, fAB p = (A.conv B).entropy := by
    have hg := conv_term_summable_and_tsum A B hAB
    let swap : (G × G) × G ≃ G × G × G := Equiv.prodAssoc G G G
    have hEq : (fun p : (G × G) × G => fAB (swap p)) = fun p =>
        (if (A.conv B).pmf (p.1.1 + p.1.2) ≤ 0 then 0
         else -(A.pmf p.1.1 * B.pmf p.1.2) * Real.log ((A.conv B).pmf (p.1.1 + p.1.2))) * C.pmf p.2 := by
      funext ⟨⟨a, b⟩, c⟩; simp only [fAB, P3, swap, Equiv.prodAssoc, Equiv.coe_fn_mk]; split_ifs <;> ring
    have hs : Summable (fun p : (G × G) × G => fAB (swap p)) := by
      rw [hEq]
      refine hg.1.mul_of_nonneg C.summable (fun p => ?_) C.nonneg
      simp only [Pi.zero_apply]
      split_ifs with h
      · exact le_rfl
      · have hpos : 0 < (A.conv B).pmf _ := lt_of_not_ge h
        nlinarith [mul_nonneg (A.nonneg p.1) (B.nonneg p.2), Real.log_nonpos hpos.le ((A.conv B).le_one _)]
    refine ⟨(swap.summable_iff).mp hs, ?_⟩
    rw [← swap.tsum_eq fAB, hEq, tsum_prod_mul_of_nonneg hg.1 C.summable, hg.2, C.tsum_one, mul_one]
  have hfAC : Summable fAC ∧ ∑' p, fAC p = (A.conv C).entropy := by
    have hg := conv_term_summable_and_tsum A C hAC
    let swap : (G × G) × G ≃ G × G × G :=
      { toFun := fun ⟨⟨a, c⟩, b⟩ => (a, b, c)
        invFun := fun ⟨a, b, c⟩ => ((a, c), b)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hEq : (fun p : (G × G) × G => fAC (swap p)) = fun p =>
        (if (A.conv C).pmf (p.1.1 + p.1.2) ≤ 0 then 0
         else -(A.pmf p.1.1 * C.pmf p.1.2) * Real.log ((A.conv C).pmf (p.1.1 + p.1.2))) * B.pmf p.2 := by
      funext ⟨⟨a, c⟩, b⟩; simp only [fAC, P3, swap, Equiv.coe_fn_mk]; split_ifs <;> ring
    have hs : Summable (fun p : (G × G) × G => fAC (swap p)) := by
      rw [hEq]
      refine hg.1.mul_of_nonneg B.summable (fun p => ?_) B.nonneg
      simp only [Pi.zero_apply]
      split_ifs with h
      · exact le_rfl
      · have hpos : 0 < (A.conv C).pmf _ := lt_of_not_ge h
        nlinarith [mul_nonneg (A.nonneg p.1) (C.nonneg p.2), Real.log_nonpos hpos.le ((A.conv C).le_one _)]
    refine ⟨(swap.summable_iff).mp hs, ?_⟩
    rw [← swap.tsum_eq fAC, hEq, tsum_prod_mul_of_nonneg hg.1 B.summable, hg.2, B.tsum_one, mul_one]
  have hfABC : Summable fABC ∧ ∑' p, fABC p = ((A.conv B).conv C).entropy := by
    let e' : G × G × G ≃ G × G × G :=
      { toFun := fun ⟨a, b, c⟩ => (a + b + c, a + b, a)
        invFun := fun ⟨w, u, a⟩ => (a, u - a, w - u)
        left_inv := fun ⟨a, b, c⟩ => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> abel_nf
        right_inv := fun ⟨w, u, a⟩ => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> abel_nf }
    have hfABC_nonneg : ∀ p, 0 ≤ fABC p := fun p => by
      dsimp only [fABC]; split_ifs with h
      · exact le_rfl
      · have hpos : 0 < ((A.conv B).conv C).pmf _ := lt_of_not_ge h
        nlinarith [mul_nonneg (A.nonneg p.1) (mul_nonneg (B.nonneg p.2.1) (C.nonneg p.2.2)),
          Real.log_nonpos hpos.le (((A.conv B).conv C).le_one _)]
    have hbase : ∀ w : G, Summable (fun ua : G × G => A.pmf ua.2 * (B.pmf (ua.1 - ua.2) * C.pmf (w - ua.1))) := by
      intro w
      let e2 : G × G ≃ G × G :=
        { toFun := fun ⟨u, a⟩ => (a, u - a)
          invFun := fun ⟨a, b⟩ => (a + b, a)
          left_inv := fun ⟨u, a⟩ => by simp
          right_inv := fun ⟨a, b⟩ => by simp }
      have hABs : Summable (fun ua : G × G => A.pmf ua.2 * B.pmf (ua.1 - ua.2)) :=
        (e2.summable_iff).mpr (A.summable.mul_of_nonneg B.summable A.nonneg B.nonneg)
      refine Summable.of_nonneg_of_le
        (fun ua => mul_nonneg (A.nonneg _) (mul_nonneg (B.nonneg _) (C.nonneg _)))
        (fun ua => by rw [← mul_assoc]; exact mul_le_of_le_one_right (mul_nonneg (A.nonneg _) (B.nonneg _)) (C.le_one _)) hABs
    have hinner_eq : ∀ w : G, (fun ua : G × G => fABC (e'.symm (w, ua.1, ua.2))) = fun ua =>
        (if ((A.conv B).conv C).pmf w ≤ 0 then 0 else -Real.log (((A.conv B).conv C).pmf w)) *
          (A.pmf ua.2 * (B.pmf (ua.1 - ua.2) * C.pmf (w - ua.1))) := by
      intro w; funext ⟨u, a⟩; dsimp only [fABC, P3, e', Equiv.coe_fn_symm_mk]
      have h1 : a + (u - a) + (w - u) = w := by abel
      rw [h1]; split_ifs <;> ring
    have hinner_s : ∀ w : G, Summable (fun ua : G × G => fABC (e'.symm (w, ua.1, ua.2))) := fun w => by
      rw [hinner_eq w]; exact (hbase w).mul_left _
    have hinner_t : ∀ w : G, (∑' ua : G × G, fABC (e'.symm (w, ua.1, ua.2))) =
        entTerm (((A.conv B).conv C).pmf w) := by
      intro w
      rw [hinner_eq w, tsum_mul_left, (hbase w).tsum_prod]
      have hsum : (∑' u : G, ∑' a : G, A.pmf a * (B.pmf (u - a) * C.pmf (w - u))) =
          ((A.conv B).conv C).pmf w := by
        rw [conv_pmf_eq]
        refine tsum_congr fun u => ?_
        rw [conv_pmf_eq, ← tsum_mul_right]
        refine tsum_congr fun a => by ring
      rw [hsum]; unfold entTerm; split_ifs <;> ring
    have hprod_s : Summable (fun p : G × G × G => fABC (e'.symm p)) :=
      (summable_prod_of_nonneg (fun p => hfABC_nonneg (e'.symm p))).mpr
        ⟨hinner_s, hABC.congr fun w => (hinner_t w).symm⟩
    refine ⟨(e'.symm.summable_iff).mp hprod_s, ?_⟩
    rw [← e'.symm.tsum_eq fABC, hprod_s.tsum_prod]
    simp_rw [hinner_t]; rfl
  have hpoint : ∀ p : G × G × G, fABC p + fA p - fAB p - fAC p ≤ U p - P3 p := by
    intro ⟨a, b, c⟩; dsimp only [fABC, fA, fAB, fAC, U, P3]
    by_cases ha : A.pmf a ≤ 0
    · have ha0 : A.pmf a = 0 := le_antisymm ha (A.nonneg a)
      simp only [ha0, entTerm_zero, zero_mul, neg_zero, ite_self, add_zero, sub_zero]
      split_ifs with h
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (B.nonneg b) (C.nonneg c))
          ((A.conv B).nonneg _)) ((A.conv C).nonneg _)) (lt_of_not_ge h).le
    · by_cases hb : B.pmf b ≤ 0
      · have hb0 : B.pmf b = 0 := le_antisymm hb (B.nonneg b)
        simp [hb0]
      · by_cases hc : C.pmf c ≤ 0
        · have hc0 : C.pmf c = 0 := le_antisymm hc (C.nonneg c)
          simp [hc0]
        · have hap : 0 < A.pmf a := lt_of_not_ge ha
          have hbp : 0 < B.pmf b := lt_of_not_ge hb
          have hcp : 0 < C.pmf c := lt_of_not_ge hc
          have habp : 0 < (A.conv B).pmf (a + b) := conv_pmf_pos_of_pos hap hbp
          have hacp : 0 < (A.conv C).pmf (a + c) := conv_pmf_pos_of_pos hap hcp
          have habcp : 0 < ((A.conv B).conv C).pmf (a + b + c) := conv_pmf_pos_of_pos habp hcp
          simp only [not_le.mpr habcp, not_le.mpr habp, not_le.mpr hacp, ite_false]
          unfold entTerm
          simp only [ha, ite_false]
          have hratio : 0 < ((A.conv B).pmf (a + b) * (A.conv C).pmf (a + c)) /
              (A.pmf a * ((A.conv B).conv C).pmf (a + b + c)) :=
            div_pos (mul_pos habp hacp) (mul_pos hap habcp)
          have hlog := Real.log_le_sub_one_of_pos hratio
          rw [Real.log_div (mul_pos habp hacp).ne' (mul_pos hap habcp).ne',
              Real.log_mul habp.ne' hacp.ne', Real.log_mul hap.ne' habcp.ne'] at hlog
          have hp3pos : 0 < A.pmf a * (B.pmf b * C.pmf c) := mul_pos hap (mul_pos hbp hcp)
          have hstep := mul_le_mul_of_nonneg_left hlog hp3pos.le
          have hR : A.pmf a * (B.pmf b * C.pmf c) *
              ((A.conv B).pmf (a + b) * (A.conv C).pmf (a + c) /
                (A.pmf a * ((A.conv B).conv C).pmf (a + b + c)) - 1) =
              B.pmf b * C.pmf c * (A.conv B).pmf (a + b) * (A.conv C).pmf (a + c) /
                ((A.conv B).conv C).pmf (a + b + c) - A.pmf a * (B.pmf b * C.pmf c) := by
            field_simp [hap.ne', habcp.ne']
          linarith
  have hL_summ := ((hfABC.1.add hfA.1).sub hfAB.1).sub hfAC.1
  have hR_summ := hU_summ_and_tsum.1.sub hP3_summ
  have htsum := hL_summ.tsum_le_tsum hpoint hR_summ
  rw [((hfABC.1.add hfA.1).sub hfAB.1).tsum_sub hfAC.1,
      (hfABC.1.add hfA.1).tsum_sub hfAB.1,
      hfABC.1.tsum_add hfA.1,
      hfABC.2, hfA.2, hfAB.2, hfAC.2,
      hU_summ_and_tsum.1.tsum_sub hP3_summ, hU_summ_and_tsum.2, hP3_tsum, sub_self] at htsum
  linarith

/-- `δ_n(P) = H(S_{n+1}) - H(S_n)` is nonincreasing in `n ≥ 1`. -/
theorem deltaSeq_antitone [DecidableEq G] (P : GroupPMF G) (hP : P.HasFiniteEntropy) :
    Antitone (fun n : ℕ => P.deltaSeq n) := by
  refine antitone_nat_of_succ_le fun n => ?_
  unfold deltaSeq
  have hsub := entropy_conv_submodular (P.convPow n) P P
    (hasFiniteEntropy_convPow P hP n) hP hP
  change (P.convPow (n + 2)).entropy + (P.convPow n).entropy ≤
    (P.convPow (n + 1)).entropy + (P.convPow (n + 1)).entropy at hsub
  linarith

end GroupPMF

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
