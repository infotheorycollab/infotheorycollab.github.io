import InfoTheory.PaperProofs.BinaryMultiplierTwcConverseSupport.BasicDefs
import InfoTheory.Known.Certificates.BinaryMultiplierTwoWayChannel

/-!
# Propositions 1 and 3: Closed Form of the Hekstra–Willems Region and Lagrangian Dual Bound

Proves:
- **Proposition 1 (`prop:hw_closed_form`)**: For `hwParallelChannel`, `I(X₁; X₂ | Y, B, U) = 0`
  identically, so the DB constraint holds iff `X₁ ⊥ X₂ | U`; closed-form evaluation of
  `r₁, r₂, O₁, O₂`, and equality `C_HW = bmcHWParallelChannelBound`.
- **Proposition 3 (`prop:hw_dual`)**: For every `λ ∈ [0, 1]` and `t₀ ∈ (0, 1)`,
  `C_HW ≤ max_{(a,b) ∈ [0,1]²} gDual λ t₀ a b`, with attainment by continuity on `[0, 1]²`,
  plus `0 ≤ rho1 a b ≤ binaryEntropy a` and `0 ≤ rho2 a b ≤ binaryEntropy b`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known
open InfoTheory.Problems.BinaryMultiplierTwoWayChannel

namespace InfoTheory.PaperProofs.BinaryMultiplierTwcConverse

/-! ### Helper lemmas for `ProbDist`, `negPLogP`, and `binaryEntropy` -/

lemma probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q
  congr
  funext a
  exact h a

lemma probDist_prod_fst {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α) (Q : ProbDist β) :
    (P.prod Q).fst = P := by
  apply probDist_ext; intro a
  simp only [ProbDist.fst, ProbDist.prod, ← Finset.mul_sum, Q.sum_one, mul_one]

lemma probDist_prod_snd {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α) (Q : ProbDist β) :
    (P.prod Q).snd = Q := by
  apply probDist_ext; intro b
  simp only [ProbDist.snd, ProbDist.prod, ← Finset.sum_mul, P.sum_one, one_mul]

lemma negPLogP_mul_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negPLogP (a * b) = b * negPLogP a + a * negPLogP b := by
  unfold negPLogP log2
  by_cases ha0 : a = 0
  · subst ha0; simp
  by_cases hb0 : b = 0
  · subst hb0; simp
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hab : 0 < a * b := mul_pos hap hbp
  simp only [not_le.mpr hap, not_le.mpr hbp, not_le.mpr hab, ↓reduceIte]
  rw [Real.log_mul hap.ne' hbp.ne']
  ring

lemma negPLogP_add_negPLogP_eq_mul_binaryEntropy {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negPLogP a + negPLogP b = negPLogP (a + b) + (a + b) * binaryEntropy (a / (a + b)) := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    simp [negPLogP_zero, binaryEntropy_zero]
  have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
  have hq0 : 0 ≤ a / (a + b) := div_nonneg ha hpos.le
  have h1q : 1 - a / (a + b) = b / (a + b) := by
    field_simp [hpos.ne']; ring
  have hq1 : 0 ≤ b / (a + b) := div_nonneg hb hpos.le
  unfold binaryEntropy
  rw [h1q]
  have h1 := negPLogP_mul_nonneg hpos.le hq0
  have h2 := negPLogP_mul_nonneg hpos.le hq1
  rw [mul_div_cancel₀ a hpos.ne'] at h1
  rw [mul_div_cancel₀ b hpos.ne'] at h2
  have hsum : a / (a + b) + b / (a + b) = 1 := by field_simp [hpos.ne']
  linarith [show a / (a + b) * negPLogP (a + b) + b / (a + b) * negPLogP (a + b) =
      negPLogP (a + b) by rw [← add_mul, hsum, one_mul]]

/-- Helper joint distribution on `Bool × Bool × Bool × Bool` for a concrete `Bool`-output kernel. -/
noncomputable def hwConcreteJoint (q : ProbDist (Bool × Bool)) :
    ProbDist (Bool × Bool × Bool × Bool) :=
  inducedCondJoint hwParallelChannel q

/-! ### Proposition 1: Closed Form of the Hekstra–Willems Region -/

/-- Under `hwParallelChannel`, `I(X₁; X₂ | Y, B) = 0` for every input law `q`. -/
theorem hw_cond_residualDep_eq_zero (q : ProbDist (Bool × Bool)) :
    condMutualInfo ((inducedCondJoint hwParallelChannel q).map
      (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))) = 0 := by
  change condMutualInfo ((hwConcreteJoint q).map
      (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))) = 0
  unfold condMutualInfo shannonEntropy hwConcreteJoint
  dsimp only
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ProbDist.map, inducedCondJoint,
    hwParallelChannel, mkBinaryAdaptiveParallelChannel, hwKernelFor,
    ProbDist.bernoulli, bmcOutput, Prod.mk.injEq,
    Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and,
    and_self, and_true, true_and, and_false, false_and,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, negPLogP_zero]
  ring

/-- `I(X₁; X₂ | Y, B, U) = 0` identically for `hwParallelChannel`. -/
theorem hw_residualDep_eq_zero {U : Type*} [Fintype U] (P : ProbDist (U × Bool × Bool)) :
    dbResidualDep hwParallelChannel P = 0 := by
  unfold dbResidualDep
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [hw_cond_residualDep_eq_zero, mul_zero]

/-- For a binary pair `q`, `mutualInfo q = 0 ↔ q = q.fst.prod q.snd`. -/
lemma binary_mutualInfo_eq_zero_iff (q : ProbDist (Bool × Bool)) :
    mutualInfo q = 0 ↔ q = q.fst.prod q.snd := by
  have hkl : mutualInfo q = klDivergence q (q.fst.prod q.snd) :=
    InfoTheory.Bridge.mutualInfo_eq_klDivergence q
  have hac : AbsCont q (q.fst.prod q.snd) := by
    intro ⟨a, b⟩ h0
    simp only [ProbDist.prod] at h0
    rcases mul_eq_zero.mp h0 with ha | hb
    · have hle := pmf_le_fst q a b
      linarith [q.nonneg (a, b)]
    · have hle := pmf_le_snd q a b
      linarith [q.nonneg (a, b)]
  rw [hkl, klDivergence_eq_zero_iff q (q.fst.prod q.snd) hac]

/-- The DB constraint for `hwParallelChannel` holds iff `X₁ ⊥ X₂ | U = u` on every positive-weight atom. -/
theorem hw_db_constraint_iff {U : Type*} [Fintype U] (P : ProbDist (U × Bool × Bool)) :
    dbInputDep P ≤ dbResidualDep hwParallelChannel P ↔
      ∀ u : U, 0 < auxWeight P u →
        conditionalInputDist P u = (conditionalInputDist P u).fst.prod (conditionalInputDist P u).snd := by
  rw [hw_residualDep_eq_zero]
  unfold dbInputDep
  have hnonneg : ∀ u : U, 0 ≤ auxWeight P u * mutualInfo (conditionalInputDist P u) :=
    fun u => mul_nonneg (auxWeight_nonneg P u) (mutualInfo_nonneg _)
  constructor
  · intro hle u hu
    have hsum0 : ∑ v : U, auxWeight P v * mutualInfo (conditionalInputDist P v) = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun v _ => hnonneg v)
    have hterm : auxWeight P u * mutualInfo (conditionalInputDist P u) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hnonneg v)).mp hsum0 u (Finset.mem_univ u)
    have hmi : mutualInfo (conditionalInputDist P u) = 0 :=
      (mul_eq_zero.mp hterm).resolve_left hu.ne'
    exact (binary_mutualInfo_eq_zero_iff _).mp hmi
  · intro hind
    have hsum0 : ∑ u : U, auxWeight P u * mutualInfo (conditionalInputDist P u) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu : auxWeight P u = 0
      · rw [hu, zero_mul]
      · have hpos : 0 < auxWeight P u := lt_of_le_of_ne (auxWeight_nonneg P u) (Ne.symm hu)
        rw [(binary_mutualInfo_eq_zero_iff _).mpr (hind u hpos), mul_zero]
    linarith

/-- Pointwise evaluation of `I(X₁; Y, B | X₂)` for product input `Bern(α) × Bern(β)` under `F_HW`. -/
theorem hw_condRate1_prod {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    condMutualInfo ((inducedCondJoint hwParallelChannel
      ((ProbDist.bernoulli α hα0 hα1).prod (ProbDist.bernoulli β hβ0 hβ1))).map
      (fun t => (t.1, (t.2.2.1, t.2.2.2), t.2.1))) = rho1 α β := by
  set q := (ProbDist.bernoulli α hα0 hα1).prod (ProbDist.bernoulli β hβ0 hβ1)
  change condMutualInfo ((hwConcreteJoint q).map
      (fun t => (t.1, (t.2.2.1, t.2.2.2), t.2.1))) = rho1 α β
  have hqfst : q.fst.pmf true = α := by
    rw [probDist_prod_fst]; simp [ProbDist.bernoulli]
  have hqsnd : q.snd.pmf true = β := by
    rw [probDist_prod_snd]; simp [ProbDist.bernoulli]
  set p := hwCrossover α β
  have hp0 : 0 ≤ p := by
    unfold p hwCrossover
    exact div_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hβ1))
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) hβ0) (mul_nonneg hα0 (sub_nonneg.mpr hβ1)))
  have hp1 : p ≤ 1 := by
    unfold p hwCrossover
    by_cases hden : (1 - α) * β + α * (1 - β) = 0
    · rw [hden, div_zero]; exact zero_le_one
    · have hpos : 0 < (1 - α) * β + α * (1 - β) :=
        lt_of_le_of_ne
          (add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) hβ0) (mul_nonneg hα0 (sub_nonneg.mpr hβ1)))
          (Ne.symm hden)
      rw [div_le_one hpos]; nlinarith
  unfold condMutualInfo shannonEntropy hwConcreteJoint
  dsimp only
  simp only [inducedCondJoint, hwParallelChannel, mkBinaryAdaptiveParallelChannel, hqfst, hqsnd]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ProbDist.map, hwKernelFor, q,
    ProbDist.prod, ProbDist.bernoulli, bmcOutput, Prod.mk.injEq,
    Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and,
    and_self, and_true, true_and, and_false, false_and,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    sub_zero, sub_self, sub_sub_cancel,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, negPLogP_zero]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hαβ_eq : α * (1 - β) + (1 - α) * (1 - β) * p = (1 - β) * (1 - (1 - α) * (1 - p)) := by ring
  have hαβ_eq' : (1 - α) * (1 - β) * p + α * (1 - β) = (1 - β) * (1 - (1 - α) * (1 - p)) := by ring
  have h1_αβ_eq : (1 - α) * (1 - β) * (1 - p) = (1 - β) * ((1 - α) * (1 - p)) := by ring
  have hsum_t : α * β + (1 - α) * β = β := by ring
  have hsum_t' : (1 - α) * β + α * β = β := by ring
  have hsum_p : (1 - α) * (1 - β) * (1 - p) + (1 - α) * (1 - β) * p = (1 - α) * (1 - β) := by ring
  have hsum_p' : (1 - α) * (1 - β) * p + (1 - α) * (1 - β) * (1 - p) = (1 - α) * (1 - β) := by ring
  have hsum_pb : α * (1 - β) + ((1 - α) * (1 - β) * (1 - p) + (1 - α) * (1 - β) * p) = 1 - β := by ring
  have hsum_pb' : (1 - α) * (1 - β) * (1 - p) + (α * (1 - β) + (1 - α) * (1 - β) * p) = 1 - β := by ring
  change _ = rho1 α β
  have hsubp : 1 - (1 - hwCrossover α β) = p := by dsimp only [p]; ring
  have hp_eq : hwCrossover α β = p := rfl
  simp only [hp_eq, hsum_t, hsum_t', hsum_p, hsum_p']
  simp only [show α * (1 - β) + (1 - α) * (1 - β) = 1 - β by ring,
    hαβ_eq, hαβ_eq', h1_αβ_eq]
  have e1 := negPLogP_mul_nonneg hα0 hβ0
  have e2 := negPLogP_mul_nonneg h1α hβ0
  have e3 := negPLogP_mul_nonneg h1β (show 0 ≤ 1 - (1 - α) * (1 - p) by nlinarith)
  have e4 := negPLogP_mul_nonneg h1β (mul_nonneg h1α h1p)
  have e5 := negPLogP_mul_nonneg (mul_nonneg h1α h1β) hp0
  have e7 := negPLogP_mul_nonneg h1α h1β
  have e8 := negPLogP_mul_nonneg hα0 h1β
  have e9 := negPLogP_mul_nonneg h1α h1p
  unfold rho1 binaryEntropy
  dsimp only [p]
  rw [e1, e2, e3, e4, e5, e7, e8, e9]
  ring

/-- Pointwise evaluation of `I(X₂; Y, B | X₁)` for product input `Bern(α) × Bern(β)` under `F_HW`. -/
theorem hw_condRate2_prod {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    condMutualInfo ((inducedCondJoint hwParallelChannel
      ((ProbDist.bernoulli α hα0 hα1).prod (ProbDist.bernoulli β hβ0 hβ1))).map
      (fun t => (t.2.1, (t.2.2.1, t.2.2.2), t.1))) = rho2 α β := by
  set q := (ProbDist.bernoulli α hα0 hα1).prod (ProbDist.bernoulli β hβ0 hβ1)
  change condMutualInfo ((hwConcreteJoint q).map
      (fun t => (t.2.1, (t.2.2.1, t.2.2.2), t.1))) = rho2 α β
  have hqfst : q.fst.pmf true = α := by
    rw [probDist_prod_fst]; simp [ProbDist.bernoulli]
  have hqsnd : q.snd.pmf true = β := by
    rw [probDist_prod_snd]; simp [ProbDist.bernoulli]
  set p := hwCrossover α β
  have hp0 : 0 ≤ p := by
    unfold p hwCrossover
    exact div_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hβ1))
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) hβ0) (mul_nonneg hα0 (sub_nonneg.mpr hβ1)))
  have hp1 : p ≤ 1 := by
    unfold p hwCrossover
    by_cases hden : (1 - α) * β + α * (1 - β) = 0
    · rw [hden, div_zero]; exact zero_le_one
    · have hpos : 0 < (1 - α) * β + α * (1 - β) :=
        lt_of_le_of_ne
          (add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) hβ0) (mul_nonneg hα0 (sub_nonneg.mpr hβ1)))
          (Ne.symm hden)
      rw [div_le_one hpos]; nlinarith
  unfold condMutualInfo shannonEntropy hwConcreteJoint
  dsimp only
  simp only [inducedCondJoint, hwParallelChannel, mkBinaryAdaptiveParallelChannel, hqfst, hqsnd]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ProbDist.map, hwKernelFor, q,
    ProbDist.prod, ProbDist.bernoulli, bmcOutput, Prod.mk.injEq,
    Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and,
    and_self, and_true, true_and, and_false, false_and,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    sub_zero, sub_self, sub_sub_cancel,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, negPLogP_zero]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1_eq : (1 - α) * β + (1 - α) * (1 - β) * (1 - p) = (1 - α) * (1 - (1 - β) * p) := by ring
  have h1_eq' : (1 - α) * (1 - β) * (1 - p) + (1 - α) * β = (1 - α) * (1 - (1 - β) * p) := by ring
  have h2_eq : (1 - α) * (1 - β) * p = (1 - α) * ((1 - β) * p) := by ring
  have hsum_t : α * β + α * (1 - β) = α := by ring
  have hsum_t' : α * (1 - β) + α * β = α := by ring
  have hsum_p : (1 - α) * (1 - β) * (1 - p) + (1 - α) * (1 - β) * p = (1 - α) * (1 - β) := by ring
  have hsum_p' : (1 - α) * (1 - β) * p + (1 - α) * (1 - β) * (1 - p) = (1 - α) * (1 - β) := by ring
  have hsum_pb : (1 - α) * β + ((1 - α) * (1 - β) * (1 - p) + (1 - α) * (1 - β) * p) = 1 - α := by ring
  have hsum_pb' : ((1 - α) * β + (1 - α) * (1 - β) * (1 - p)) + (1 - α) * (1 - β) * p = 1 - α := by ring
  have hsubp : 1 - (1 - hwCrossover α β) = p := by dsimp only [p]; ring
  have hp_eq : hwCrossover α β = p := rfl
  simp only [hp_eq, hsum_t, hsum_t', hsum_p, hsum_p']
  simp only [show (1 - α) * β + (1 - α) * (1 - β) = 1 - α by ring,
    h1_eq, h1_eq', h2_eq]
  have e1 := negPLogP_mul_nonneg hα0 hβ0
  have e2 := negPLogP_mul_nonneg hα0 h1β
  have e3 := negPLogP_mul_nonneg h1α (show 0 ≤ 1 - (1 - β) * p by nlinarith)
  have e4 := negPLogP_mul_nonneg h1α (mul_nonneg h1β hp0)
  have e6 := negPLogP_mul_nonneg (mul_nonneg h1α h1β) h1p
  have e7 := negPLogP_mul_nonneg h1α h1β
  have e8 := negPLogP_mul_nonneg h1α hβ0
  have e9 := negPLogP_mul_nonneg h1β hp0
  unfold rho2 binaryEntropy
  dsimp only [p]
  rw [e1, e2, e3, e4, e6, e7, e8, e9]
  ring

/-- Closed form of `O₁ = I(X₁; Y | X₂) = P₂ h(P₁₁ / P₂)`. -/
theorem bmcRate1Ungenied_eq (q : ProbDist (Bool × Bool)) :
    bmcRate1Ungenied q = q.snd.pmf true * binaryEntropy (q.pmf (true, true) / q.snd.pmf true) := by
  unfold bmcRate1Ungenied condMutualInfo shannonEntropy
  dsimp only
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ProbDist.map, ProbDist.snd,
    bmcOutput, Prod.mk.injEq, Bool.and_true, Bool.and_false,
    and_true, and_false, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    add_zero, zero_add, negPLogP_zero]
  have h1 := negPLogP_add_negPLogP_eq_mul_binaryEntropy (q.nonneg (true, true)) (q.nonneg (false, true))
  linarith

/-- Closed form of `O₂ = I(X₂; Y | X₁) = P₁ h(P₁₁ / P₁)`. -/
theorem bmcRate2Ungenied_eq (q : ProbDist (Bool × Bool)) :
    bmcRate2Ungenied q = q.fst.pmf true * binaryEntropy (q.pmf (true, true) / q.fst.pmf true) := by
  unfold bmcRate2Ungenied condMutualInfo shannonEntropy
  dsimp only
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ProbDist.map, ProbDist.fst,
    bmcOutput, Prod.mk.injEq, Bool.and_true, Bool.and_false,
    and_true, and_false, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    add_zero, zero_add, negPLogP_zero]
  have h1 := negPLogP_add_negPLogP_eq_mul_binaryEntropy (q.nonneg (true, true)) (q.nonneg (true, false))
  linarith

/-- Helper: any distribution `q : ProbDist Bool` equals `ProbDist.bernoulli (q.pmf true) _ _`. -/
lemma probDist_bool_eq_bernoulli (q : ProbDist Bool) :
    q = ProbDist.bernoulli (q.pmf true) (q.nonneg true) (pmf_le_one q true) := by
  apply probDist_ext
  intro b
  cases b
  · simp only [ProbDist.bernoulli, Bool.false_eq_true, ↓reduceIte]
    have hs := q.sum_one
    simp only [Fintype.sum_bool] at hs
    linarith
  · simp [ProbDist.bernoulli]

/-- **Proposition 1 (`prop:hw_closed_form`)**: Complete closed-form characterization of `R_HW`. -/
theorem hw_region_closed_form (R₁ R₂ : ℝ) :
    (R₁, R₂) ∈ R_HW ↔
      0 ≤ R₁ ∧ 0 ≤ R₂ ∧
      ∃ (k : ℕ) (w α β : Fin k → ℝ),
        (∀ u, 0 ≤ w u) ∧ (∑ u, w u = 1) ∧
        (∀ u, 0 ≤ α u ∧ α u ≤ 1) ∧ (∀ u, 0 ≤ β u ∧ β u ≤ 1) ∧
        let P₁ := ∑ u, w u * α u
        let P₂ := ∑ u, w u * β u
        let P₁₁ := ∑ u, w u * (α u * β u)
        R₁ ≤ min (∑ u, w u * rho1 (α u) (β u)) (P₂ * binaryEntropy (P₁₁ / P₂)) ∧
        R₂ ≤ min (∑ u, w u * rho2 (α u) (β u)) (P₁ * binaryEntropy (P₁₁ / P₁)) := by
  constructor
  · rintro ⟨hR₁, hR₂, k, P, hdb, h1, h2⟩
    refine ⟨hR₁, hR₂, k, fun u => auxWeight P u,
      fun u => (conditionalInputDist P u).fst.pmf true,
      fun u => (conditionalInputDist P u).snd.pmf true,
      fun u => auxWeight_nonneg P u, sum_auxWeight P,
      fun u => ⟨(conditionalInputDist P u).fst.nonneg true, pmf_le_one _ true⟩,
      fun u => ⟨(conditionalInputDist P u).snd.nonneg true, pmf_le_one _ true⟩, ?_⟩
    have hind := (hw_db_constraint_iff P).mp hdb
    have hq_eq : ∀ u : Fin k, 0 < auxWeight P u →
        conditionalInputDist P u =
          (ProbDist.bernoulli ((conditionalInputDist P u).fst.pmf true)
            ((conditionalInputDist P u).fst.nonneg true) (pmf_le_one _ true)).prod
          (ProbDist.bernoulli ((conditionalInputDist P u).snd.pmf true)
            ((conditionalInputDist P u).snd.nonneg true) (pmf_le_one _ true)) := by
      intro u hu
      calc conditionalInputDist P u
          = (conditionalInputDist P u).fst.prod (conditionalInputDist P u).snd := hind u hu
        _ = _ := by
            congr 1
            · exact probDist_bool_eq_bernoulli _
            · exact probDist_bool_eq_bernoulli _
    have hr1 : dbRate1Cond hwParallelChannel P =
        ∑ u, auxWeight P u * rho1 ((conditionalInputDist P u).fst.pmf true)
          ((conditionalInputDist P u).snd.pmf true) := by
      unfold dbRate1Cond
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : auxWeight P u = 0
      · simp [hu]
      · have hpos : 0 < auxWeight P u := lt_of_le_of_ne (auxWeight_nonneg P u) (Ne.symm hu)
        congr 1
        have hstep := congrArg
          (fun d => condMutualInfo ((inducedCondJoint hwParallelChannel d).map
            (fun t => (t.1, (t.2.2.1, t.2.2.2), t.2.1)))) (hq_eq u hpos)
        exact hstep.trans (hw_condRate1_prod _ _ _ _)
    have hr2 : dbRate2Cond hwParallelChannel P =
        ∑ u, auxWeight P u * rho2 ((conditionalInputDist P u).fst.pmf true)
          ((conditionalInputDist P u).snd.pmf true) := by
      unfold dbRate2Cond
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : auxWeight P u = 0
      · simp [hu]
      · have hpos : 0 < auxWeight P u := lt_of_le_of_ne (auxWeight_nonneg P u) (Ne.symm hu)
        congr 1
        have hstep := congrArg
          (fun d => condMutualInfo ((inducedCondJoint hwParallelChannel d).map
            (fun t => (t.2.1, (t.2.2.1, t.2.2.2), t.1)))) (hq_eq u hpos)
        exact hstep.trans (hw_condRate2_prod _ _ _ _)
    have hP_entry : ∀ x : Bool × Bool,
        (marginalInputs P).pmf x = ∑ u, auxWeight P u * (conditionalInputDist P u).pmf x := by
      intro x
      simp only [marginalInputs, ProbDist.snd]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold conditionalInputDist auxWeight
      by_cases hpos : 0 < ∑ y : Bool × Bool, P.pmf (u, y)
      · simp only [hpos, ↓reduceDIte]
        field_simp [hpos.ne']
      · simp only [hpos, ↓reduceDIte]
        have h0 : ∑ y : Bool × Bool, P.pmf (u, y) = 0 :=
          le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg fun y _ => P.nonneg (u, y))
        have hx0 : P.pmf (u, x) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => P.nonneg (u, y))).mp h0 x (Finset.mem_univ x)
        simp [h0, hx0]
    have hP₁ : (marginalInputs P).fst.pmf true =
        ∑ u, auxWeight P u * (conditionalInputDist P u).fst.pmf true := by
      simp only [ProbDist.fst, hP_entry, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hP₂ : (marginalInputs P).snd.pmf true =
        ∑ u, auxWeight P u * (conditionalInputDist P u).snd.pmf true := by
      simp only [ProbDist.snd, hP_entry, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hP₁₁ : (marginalInputs P).pmf (true, true) =
        ∑ u, auxWeight P u *
          ((conditionalInputDist P u).fst.pmf true * (conditionalInputDist P u).snd.pmf true) := by
      rw [hP_entry]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : auxWeight P u = 0
      · simp [hu]
      · have hpos : 0 < auxWeight P u := lt_of_le_of_ne (auxWeight_nonneg P u) (Ne.symm hu)
        congr 1
        have h := congrArg (fun d : ProbDist (Bool × Bool) => d.pmf (true, true)) (hind u hpos)
        simpa [ProbDist.prod] using h
    rw [hr1, bmcRate1Ungenied_eq, hP₂, hP₁₁] at h1
    rw [hr2, bmcRate2Ungenied_eq, hP₁, hP₁₁] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨hR₁, hR₂, k, w, α, β, hw, hw1, hα, hβ, h1, h2⟩
    let Q : Fin k → ProbDist (Bool × Bool) := fun u =>
      (ProbDist.bernoulli (α u) (hα u).1 (hα u).2).prod
      (ProbDist.bernoulli (β u) (hβ u).1 (hβ u).2)
    let P : ProbDist (Fin k × Bool × Bool) :=
      { pmf := fun t => w t.1 * (Q t.1).pmf t.2
        nonneg := fun t => mul_nonneg (hw t.1) ((Q t.1).nonneg t.2)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, (Q _).sum_one, mul_one]
          exact hw1 }
    have hW : ∀ u, auxWeight P u = w u := by
      intro u; unfold auxWeight
      dsimp only [P]
      rw [← Finset.mul_sum, (Q u).sum_one, mul_one]
    have hcond : ∀ u, 0 < w u → conditionalInputDist P u = Q u := by
      intro u hu
      apply probDist_ext
      intro x
      have hwu : ∑ y : Bool × Bool, P.pmf (u, y) = w u := hW u
      unfold conditionalInputDist
      simp only [hwu, hu, ↓reduceDIte, P]
      rw [mul_div_cancel_left₀ _ hu.ne']
    refine ⟨hR₁, hR₂, k, P, ?_, ?_, ?_⟩
    · rw [hw_db_constraint_iff]
      intro u hu
      rw [hW u] at hu
      rw [hcond u hu]
      dsimp only [Q]
      rw [probDist_prod_fst, probDist_prod_snd]
    · have hr1 : dbRate1Cond hwParallelChannel P = ∑ u, w u * rho1 (α u) (β u) := by
        unfold dbRate1Cond
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hW u]
        by_cases hu : w u = 0
        · simp [hu]
        · have hpos : 0 < w u := lt_of_le_of_ne (hw u) (Ne.symm hu)
          rw [hcond u hpos]; dsimp only [Q]; rw [hw_condRate1_prod]
      have hP₂ : (marginalInputs P).snd.pmf true = ∑ u, w u * β u := by
        simp only [marginalInputs, ProbDist.snd, P, Q, ProbDist.prod, ProbDist.bernoulli,
          Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_; ring
      have hP₁₁ : (marginalInputs P).pmf (true, true) = ∑ u, w u * (α u * β u) := by
        simp only [marginalInputs, ProbDist.snd, P, Q, ProbDist.prod, ProbDist.bernoulli, ↓reduceIte]
      rw [hr1, bmcRate1Ungenied_eq, hP₂, hP₁₁]
      exact h1
    · have hr2 : dbRate2Cond hwParallelChannel P = ∑ u, w u * rho2 (α u) (β u) := by
        unfold dbRate2Cond
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hW u]
        by_cases hu : w u = 0
        · simp [hu]
        · have hpos : 0 < w u := lt_of_le_of_ne (hw u) (Ne.symm hu)
          rw [hcond u hpos]; dsimp only [Q]; rw [hw_condRate2_prod]
      have hP₁ : (marginalInputs P).fst.pmf true = ∑ u, w u * α u := by
        simp only [marginalInputs, ProbDist.fst, ProbDist.snd, P, Q, ProbDist.prod, ProbDist.bernoulli,
          Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_; ring
      have hP₁₁ : (marginalInputs P).pmf (true, true) = ∑ u, w u * (α u * β u) := by
        simp only [marginalInputs, ProbDist.snd, P, Q, ProbDist.prod, ProbDist.bernoulli, ↓reduceIte]
      rw [hr2, bmcRate2Ungenied_eq, hP₁, hP₁₁]
      exact h2

/-- `C_HW` equals the frozen problem constant `bmcHWParallelChannelBound`. -/
theorem C_HW_eq_bmcHWParallelChannelBound : C_HW = bmcHWParallelChannelBound := by
  unfold C_HW bmcHWParallelChannelBound
  apply le_antisymm
  · refine Real.sSup_le (fun R hR => ?_) ?_
    · rcases hR with ⟨hR0, hmem⟩
      rw [hw_region_closed_form] at hmem
      rcases hmem with ⟨_, _, k, w, α, β, hw, hw1, hα, hβ, h1, h2⟩
      refine le_trans (le_min h1 h2) (le_csSup
        InfoTheory.Known.Certificates.BinaryMultiplierTwoWayChannel.hwBound_set_bddAbove ?_)
      exact ⟨k, w, α, β, hw, hw1, hα, hβ, rfl⟩
    · exact le_trans (by norm_num)
        InfoTheory.Known.Certificates.BinaryMultiplierTwoWayChannel.half_le_bmcHWParallelChannelBound
  · refine Real.sSup_le (fun r hr => ?_) ?_
    · rcases hr with ⟨k, w, α, β, hw, hw1, hα, hβ, rfl⟩
      by_cases hr0 : 0 ≤ min (min (∑ u, w u * rho1 (α u) (β u))
          ((∑ u, w u * β u) * binaryEntropy ((∑ u, w u * (α u * β u)) / (∑ u, w u * β u))))
          (min (∑ u, w u * rho2 (α u) (β u))
          ((∑ u, w u * α u) * binaryEntropy ((∑ u, w u * (α u * β u)) / (∑ u, w u * α u))))
      · refine le_csSup ?_ ⟨hr0, ?_⟩
        · refine ⟨1, fun R hR => ?_⟩
          rcases hR with ⟨_, hmem⟩
          rw [hw_region_closed_form] at hmem
          rcases hmem with ⟨_, _, k', w', α', β', hw', hw1', hα', hβ', h1', h2'⟩
          exact (le_min h1' h2').trans
            (InfoTheory.Known.Certificates.BinaryMultiplierTwoWayChannel.hwBound_mem_le_one
              ⟨k', w', α', β', hw', hw1', hα', hβ', rfl⟩)
        · rw [hw_region_closed_form]
          exact ⟨hr0, hr0, k, w, α, β, hw, hw1, hα, hβ, min_le_left _ _, min_le_right _ _⟩
      · exact le_trans (le_of_not_ge hr0) (Real.sSup_nonneg fun R hR => hR.1)
    · exact Real.sSup_nonneg fun R hR => hR.1

/-! ### Proposition 3: Bounds, Continuity, and Lagrangian Dual Upper Bound on `C_HW` -/

/-- `0 ≤ rho1 a b ≤ binaryEntropy a` for all `a, b ∈ [0, 1]`. -/
theorem rho1_bounds {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ rho1 a b ∧ rho1 a b ≤ binaryEntropy a := by
  rw [← hw_condRate1_prod ha0 ha1 hb0 hb1]
  constructor
  · exact condMutualInfo_nonneg _
  · set q := (ProbDist.bernoulli a ha0 ha1).prod (ProbDist.bernoulli b hb0 hb1)
    set J : ProbDist (Bool × (Bool × Bool) × Bool) :=
      (hwConcreteJoint q).map (fun t => (t.1, (t.2.2.1, t.2.2.2), t.2.1))
    change condMutualInfo J ≤ binaryEntropy a
    have hnonneg : 0 ≤ condEntropy J := condEntropy_nonneg J
    have hJ1 : J.map (fun t => (t.1, t.2.2)) = q := by
      apply probDist_ext
      intro ⟨x₁, x₂⟩
      simp only [J, hwConcreteJoint, ProbDist.map, inducedCondJoint, Fintype.sum_prod_type,
        Fintype.sum_bool, bmcOutput, Prod.mk.injEq, hwParallelChannel,
        mkBinaryAdaptiveParallelChannel, hwKernelFor, ProbDist.bernoulli]
      cases x₁ <;> cases x₂ <;> simp <;> ring
    have hJsnd : J.snd = J.map (fun t => (t.2.1, t.2.2)) := by
      apply probDist_ext; intro yb
      simp only [ProbDist.snd, ProbDist.map, Fintype.sum_prod_type, Fintype.sum_bool]
      rcases yb with ⟨⟨y, b'⟩, x₂⟩
      cases y <;> cases b' <;> cases x₂ <;> simp [Prod.mk.injEq]
    have hJ1snd : (J.map (fun t => (t.1, t.2.2))).snd = J.map (fun t => t.2.2) := by
      apply probDist_ext; intro x₂
      simp only [ProbDist.snd, ProbDist.map, Fintype.sum_prod_type, Fintype.sum_bool]
      cases x₂ <;> simp [Prod.mk.injEq] <;> ring
    have hJ2 : condMutualInfo J ≤ condEntropy (J.map (fun t => (t.1, t.2.2))) := by
      unfold condMutualInfo condEntropy
      unfold condEntropy at hnonneg
      rw [hJsnd] at hnonneg
      rw [hJ1snd]
      linarith
    have hH : condEntropy q = binaryEntropy a := by
      unfold condEntropy
      rw [shannonEntropy_prod, shannonEntropy_prod_snd, shannonEntropy_bernoulli a ha0 ha1]
      ring
    linarith [hJ1 ▸ hJ2]

/-- `0 ≤ rho2 a b ≤ binaryEntropy b` for all `a, b ∈ [0, 1]`. -/
theorem rho2_bounds {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ rho2 a b ∧ rho2 a b ≤ binaryEntropy b := by
  rw [rho2_eq_rho1_swap ha0 ha1 hb0 hb1]
  exact rho1_bounds hb0 hb1 ha0 ha1

/-- `rho1` is continuous on the compact unit square `[0, 1]²`. -/
theorem continuousOn_rho1 :
    ContinuousOn (fun x : ℝ × ℝ => rho1 x.1 x.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  intro ⟨a, b⟩ hab
  rcases hab with ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩
  by_cases hden : (1 - a) * b + a * (1 - b) = 0
  · have h1 : (1 - a) * b = 0 := by nlinarith
    have h2 : a * (1 - b) = 0 := by nlinarith
    have ha_val : binaryEntropy a = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · rw [show a = 1 by linarith, binaryEntropy_one]
      · subst h; rw [show a = 0 by nlinarith, binaryEntropy_zero]
    have hrho0 : rho1 a b = 0 := by
      have hbnd := rho1_bounds ha0 ha1 hb0 hb1
      linarith
    rw [ContinuousWithinAt, hrho0]
    have htop : Filter.Tendsto (fun x : ℝ × ℝ => binaryEntropy x.1)
        (nhdsWithin (a, b) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) (nhds 0) := by
      have h : Filter.Tendsto (fun x : ℝ × ℝ => binaryEntropy x.1) (nhds (a, b))
          (nhds (binaryEntropy a)) :=
        (continuous_binaryEntropy.comp continuous_fst).continuousAt.tendsto
      rw [ha_val] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (rho1_bounds hx.1.1 hx.1.2 hx.2.1 hx.2.2).1
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (rho1_bounds hx.1.1 hx.1.2 hx.2.1 hx.2.2).2
  · have hpc : ContinuousAt (fun x : ℝ × ℝ => hwCrossover x.1 x.2) (a, b) := by
      unfold hwCrossover
      exact ((continuous_fst.mul (continuous_const.sub continuous_snd)).continuousAt).div
        (((continuous_const.sub continuous_fst).mul continuous_snd).add
          (continuous_fst.mul (continuous_const.sub continuous_snd))).continuousAt hden
    have hc : ContinuousAt (fun x : ℝ × ℝ => rho1 x.1 x.2) (a, b) := by
      unfold rho1
      have h1 : ContinuousAt (fun x : ℝ × ℝ => x.2 * binaryEntropy x.1) (a, b) :=
        continuous_snd.continuousAt.mul (continuous_binaryEntropy.continuousAt.comp continuous_fst.continuousAt)
      have h2 : ContinuousAt (fun x : ℝ × ℝ => (1 - x.1) * (1 - hwCrossover x.1 x.2)) (a, b) :=
        (continuous_const.sub continuous_fst).continuousAt.mul (continuous_const.continuousAt.sub hpc)
      have h3 : ContinuousAt (fun x : ℝ × ℝ => binaryEntropy ((1 - x.1) * (1 - hwCrossover x.1 x.2))) (a, b) :=
        continuous_binaryEntropy.continuousAt.comp h2
      have h4 : ContinuousAt (fun x : ℝ × ℝ => (1 - x.1) * binaryEntropy (hwCrossover x.1 x.2)) (a, b) :=
        (continuous_const.sub continuous_fst).continuousAt.mul (continuous_binaryEntropy.continuousAt.comp hpc)
      exact h1.add ((continuous_const.sub continuous_snd).continuousAt.mul (h3.sub h4))
    exact hc.continuousWithinAt

/-- `rho2` is continuous on `[0, 1]²`. -/
theorem continuousOn_rho2 :
    ContinuousOn (fun x : ℝ × ℝ => rho2 x.1 x.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  have hcomp : ContinuousOn ((fun x : ℝ × ℝ => rho1 x.1 x.2) ∘ Prod.swap)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    continuousOn_rho1.comp continuous_swap.continuousOn (fun x hx => ⟨hx.2, hx.1⟩)
  exact hcomp.congr fun x hx => rho2_eq_rho1_swap hx.1.1 hx.1.2 hx.2.1 hx.2.2

/-- `gDual lam t₀` is continuous on `[0, 1]²`. -/
theorem continuousOn_gDual (lam t₀ : ℝ) :
    ContinuousOn (fun x : ℝ × ℝ => gDual lam t₀ x.1 x.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  unfold gDual
  refine (continuousOn_const.mul (continuousOn_rho1.add continuousOn_rho2)).add ?_
  exact continuousOn_const.mul
    ((continuousOn_const.mul (continuous_fst.add continuous_snd).continuousOn).add
      (continuousOn_const.mul (continuous_fst.mul continuous_snd).continuousOn))

/-- Perspective tangent bound: `P * h(c / P) ≤ c₁(t₀) P + c₂(t₀) c` for `0 ≤ c ≤ P` and `t₀ ∈ (0, 1)`. -/
lemma perspective_binaryEntropy_le {t₀ P c : ℝ} (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1)
    (hc0 : 0 ≤ c) (hcP : c ≤ P) :
    P * binaryEntropy (c / P) ≤ c1 t₀ * P + c2 t₀ * c := by
  by_cases hP0 : P = 0
  · have hc : c = 0 := by linarith
    subst hP0; subst hc; simp
  · have hPpos : 0 < P := lt_of_le_of_ne (hc0.trans hcP) (Ne.symm hP0)
    have ht0 : 0 ≤ c / P := div_nonneg hc0 hPpos.le
    have ht1 : c / P ≤ 1 := div_le_one_of_le₀ hcP hPpos.le
    have htan := binaryEntropy_le_tangent ht₀0 ht₀1 ht0 ht1
    rw [binaryEntropy_tangent_eq ht₀0 ht₀1] at htan
    have hmul := mul_le_mul_of_nonneg_left htan hPpos.le
    have hrew : P * (-log2 (1 - t₀) + binaryEntropyDeriv t₀ * (c / P)) =
        c1 t₀ * P + c2 t₀ * c := by
      unfold c1 c2
      field_simp [hPpos.ne']
    linarith

/-- Pointwise dual bound for any feasible mixture `(k, w, α, β)`. -/
lemma hw_dual_mixture_le {lam t₀ R M : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1)
    (hmax : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → gDual lam t₀ a b ≤ M)
    {k : ℕ} {w α β : Fin k → ℝ}
    (hw : ∀ u, 0 ≤ w u) (hw1 : ∑ u, w u = 1)
    (hα : ∀ u, 0 ≤ α u ∧ α u ≤ 1) (hβ : ∀ u, 0 ≤ β u ∧ β u ≤ 1)
    (h1 : R ≤ min (∑ u, w u * rho1 (α u) (β u))
      ((∑ u, w u * β u) * binaryEntropy ((∑ u, w u * (α u * β u)) / ∑ u, w u * β u)))
    (h2 : R ≤ min (∑ u, w u * rho2 (α u) (β u))
      ((∑ u, w u * α u) * binaryEntropy ((∑ u, w u * (α u * β u)) / ∑ u, w u * α u))) :
    R ≤ M := by
  have hP₁₁0 : 0 ≤ ∑ u, w u * (α u * β u) :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hw u) (mul_nonneg (hα u).1 (hβ u).1)
  have hP₁₁_le_P₁ : ∑ u, w u * (α u * β u) ≤ ∑ u, w u * α u :=
    Finset.sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hα u).1 (hβ u).2) (hw u)
  have hP₁₁_le_P₂ : ∑ u, w u * (α u * β u) ≤ ∑ u, w u * β u :=
    Finset.sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hβ u).1 (hα u).2) (hw u)
  have hO₁ := perspective_binaryEntropy_le ht₀0 ht₀1 hP₁₁0 hP₁₁_le_P₂
  have hO₂ := perspective_binaryEntropy_le ht₀0 ht₀1 hP₁₁0 hP₁₁_le_P₁
  have hr1' : R ≤ ∑ u, w u * rho1 (α u) (β u) := h1.trans (min_le_left _ _)
  have hO1'' : R ≤ c1 t₀ * (∑ u, w u * β u) + c2 t₀ * (∑ u, w u * (α u * β u)) :=
    (h1.trans (min_le_right _ _)).trans hO₁
  have hr2' : R ≤ ∑ u, w u * rho2 (α u) (β u) := h2.trans (min_le_left _ _)
  have hO2'' : R ≤ c1 t₀ * (∑ u, w u * α u) + c2 t₀ * (∑ u, w u * (α u * β u)) :=
    (h2.trans (min_le_right _ _)).trans hO₂
  have hl : 0 ≤ lam / 2 := by linarith
  have h1l : 0 ≤ (1 - lam) / 2 := by linarith
  have hR_le : R ≤ (lam / 2) * ((∑ u, w u * rho1 (α u) (β u)) + (∑ u, w u * rho2 (α u) (β u))) +
      ((1 - lam) / 2) * (c1 t₀ * ((∑ u, w u * α u) + (∑ u, w u * β u)) +
        2 * c2 t₀ * (∑ u, w u * (α u * β u))) := by
    have h1m := mul_le_mul_of_nonneg_left hr1' hl
    have h2m := mul_le_mul_of_nonneg_left hr2' hl
    have h3m := mul_le_mul_of_nonneg_left hO1'' h1l
    have h4m := mul_le_mul_of_nonneg_left hO2'' h1l
    linarith
  have hexpand : (lam / 2) * ((∑ u, w u * rho1 (α u) (β u)) + (∑ u, w u * rho2 (α u) (β u))) +
      ((1 - lam) / 2) * (c1 t₀ * ((∑ u, w u * α u) + (∑ u, w u * β u)) +
        2 * c2 t₀ * (∑ u, w u * (α u * β u))) =
      ∑ u, w u * gDual lam t₀ (α u) (β u) := by
    simp only [gDual, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_; ring
  have hsum_le : ∑ u, w u * gDual lam t₀ (α u) (β u) ≤ M := by
    calc ∑ u, w u * gDual lam t₀ (α u) (β u)
        ≤ ∑ u, w u * M :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hmax _ _ (hα u) (hβ u)) (hw u)
      _ = (∑ u, w u) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hw1, one_mul]
  linarith

lemma gDual_exists_max (lam t₀ : ℝ) :
    ∃ aStar bStar : ℝ, aStar ∈ Set.Icc 0 1 ∧ bStar ∈ Set.Icc 0 1 ∧
      ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 →
        gDual lam t₀ a b ≤ gDual lam t₀ aStar bStar := by
  have hS : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨⟨aStar, bStar⟩, hmem, hmax⟩ := hS.exists_isMaxOn hne (continuousOn_gDual lam t₀)
  exact ⟨aStar, bStar, hmem.1, hmem.2, fun a b ha hb => isMaxOn_iff.mp hmax (a, b) ⟨ha, hb⟩⟩

/-- **Proposition 3 (`prop:hw_dual`)**: Lagrangian dual upper bound on `C_HW` with attainment on
`[0, 1]²`, plus pointwise bounds `rho1 a b ≤ h(a)` and `rho2 a b ≤ h(b)`. -/
theorem hw_lagrangian_dual_upper {lam t₀ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1) :
    (∃ aStar bStar : ℝ, aStar ∈ Set.Icc 0 1 ∧ bStar ∈ Set.Icc 0 1 ∧
      (∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 →
        gDual lam t₀ a b ≤ gDual lam t₀ aStar bStar) ∧
      C_HW ≤ gDual lam t₀ aStar bStar) ∧
    (∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 →
      rho1 a b ≤ binaryEntropy a ∧ rho2 a b ≤ binaryEntropy b) := by
  obtain ⟨aStar, bStar, haS, hbS, hmax'⟩ := gDual_exists_max lam t₀
  refine ⟨⟨aStar, bStar, haS, hbS, hmax', ?_⟩,
    fun a b ha hb => ⟨(rho1_bounds ha.1 ha.2 hb.1 hb.2).2, (rho2_bounds ha.1 ha.2 hb.1 hb.2).2⟩⟩
  have hg_nonneg : 0 ≤ gDual lam t₀ aStar bStar := by
    have h00 : gDual lam t₀ 0 0 = 0 := by
      unfold gDual rho1 rho2 hwCrossover
      simp [binaryEntropy_zero, binaryEntropy_one]
    exact h00.symm.le.trans (hmax' 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩)
  unfold C_HW
  refine Real.sSup_le (fun R hR => ?_) hg_nonneg
  rcases hR with ⟨_, hRmem⟩
  rw [hw_region_closed_form] at hRmem
  rcases hRmem with ⟨_, _, k, w, α, β, hw, hw1, hα, hβ, h1, h2⟩
  exact hw_dual_mixture_le hlam0 hlam1 ht₀0 ht₀1 hmax' hw hw1 hα hβ h1 h2

end InfoTheory.PaperProofs.BinaryMultiplierTwcConverse
