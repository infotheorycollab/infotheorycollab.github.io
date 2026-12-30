import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.PositionLabelConverse

/-!
# Exact Rao–Prabhakaran Tension Bound for BSC(p) (Theorem 4(a))

Formalizes:
- Posterior objective `psi p θ = h(θ) + 2 h(p) - 2 h(θ ★ p)` and `Delta p = sSup_{θ ∈ [0, 1/2]} psi p θ`.
- Rao–Prabhakaran functional `rpObj p P_X W_Q = I(X; Q | Y) + I(X; Y | Q)` and `rpBound p`.
- Theorem 4(a) (`rpBound_eq_binaryEntropy_sub_delta`, `rpBound_collapse_threshold`):
  `RP(p) = h(p) - Δ(p)` achieved by uniform `X` and symmetric binary `Q = X ⊕ Bern(θ*)`,
  and `RP(p) = 1 - h(p) = min(h(p), 1 - h(p))` iff `p ≥ p₁ = (1 - 2^{-1/2}) / 2`.
- Lower bound `delta_lower_bound` (eq. (21)) used in Theorem 4(a) and Theorem 4(b).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ObliviousTransferCapacityBsc

/-! ### Part 1: Definitions of `psi`, `Delta`, `p1Threshold`, and `rpBound` -/

/-- The Rao–Prabhakaran posterior objective `ψ_p(θ) = h(θ) + 2 h(p) - 2 h(θ ★ p)`. -/
noncomputable def psi (p θ : ℝ) : ℝ :=
  binaryEntropy θ + 2 * binaryEntropy p - 2 * binaryEntropy (binaryConv θ p)

/-- `Δ(p) = sup_{θ ∈ [0, 1/2]} ψ_p(θ)`. -/
noncomputable def Delta (p : ℝ) : ℝ :=
  sSup (psi p '' Set.Icc (0 : ℝ) (1 / 2))

/-- Collapse threshold `p₁ = (1 - 2^{-1/2}) / 2`. -/
noncomputable def p1Threshold : ℝ :=
  (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) / 2

lemma p1Threshold_eq_sqrt : p1Threshold = (1 - (Real.sqrt 2)⁻¹) / 2 := by
  unfold p1Threshold
  congr 2
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]

lemma one_sub_two_p1Threshold : 1 - 2 * p1Threshold = (Real.sqrt 2)⁻¹ := by
  rw [p1Threshold_eq_sqrt]; ring

lemma p1Threshold_mem_Ioo : p1Threshold ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  rw [p1Threshold_eq_sqrt]
  have hsq : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq
  exact ⟨by linarith, by linarith⟩

lemma binaryConv_symm_left (θ p : ℝ) : binaryConv (1 - θ) p = 1 - binaryConv θ p := by
  unfold binaryConv; ring

lemma binaryConv_mem_Icc {θ p : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryConv θ p ∈ Set.Icc (0 : ℝ) 1 := by
  unfold binaryConv
  constructor <;> nlinarith

lemma psi_symm (p θ : ℝ) : psi p (1 - θ) = psi p θ := by
  unfold psi
  rw [binaryEntropy_symm, binaryConv_symm_left, binaryEntropy_symm]

lemma continuousOn_psi (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ContinuousOn (psi p) (Set.Icc 0 1) := by
  unfold psi
  refine (continuousOn_binaryEntropy.add continuousOn_const).sub ?_
  refine continuousOn_const.mul (continuousOn_binaryEntropy.comp ?_ ?_)
  · unfold binaryConv; fun_prop
  · intro θ hθ; exact binaryConv_mem_Icc hθ.1 hθ.2 hp0 hp1

lemma psi_bddAbove (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    BddAbove (psi p '' Set.Icc (0 : ℝ) (1 / 2)) :=
  (isCompact_Icc.image_of_continuousOn
    ((continuousOn_psi p hp0 hp1).mono (Set.Icc_subset_Icc_right (by norm_num)))).bddAbove

lemma psi_le_delta {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    psi p θ ≤ Delta p := by
  by_cases h : θ ≤ 1 / 2
  · exact le_csSup (psi_bddAbove p hp0 hp1) ⟨θ, ⟨hθ0, h⟩, rfl⟩
  · rw [← psi_symm p θ]
    exact le_csSup (psi_bddAbove p hp0 hp1) ⟨1 - θ, ⟨by linarith, by linarith⟩, rfl⟩

lemma exists_psi_eq_delta {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (1 / 2), psi p θ = Delta p := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (1 / 2)) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) (1 / 2)).Nonempty := ⟨0, le_rfl, by norm_num⟩
  obtain ⟨θ, hθmem, hθmax⟩ := hcomp.exists_isMaxOn hne
    ((continuousOn_psi p hp0 hp1).mono (Set.Icc_subset_Icc_right (by norm_num)))
  refine ⟨θ, hθmem, le_antisymm (psi_le_delta hp0 hp1 hθmem.1 (by linarith [hθmem.2])) ?_⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hθmax ht

/-- Joint distribution of `(Q, X, Y)` with `Q - X - Y` and `Y = BSC(p)(X)`. -/
def rpJoint (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P_X : ProbDist Bool) {Q : Type} [Fintype Q] (W_Q : DMC Bool Q) :
    ProbDist (Q × Bool × Bool) where
  pmf := fun t => P_X.pmf t.2.1 * W_Q.trans t.2.1 t.1 * (bsc p hp0 hp1).trans t.2.1 t.2.2
  nonneg := fun t => mul_nonneg (mul_nonneg (P_X.nonneg _) (W_Q.nonneg _ _))
    ((bsc p hp0 hp1).nonneg _ _)
  sum_one := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hinner : ∀ x : Bool,
        (∑ q : Q, ∑ y : Bool, P_X.pmf x * W_Q.trans x q * (bsc p hp0 hp1).trans x y) =
          P_X.pmf x := by
      intro x
      simp_rw [← Finset.mul_sum, (bsc p hp0 hp1).sum_one, mul_one, ← Finset.mul_sum,
        W_Q.sum_one, mul_one]
    simp_rw [hinner, P_X.sum_one]

/-- Rao–Prabhakaran objective `f(P_X, P_{Q|X}) = I(X; Q | Y) + I(X; Y | Q)` for `BSC(p)`. -/
noncomputable def rpObj (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P_X : ProbDist Bool) {Q : Type} [Fintype Q] (W_Q : DMC Bool Q) : ℝ :=
  let J := rpJoint p hp0 hp1 P_X W_Q
  condMutualInfo (J.map fun t => (t.2.1, t.1, t.2.2)) +
    condMutualInfo (J.map fun t => (t.2.1, t.2.2, t.1))

/-- Rao–Prabhakaran tension upper bound `RP(p) = sup_{P_X} inf_{Q - X - Y} [I(X; Q|Y) + I(X; Y|Q)]`. -/
noncomputable def rpBound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  sSup { v : ℝ | ∃ P_X : ProbDist Bool,
    v = sInf { r : ℝ | ∃ (k : ℕ) (W_Q : DMC Bool (Fin (k + 1))),
      r = rpObj p hp0 hp1 P_X W_Q } }

/-! ### Part 2: Marginals, Posterior Form, Concavity, and Exact Formula `RP(p) = h(p) - Δ(p)` -/

lemma rpJoint_map_XY (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P_X : ProbDist Bool) {Q : Type} [Fintype Q] (W_Q : DMC Bool Q) :
    (rpJoint p hp0 hp1 P_X W_Q).map (fun t => (t.2.1, t.2.2)) = (bsc p hp0 hp1).joint P_X := by
  classical
  refine probDist_ext fun ⟨x0, y0⟩ => ?_
  unfold ProbDist.map DMC.joint; dsimp only
  simp_rw [Fintype.sum_prod_type]
  have h1 : ∀ q : Q, (∑ x : Bool, ∑ y : Bool,
      @ite _ ((x, y) = (x0, y0)) (Classical.propDecidable _) ((rpJoint p hp0 hp1 P_X W_Q).pmf (q, x, y)) 0) =
      (rpJoint p hp0 hp1 P_X W_Q).pmf (q, x0, y0) := by
    intro q
    rw [Finset.sum_eq_single x0]
    · rw [Finset.sum_eq_single y0]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ => by simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  unfold rpJoint; dsimp only
  have hmul : ∀ q : Q, P_X.pmf x0 * W_Q.trans x0 q * (bsc p hp0 hp1).trans x0 y0 =
      (P_X.pmf x0 * (bsc p hp0 hp1).trans x0 y0) * W_Q.trans x0 q := fun q => by ring
  simp_rw [hmul, ← Finset.mul_sum, W_Q.sum_one, mul_one]

lemma rpJoint_map_XQ_pmf (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P_X : ProbDist Bool) {Q : Type} [Fintype Q] (W_Q : DMC Bool Q) (x : Bool) (q : Q) :
    ((rpJoint p hp0 hp1 P_X W_Q).map fun t => (t.2.1, t.1)).pmf (x, q) = P_X.pmf x * W_Q.trans x q := by
  classical
  unfold ProbDist.map; dsimp only
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, rpJoint]
      rw [← Finset.mul_sum, (bsc p hp0 hp1).sum_one, mul_one]
    · intro x' _ hx'; refine Finset.sum_eq_zero fun y _ => by simp [hx']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro q' _ hq'; refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y _ => by simp [hq']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma rpJoint_map_Q_pmf (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P_X : ProbDist Bool) {Q : Type} [Fintype Q] (W_Q : DMC Bool Q) (q : Q) :
    ((rpJoint p hp0 hp1 P_X W_Q).map fun t => t.1).pmf q =
      P_X.pmf true * W_Q.trans true q + P_X.pmf false * W_Q.trans false q := by
  classical
  unfold ProbDist.map; dsimp only
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single q]
  · simp only [↓reduceIte, rpJoint]
    simp_rw [← Finset.mul_sum, (bsc p hp0 hp1).sum_one, mul_one]
    rw [Fintype.sum_bool]
  · intro q' _ hq'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hq']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma rpJoint_map_YQ_pmf (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P_X : ProbDist Bool) {Q : Type} [Fintype Q] (W_Q : DMC Bool Q) (y : Bool) (q : Q) :
    ((rpJoint p hp0 hp1 P_X W_Q).map fun t => (t.2.2, t.1)).pmf (y, q) =
      P_X.pmf true * W_Q.trans true q * (bsc p hp0 hp1).trans true y +
      P_X.pmf false * W_Q.trans false q * (bsc p hp0 hp1).trans false y := by
  classical
  unfold ProbDist.map; dsimp only
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single q]
  · rw [Fintype.sum_bool]
    have h1 : (∑ y' : Bool, @ite _ ((y', q) = (y, q)) (Classical.propDecidable _)
        ((rpJoint p hp0 hp1 P_X W_Q).pmf (q, true, y')) 0) =
        (rpJoint p hp0 hp1 P_X W_Q).pmf (q, true, y) := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'; simp [hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ y' : Bool, @ite _ ((y', q) = (y, q)) (Classical.propDecidable _)
        ((rpJoint p hp0 hp1 P_X W_Q).pmf (q, false, y')) 0) =
        (rpJoint p hp0 hp1 P_X W_Q).pmf (q, false, y) := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'; simp [hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]; rfl
  · intro q' _ hq'; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y' _ => by simp [hq']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma negPLogP_mul_split {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    negPLogP (a * u) = u * negPLogP a + a * negPLogP u := by
  by_cases ha0 : a = 0
  · subst ha0; simp [negPLogP]
  · by_cases hu0 : u = 0
    · subst hu0; simp [negPLogP]
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      unfold negPLogP log2
      rw [if_neg (not_le.mpr (mul_pos hapos hupos)),
          if_neg (not_le.mpr hapos), if_neg (not_le.mpr hupos),
          Real.log_mul (ne_of_gt hapos) (ne_of_gt hupos)]
      ring

lemma shannonEntropy_rpJoint (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P_X : ProbDist Bool) {Q : Type} [Fintype Q] (W_Q : DMC Bool Q) :
    shannonEntropy (rpJoint p hp0 hp1 P_X W_Q) =
      shannonEntropy ((rpJoint p hp0 hp1 P_X W_Q).map fun t => (t.2.1, t.1)) + binaryEntropy p := by
  let J := rpJoint p hp0 hp1 P_X W_Q
  let P_XQ := J.map (fun t => (t.2.1, t.1))
  unfold shannonEntropy
  simp_rw [Fintype.sum_prod_type]
  have hterm : ∀ q x,
      (∑ y : Bool, negPLogP (J.pmf (q, x, y))) =
        negPLogP (P_XQ.pmf (x, q)) + P_XQ.pmf (x, q) * binaryEntropy p := by
    intro q x
    rw [rpJoint_map_XQ_pmf p hp0 hp1 P_X W_Q x q]
    set a := P_X.pmf x * W_Q.trans x q
    have ha : 0 ≤ a := mul_nonneg (P_X.nonneg x) (W_Q.nonneg x q)
    have hJ_val : ∀ y : Bool, J.pmf (q, x, y) = a * (bsc p hp0 hp1).trans x y := fun _ => rfl
    simp_rw [hJ_val, Fintype.sum_bool]
    cases x
    · simp only [bsc, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      rw [negPLogP_mul_split ha hp0, negPLogP_mul_split ha (by linarith)]
      unfold binaryEntropy; ring
    · simp only [bsc, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
      rw [negPLogP_mul_split ha (by linarith), negPLogP_mul_split ha hp0]
      unfold binaryEntropy; ring
  change (∑ q : Q, ∑ x : Bool, ∑ y : Bool, negPLogP (J.pmf (q, x, y))) =
      (∑ x : Bool, ∑ q : Q, negPLogP (P_XQ.pmf (x, q))) + binaryEntropy p
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum_P_XQ : ∑ q : Q, ∑ x : Bool, P_XQ.pmf (x, q) = 1 := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact P_XQ.sum_one
  rw [hsum_P_XQ, one_mul, Finset.sum_comm]

/-- Exact posterior representation (eq. (19)):
    `I(X; Q | Y) + I(X; Y | Q) = H(X | Y) - ∑_q P_Q(q) ψ_p(θ_q)`. -/
lemma rpObj_eq_posterior (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P_X : ProbDist Bool) {Q : Type} [Fintype Q] (W_Q : DMC Bool Q) :
    let J := rpJoint p hp0 hp1 P_X W_Q
    let P_Q := J.map (fun t => t.1)
    rpObj p hp0 hp1 P_X W_Q =
      condEntropy ((bsc p hp0 hp1).joint P_X) -
        ∑ q : Q, if P_Q.pmf q = 0 then 0 else
          P_Q.pmf q * psi p (P_X.pmf true * W_Q.trans true q / P_Q.pmf q) := by
  classical
  dsimp only
  let J := rpJoint p hp0 hp1 P_X W_Q
  let P_XY := (bsc p hp0 hp1).joint P_X
  let P_XQ := J.map (fun t => (t.2.1, t.1))
  let P_YQ := J.map (fun t => (t.2.2, t.1))
  let P_Q := J.map (fun t => t.1)
  have hXY : J.map (fun t => (t.2.1, t.2.2)) = P_XY := rpJoint_map_XY p hp0 hp1 P_X W_Q
  have hH_J : shannonEntropy J = shannonEntropy P_XQ + binaryEntropy p :=
    shannonEntropy_rpJoint p hp0 hp1 P_X W_Q
  have hrp_alg : rpObj p hp0 hp1 P_X W_Q =
      condEntropy P_XY - (condEntropy P_XQ + 2 * binaryEntropy p - 2 * condEntropy P_YQ) := by
    unfold rpObj condMutualInfo condEntropy; dsimp only
    change (shannonEntropy ((J.map fun t => (t.2.1, t.1, t.2.2)).map fun t => (t.1, t.2.2)) +
        shannonEntropy ((J.map fun t => (t.2.1, t.1, t.2.2)).map fun t => (t.2.1, t.2.2)) -
        shannonEntropy (J.map fun t => (t.2.1, t.1, t.2.2)) -
        shannonEntropy ((J.map fun t => (t.2.1, t.1, t.2.2)).map fun t => t.2.2)) +
      (shannonEntropy ((J.map fun t => (t.2.1, t.2.2, t.1)).map fun t => (t.1, t.2.2)) +
        shannonEntropy ((J.map fun t => (t.2.1, t.2.2, t.1)).map fun t => (t.2.1, t.2.2)) -
        shannonEntropy (J.map fun t => (t.2.1, t.2.2, t.1)) -
        shannonEntropy ((J.map fun t => (t.2.1, t.2.2, t.1)).map fun t => t.2.2)) = _
    have h1 : (J.map fun t => (t.2.1, t.1, t.2.2)).map (fun t => (t.1, t.2.2)) = P_XY := by
      rw [← hXY, probDist_map_comp]; rfl
    have h2 : (J.map fun t => (t.2.1, t.1, t.2.2)).map (fun t => (t.2.1, t.2.2)) =
        P_YQ.map Prod.swap := by
      rw [probDist_map_comp, probDist_map_comp]; rfl
    have h3 : (J.map fun t => (t.2.1, t.1, t.2.2)).map (fun t => t.2.2) = P_XY.snd := by
      rw [← hXY, probDist_snd_eq_map, probDist_map_comp, probDist_map_comp]; rfl
    have h4 : (J.map fun t => (t.2.1, t.2.2, t.1)).map (fun t => (t.1, t.2.2)) = P_XQ := by
      rw [probDist_map_comp]; rfl
    have h5 : (J.map fun t => (t.2.1, t.2.2, t.1)).map (fun t => (t.2.1, t.2.2)) = P_YQ := by
      rw [probDist_map_comp]; rfl
    have h6 : (J.map fun t => (t.2.1, t.2.2, t.1)).map (fun t => t.2.2) = P_Q := by
      rw [probDist_map_comp]; rfl
    have h7 : P_XQ.snd = P_Q := by rw [probDist_snd_eq_map, probDist_map_comp]; rfl
    have h8 : P_YQ.snd = P_Q := by rw [probDist_snd_eq_map, probDist_map_comp]; rfl
    have he1 : shannonEntropy (J.map fun t => (t.2.1, t.1, t.2.2)) = shannonEntropy J := by
      let e : Q × Bool × Bool ≃ Bool × Q × Bool :=
        { toFun := fun t => (t.2.1, t.1, t.2.2), invFun := fun t => (t.2.1, t.1, t.2.2),
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
      have : J.map (fun t => (t.2.1, t.1, t.2.2)) = J.map e := probDist_map_congr (fun _ => rfl) J
      rw [this]; exact shannonEntropy_map_equiv e J
    have he2 : shannonEntropy (J.map fun t => (t.2.1, t.2.2, t.1)) = shannonEntropy J := by
      let e : Q × Bool × Bool ≃ Bool × Bool × Q :=
        { toFun := fun t => (t.2.1, t.2.2, t.1), invFun := fun t => (t.2.2, t.1, t.2.1),
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
      have : J.map (fun t => (t.2.1, t.2.2, t.1)) = J.map e := probDist_map_congr (fun _ => rfl) J
      rw [this]; exact shannonEntropy_map_equiv e J
    rw [h1, h2, h3, h4, h5, h6, h7, h8, he1, he2, shannonEntropy_swap, hH_J]
    ring
  rw [hrp_alg]
  congr 1
  have hP_XQ_snd : P_XQ.snd = P_Q := by rw [probDist_snd_eq_map, probDist_map_comp]; rfl
  have hP_YQ_snd : P_YQ.snd = P_Q := by rw [probDist_snd_eq_map, probDist_map_comp]; rfl
  rw [condEntropy_eq_weighted_avg P_XQ, condEntropy_eq_weighted_avg P_YQ]
  have hsum_2hp : 2 * binaryEntropy p = ∑ q : Q, if P_Q.pmf q = 0 then 0 else P_Q.pmf q * (2 * binaryEntropy p) := by
    have : ∑ q : Q, (if P_Q.pmf q = 0 then 0 else P_Q.pmf q * (2 * binaryEntropy p)) =
        (∑ q : Q, P_Q.pmf q) * (2 * binaryEntropy p) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : P_Q.pmf q = 0 <;> simp [hq]
    rw [this, P_Q.sum_one, one_mul]
  rw [hsum_2hp, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hq1 : P_XQ.snd.pmf q = P_Q.pmf q := by rw [hP_XQ_snd]
  have hq2 : P_YQ.snd.pmf q = P_Q.pmf q := by rw [hP_YQ_snd]
  by_cases hq0 : P_Q.pmf q = 0
  · have h1 : ¬ 0 < P_XQ.snd.pmf q := by rw [hq1, hq0]; exact lt_irrefl 0
    have h2 : ¬ 0 < P_YQ.snd.pmf q := by rw [hq2, hq0]; exact lt_irrefl 0
    simp [P_Q, J, hq0, h1, h2]
  · have hqpos : 0 < P_Q.pmf q := lt_of_le_of_ne (P_Q.nonneg q) (Ne.symm hq0)
    have h1 : 0 < P_XQ.snd.pmf q := by rwa [hq1]
    have h2 : 0 < P_YQ.snd.pmf q := by rwa [hq2]
    rw [dif_pos h1, dif_pos h2, if_neg hq0, if_neg hq0]
    set θ := P_X.pmf true * W_Q.trans true q / P_Q.pmf q
    have h1mθ : 1 - θ = P_X.pmf false * W_Q.trans false q / P_Q.pmf q := by
      dsimp only [θ]
      have := rpJoint_map_Q_pmf p hp0 hp1 P_X W_Q q
      field_simp [hq0]
      linarith
    have hH_X : shannonEntropy (condDistAt P_XQ q h1) = binaryEntropy θ := by
      unfold shannonEntropy binaryEntropy condDistAt; dsimp only
      rw [Fintype.sum_bool, hq1, rpJoint_map_XQ_pmf, rpJoint_map_XQ_pmf, h1mθ]
    have hH_Y : shannonEntropy (condDistAt P_YQ q h2) = binaryEntropy (binaryConv θ p) := by
      unfold shannonEntropy binaryEntropy condDistAt; dsimp only
      rw [Fintype.sum_bool, hq2, rpJoint_map_YQ_pmf, rpJoint_map_YQ_pmf]
      have hyt : (P_X.pmf true * W_Q.trans true q * (bsc p hp0 hp1).trans true true +
          P_X.pmf false * W_Q.trans false q * (bsc p hp0 hp1).trans false true) / P_Q.pmf q =
          binaryConv θ p := by
        simp only [bsc, binaryConv, Bool.false_eq_true, ↓reduceIte]
        have := h1mθ
        dsimp only [θ] at this ⊢
        field_simp [hq0] at this ⊢
        nlinarith
      have hyf : (P_X.pmf true * W_Q.trans true q * (bsc p hp0 hp1).trans true false +
          P_X.pmf false * W_Q.trans false q * (bsc p hp0 hp1).trans false false) / P_Q.pmf q =
          1 - binaryConv θ p := by
        simp only [bsc, binaryConv, Bool.true_eq_false, ↓reduceIte]
        have := h1mθ
        dsimp only [θ] at this ⊢
        field_simp [hq0] at this ⊢
        nlinarith
      rw [hyt, hyf]
    rw [hH_X, hH_Y, hq1, hq2]
    unfold psi; ring

/-- For fixed `W_Q`, `P_X ↦ rpObj p P_X W_Q` is concave on `ProbDist Bool`. -/
lemma rpObj_concave_in_PX (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Q : Type} [Fintype Q] (W_Q : DMC Bool Q) (P₁ P₂ : ProbDist Bool)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let P_mix : ProbDist Bool :=
      { pmf := fun x => t * P₁.pmf x + (1 - t) * P₂.pmf x
        nonneg := fun x => add_nonneg (mul_nonneg ht0 (P₁.nonneg x)) (mul_nonneg (by linarith) (P₂.nonneg x))
        sum_one := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P₁.sum_one, P₂.sum_one]
          ring }
    t * rpObj p hp0 hp1 P₁ W_Q + (1 - t) * rpObj p hp0 hp1 P₂ W_Q ≤
      rpObj p hp0 hp1 P_mix W_Q := by
  classical
  dsimp only
  let P_mix : ProbDist Bool :=
    { pmf := fun x => t * P₁.pmf x + (1 - t) * P₂.pmf x
      nonneg := fun x => add_nonneg (mul_nonneg ht0 (P₁.nonneg x)) (mul_nonneg (by linarith) (P₂.nonneg x))
      sum_one := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P₁.sum_one, P₂.sum_one]
        ring }
  have hform : ∀ P_X : ProbDist Bool,
      let J := rpJoint p hp0 hp1 P_X W_Q
      rpObj p hp0 hp1 P_X W_Q =
        condEntropy (J.map fun t => (t.1, t.2.2)) +
        condEntropy (J.map fun t => (t.2.2, t.1)) -
        (∑ x : Bool, P_X.pmf x * shannonEntropy
          { pmf := W_Q.trans x, nonneg := W_Q.nonneg x, sum_one := W_Q.sum_one x }) -
        binaryEntropy p := by
    intro P_X; dsimp only
    let J := rpJoint p hp0 hp1 P_X W_Q
    have hH_XQ : shannonEntropy (J.map fun t => (t.2.1, t.1)) =
        shannonEntropy P_X +
          ∑ x : Bool, P_X.pmf x * shannonEntropy
            { pmf := W_Q.trans x, nonneg := W_Q.nonneg x, sum_one := W_Q.sum_one x } := by
      unfold shannonEntropy
      rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [J]
      simp_rw [rpJoint_map_XQ_pmf p hp0 hp1 P_X W_Q x,
        fun q => negPLogP_mul_split (P_X.nonneg x) (W_Q.nonneg x q),
        Finset.sum_add_distrib, ← Finset.sum_mul, W_Q.sum_one x, one_mul, ← Finset.mul_sum]
    have hH_XY : shannonEntropy ((bsc p hp0 hp1).joint P_X) = shannonEntropy P_X + binaryEntropy p := by
      unfold shannonEntropy
      rw [Fintype.sum_prod_type]
      have hterm : ∀ x : Bool,
          (∑ y : Bool, negPLogP (((bsc p hp0 hp1).joint P_X).pmf (x, y))) =
            negPLogP (P_X.pmf x) + P_X.pmf x * binaryEntropy p := by
        intro x
        change (∑ y : Bool, negPLogP (P_X.pmf x * (bsc p hp0 hp1).trans x y)) = _
        rw [Fintype.sum_bool]
        cases x
        · simp only [bsc, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
          rw [negPLogP_mul_split (P_X.nonneg false) hp0,
              negPLogP_mul_split (P_X.nonneg false) (by linarith)]
          unfold binaryEntropy; ring
        · simp only [bsc, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
          rw [negPLogP_mul_split (P_X.nonneg true) (by linarith),
              negPLogP_mul_split (P_X.nonneg true) hp0]
          unfold binaryEntropy; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, P_X.sum_one, one_mul]
    have hH_J := shannonEntropy_rpJoint p hp0 hp1 P_X W_Q
    unfold rpObj condMutualInfo condEntropy; dsimp only
    change (shannonEntropy ((J.map fun t => (t.2.1, t.1, t.2.2)).map fun t => (t.1, t.2.2)) +
        shannonEntropy ((J.map fun t => (t.2.1, t.1, t.2.2)).map fun t => (t.2.1, t.2.2)) -
        shannonEntropy (J.map fun t => (t.2.1, t.1, t.2.2)) -
        shannonEntropy ((J.map fun t => (t.2.1, t.1, t.2.2)).map fun t => t.2.2)) +
      (shannonEntropy ((J.map fun t => (t.2.1, t.2.2, t.1)).map fun t => (t.1, t.2.2)) +
        shannonEntropy ((J.map fun t => (t.2.1, t.2.2, t.1)).map fun t => (t.2.1, t.2.2)) -
        shannonEntropy (J.map fun t => (t.2.1, t.2.2, t.1)) -
        shannonEntropy ((J.map fun t => (t.2.1, t.2.2, t.1)).map fun t => t.2.2)) =
      (shannonEntropy (J.map fun t => (t.1, t.2.2)) - shannonEntropy (J.map fun t => (t.1, t.2.2)).snd) +
      (shannonEntropy (J.map fun t => (t.2.2, t.1)) - shannonEntropy (J.map fun t => (t.2.2, t.1)).snd) -
      (∑ x : Bool, P_X.pmf x * shannonEntropy
        { pmf := W_Q.trans x, nonneg := W_Q.nonneg x, sum_one := W_Q.sum_one x }) -
      binaryEntropy p
    have h1 : (J.map fun t => (t.2.1, t.1, t.2.2)).map (fun t => (t.1, t.2.2)) =
        (bsc p hp0 hp1).joint P_X := by
      rw [probDist_map_comp]; exact rpJoint_map_XY p hp0 hp1 P_X W_Q
    have h2 : (J.map fun t => (t.2.1, t.1, t.2.2)).map (fun t => (t.2.1, t.2.2)) =
        J.map (fun t => (t.1, t.2.2)) := by rw [probDist_map_comp]; rfl
    have h3 : (J.map fun t => (t.2.1, t.1, t.2.2)).map (fun t => t.2.2) =
        (J.map fun t => (t.1, t.2.2)).snd := by
      rw [probDist_snd_eq_map, probDist_map_comp, probDist_map_comp]; rfl
    have h4 : (J.map fun t => (t.2.1, t.2.2, t.1)).map (fun t => (t.1, t.2.2)) =
        J.map (fun t => (t.2.1, t.1)) := by rw [probDist_map_comp]; rfl
    have h5 : (J.map fun t => (t.2.1, t.2.2, t.1)).map (fun t => (t.2.1, t.2.2)) =
        J.map (fun t => (t.2.2, t.1)) := by rw [probDist_map_comp]; rfl
    have h6 : (J.map fun t => (t.2.1, t.2.2, t.1)).map (fun t => t.2.2) =
        (J.map fun t => (t.2.2, t.1)).snd := by
      rw [probDist_snd_eq_map, probDist_map_comp, probDist_map_comp]; rfl
    have he1 : shannonEntropy (J.map fun t => (t.2.1, t.1, t.2.2)) = shannonEntropy J := by
      let e : Q × Bool × Bool ≃ Bool × Q × Bool :=
        { toFun := fun t => (t.2.1, t.1, t.2.2), invFun := fun t => (t.2.1, t.1, t.2.2),
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
      have : J.map (fun t => (t.2.1, t.1, t.2.2)) = J.map e := probDist_map_congr (fun _ => rfl) J
      rw [this]; exact shannonEntropy_map_equiv e J
    have he2 : shannonEntropy (J.map fun t => (t.2.1, t.2.2, t.1)) = shannonEntropy J := by
      let e : Q × Bool × Bool ≃ Bool × Bool × Q :=
        { toFun := fun t => (t.2.1, t.2.2, t.1), invFun := fun t => (t.2.2, t.1, t.2.1),
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
      have : J.map (fun t => (t.2.1, t.2.2, t.1)) = J.map e := probDist_map_congr (fun _ => rfl) J
      rw [this]; exact shannonEntropy_map_equiv e J
    rw [h1, h2, h3, h4, h5, h6, he1, he2, hH_J, hH_XY, hH_XQ]
    ring
  rw [hform P₁, hform P₂, hform P_mix]
  have hmix1 : (rpJoint p hp0 hp1 P_mix W_Q).map (fun t => (t.1, t.2.2)) =
      probMix t ht0 ht1 ((rpJoint p hp0 hp1 P₁ W_Q).map fun t => (t.1, t.2.2))
        ((rpJoint p hp0 hp1 P₂ W_Q).map fun t => (t.1, t.2.2)) := by
    refine probDist_ext fun qy => ?_
    unfold ProbDist.map probMix; dsimp only
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : (s.1, s.2.2) = qy
    · simp only [h, ↓reduceIte, rpJoint, P_mix]; ring
    · simp [h]
  have hmix2 : (rpJoint p hp0 hp1 P_mix W_Q).map (fun t => (t.2.2, t.1)) =
      probMix t ht0 ht1 ((rpJoint p hp0 hp1 P₁ W_Q).map fun t => (t.2.2, t.1))
        ((rpJoint p hp0 hp1 P₂ W_Q).map fun t => (t.2.2, t.1)) := by
    refine probDist_ext fun yq => ?_
    unfold ProbDist.map probMix; dsimp only
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : (s.2.2, s.1) = yq
    · simp only [h, ↓reduceIte, rpJoint, P_mix]; ring
    · simp [h]
  have hc1 := condEntropy_concave t ht0 ht1
    ((rpJoint p hp0 hp1 P₁ W_Q).map fun t => (t.1, t.2.2))
    ((rpJoint p hp0 hp1 P₂ W_Q).map fun t => (t.1, t.2.2))
  have hc2 := condEntropy_concave t ht0 ht1
    ((rpJoint p hp0 hp1 P₁ W_Q).map fun t => (t.2.2, t.1))
    ((rpJoint p hp0 hp1 P₂ W_Q).map fun t => (t.2.2, t.1))
  rw [← hmix1] at hc1
  rw [← hmix2] at hc2
  have hlin :
      (∑ x : Bool, P_mix.pmf x * shannonEntropy
          { pmf := W_Q.trans x, nonneg := W_Q.nonneg x, sum_one := W_Q.sum_one x }) =
        t * (∑ x : Bool, P₁.pmf x * shannonEntropy
          { pmf := W_Q.trans x, nonneg := W_Q.nonneg x, sum_one := W_Q.sum_one x }) +
        (1 - t) * (∑ x : Bool, P₂.pmf x * shannonEntropy
          { pmf := W_Q.trans x, nonneg := W_Q.nonneg x, sum_one := W_Q.sum_one x }) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by simp only [P_mix]; ring
  linarith

/-- BSC flip symmetry: flipping `P_X` and `W_Q` preserves `rpObj`. -/
lemma rpObj_flip_symm (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P_X : ProbDist Bool) {Q : Type} [Fintype Q] (W_Q : DMC Bool Q) :
    let P_X' : ProbDist Bool := P_X.map Bool.not
    let W_Q' : DMC Bool Q :=
      { trans := fun x q => W_Q.trans (!x) q
        nonneg := fun x q => W_Q.nonneg (!x) q
        sum_one := fun x => W_Q.sum_one (!x) }
    rpObj p hp0 hp1 P_X' W_Q' = rpObj p hp0 hp1 P_X W_Q := by
  classical
  dsimp only
  let P_X' : ProbDist Bool := P_X.map Bool.not
  let W_Q' : DMC Bool Q :=
    { trans := fun x q => W_Q.trans (!x) q
      nonneg := fun x q => W_Q.nonneg (!x) q
      sum_one := fun x => W_Q.sum_one (!x) }
  have hPX' : ∀ x : Bool, P_X'.pmf x = P_X.pmf (!x) := by
    intro x; unfold P_X' ProbDist.map; dsimp only
    cases x <;> simp [Fintype.sum_bool]
  have hJ_eq : rpJoint p hp0 hp1 P_X' W_Q' =
      (rpJoint p hp0 hp1 P_X W_Q).map (fun t => (t.1, !t.2.1, !t.2.2)) := by
    refine probDist_ext fun t => ?_
    unfold ProbDist.map; dsimp only
    rw [Finset.sum_eq_single (t.1, !t.2.1, !t.2.2)]
    · simp only [Bool.not_not, ↓reduceIte, rpJoint, hPX', W_Q']
      congr 1; cases t.2.1 <;> cases t.2.2 <;> simp [bsc]
    · intro s _ hs
      have hne : (s.1, !s.2.1, !s.2.2) ≠ t := by
        intro h; apply hs
        rcases s with ⟨q, x, y⟩; rcases t with ⟨q', x', y'⟩
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1, by rw [← h.2.1]; simp, by rw [← h.2.2]; simp⟩
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold rpObj condMutualInfo
  rw [hJ_eq]
  simp only [probDist_map_comp]
  let e1 : Bool × Bool ≃ Bool × Bool :=
    { toFun := fun p => (!p.1, !p.2), invFun := fun p => (!p.1, !p.2),
      left_inv := fun ⟨_, _⟩ => by simp, right_inv := fun ⟨_, _⟩ => by simp }
  let e2 : Q × Bool ≃ Q × Bool :=
    { toFun := fun p => (p.1, !p.2), invFun := fun p => (p.1, !p.2),
      left_inv := fun ⟨_, _⟩ => by simp, right_inv := fun ⟨_, _⟩ => by simp }
  let e3 : Bool ≃ Bool :=
    { toFun := Bool.not, invFun := Bool.not, left_inv := Bool.not_not, right_inv := Bool.not_not }
  let e4 : Bool × Q ≃ Bool × Q :=
    { toFun := fun p => (!p.1, p.2), invFun := fun p => (!p.1, p.2),
      left_inv := fun ⟨_, _⟩ => by simp, right_inv := fun ⟨_, _⟩ => by simp }
  let eA : Bool × Q × Bool ≃ Bool × Q × Bool :=
    { toFun := fun t => (!t.1, t.2.1, !t.2.2), invFun := fun t => (!t.1, t.2.1, !t.2.2),
      left_inv := fun ⟨_, _, _⟩ => by simp, right_inv := fun ⟨_, _, _⟩ => by simp }
  let eB : Bool × Bool × Q ≃ Bool × Bool × Q :=
    { toFun := fun t => (!t.1, !t.2.1, t.2.2), invFun := fun t => (!t.1, !t.2.1, t.2.2),
      left_inv := fun ⟨_, _, _⟩ => by simp, right_inv := fun ⟨_, _, _⟩ => by simp }
  let J := rpJoint p hp0 hp1 P_X W_Q
  have hA1 : J.map ((fun t : Bool × Q × Bool => (t.1, t.2.2)) ∘ (fun t : Q × Bool × Bool => (t.2.1, t.1, t.2.2)) ∘ (fun t : Q × Bool × Bool => (t.1, !t.2.1, !t.2.2))) =
      (J.map ((fun t : Bool × Q × Bool => (t.1, t.2.2)) ∘ (fun t : Q × Bool × Bool => (t.2.1, t.1, t.2.2)))).map e1 := by
    rw [probDist_map_comp]; refine probDist_map_congr (fun ⟨_, _, _⟩ => rfl) J
  have hA2 : J.map ((fun t : Bool × Q × Bool => (t.2.1, t.2.2)) ∘ (fun t : Q × Bool × Bool => (t.2.1, t.1, t.2.2)) ∘ (fun t : Q × Bool × Bool => (t.1, !t.2.1, !t.2.2))) =
      (J.map ((fun t : Bool × Q × Bool => (t.2.1, t.2.2)) ∘ (fun t : Q × Bool × Bool => (t.2.1, t.1, t.2.2)))).map e2 := by
    rw [probDist_map_comp]; refine probDist_map_congr (fun ⟨_, _, _⟩ => rfl) J
  have hA3 : J.map ((fun t : Q × Bool × Bool => (t.2.1, t.1, t.2.2)) ∘ (fun t : Q × Bool × Bool => (t.1, !t.2.1, !t.2.2))) =
      (J.map (fun t : Q × Bool × Bool => (t.2.1, t.1, t.2.2))).map eA := by
    rw [probDist_map_comp]; refine probDist_map_congr (fun ⟨_, _, _⟩ => rfl) J
  have hA4 : J.map ((fun t : Bool × Q × Bool => t.2.2) ∘ (fun t : Q × Bool × Bool => (t.2.1, t.1, t.2.2)) ∘ (fun t : Q × Bool × Bool => (t.1, !t.2.1, !t.2.2))) =
      (J.map ((fun t : Bool × Q × Bool => t.2.2) ∘ (fun t : Q × Bool × Bool => (t.2.1, t.1, t.2.2)))).map e3 := by
    rw [probDist_map_comp]; refine probDist_map_congr (fun ⟨_, _, _⟩ => rfl) J
  have hB1 : J.map ((fun t : Bool × Bool × Q => (t.1, t.2.2)) ∘ (fun t : Q × Bool × Bool => (t.2.1, t.2.2, t.1)) ∘ (fun t : Q × Bool × Bool => (t.1, !t.2.1, !t.2.2))) =
      (J.map ((fun t : Bool × Bool × Q => (t.1, t.2.2)) ∘ (fun t : Q × Bool × Bool => (t.2.1, t.2.2, t.1)))).map e4 := by
    rw [probDist_map_comp]; refine probDist_map_congr (fun ⟨_, _, _⟩ => rfl) J
  have hB2 : J.map ((fun t : Bool × Bool × Q => (t.2.1, t.2.2)) ∘ (fun t : Q × Bool × Bool => (t.2.1, t.2.2, t.1)) ∘ (fun t : Q × Bool × Bool => (t.1, !t.2.1, !t.2.2))) =
      (J.map ((fun t : Bool × Bool × Q => (t.2.1, t.2.2)) ∘ (fun t : Q × Bool × Bool => (t.2.1, t.2.2, t.1)))).map e4 := by
    rw [probDist_map_comp]; refine probDist_map_congr (fun ⟨_, _, _⟩ => rfl) J
  have hB3 : J.map ((fun t : Q × Bool × Bool => (t.2.1, t.2.2, t.1)) ∘ (fun t : Q × Bool × Bool => (t.1, !t.2.1, !t.2.2))) =
      (J.map (fun t : Q × Bool × Bool => (t.2.1, t.2.2, t.1))).map eB := by
    rw [probDist_map_comp]; refine probDist_map_congr (fun ⟨_, _, _⟩ => rfl) J
  have hB4 : J.map ((fun t : Bool × Bool × Q => t.2.2) ∘ (fun t : Q × Bool × Bool => (t.2.1, t.2.2, t.1)) ∘ (fun t : Q × Bool × Bool => (t.1, !t.2.1, !t.2.2))) =
      J.map ((fun t : Bool × Bool × Q => t.2.2) ∘ (fun t : Q × Bool × Bool => (t.2.1, t.2.2, t.1))) := rfl
  dsimp only [J] at hA1 hA2 hA3 hA4 hB1 hB2 hB3 hB4
  rw [hA1, hA2, hA3, hA4, hB1, hB2, hB3, hB4,
      shannonEntropy_map_equiv e1, shannonEntropy_map_equiv e2,
      shannonEntropy_map_equiv eA, shannonEntropy_map_equiv e3,
      shannonEntropy_map_equiv e4, shannonEntropy_map_equiv e4,
      shannonEntropy_map_equiv eB]

/-- **Theorem 4(a) (Part 1, eq. (18))**:
    `RP(p) = h(p) - Δ(p)`, achieved by uniform input `Bern(1/2)` and symmetric binary auxiliary
    `Q = X ⊕ Bern(θ*)`. -/
theorem rpBound_eq_binaryEntropy_sub_delta {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    rpBound p (le_of_lt hp0) (by linarith) = binaryEntropy p - Delta p := by
  classical
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := by linarith
  let P_unif : ProbDist Bool := ProbDist.uniform
  have hP_unif_pmf : ∀ x : Bool, P_unif.pmf x = 1 / 2 := fun _ => by
    simp [P_unif, ProbDist.uniform]
  have hH_XY_unif : condEntropy ((bsc p hp0' hp1').joint P_unif) = binaryEntropy p := by
    unfold condEntropy shannonEntropy
    have hY_unif : ((bsc p hp0' hp1').joint P_unif).snd = P_unif := by
      refine probDist_ext fun y => ?_
      change (∑ x : Bool, P_unif.pmf x * (bsc p hp0' hp1').trans x y) = P_unif.pmf y
      rw [Fintype.sum_bool, hP_unif_pmf, hP_unif_pmf, hP_unif_pmf]
      cases y <;> simp [bsc] <;> ring
    rw [hY_unif]
    have hH_unif : ∑ b : Bool, negPLogP (P_unif.pmf b) = 1 := by
      have := Known.shannonEntropy_uniform (α := Bool)
      unfold shannonEntropy at this
      rw [this]
      simp only [Fintype.card_bool, Nat.cast_ofNat, log2]
      exact div_self (ne_of_gt (Real.log_pos (by norm_num)))
    rw [hH_unif, Fintype.sum_prod_type]
    have hterm : ∀ x : Bool,
        (∑ y : Bool, negPLogP (((bsc p hp0' hp1').joint P_unif).pmf (x, y))) =
          (1 / 2 : ℝ) + (1 / 2 : ℝ) * binaryEntropy p := by
      intro x
      change (∑ y : Bool, negPLogP ((1 / 2 : ℝ) * (bsc p hp0' hp1').trans x y)) = _
      rw [Fintype.sum_bool]
      have hnh : negPLogP (1 / 2) = 1 / 2 := by
        unfold negPLogP log2
        rw [if_neg (by norm_num)]
        have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
          rw [one_div, Real.log_inv]
        rw [hloghalf]
        have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
        field_simp [hlog2]
      cases x
      · simp only [bsc, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
        rw [negPLogP_mul_split (by norm_num) hp0', negPLogP_mul_split (by norm_num) (by linarith), hnh]
        unfold binaryEntropy; ring
      · simp only [bsc, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
        rw [negPLogP_mul_split (by norm_num) (by linarith), negPLogP_mul_split (by norm_num) hp0', hnh]
        unfold binaryEntropy; ring
    simp_rw [hterm, Fintype.sum_bool]
    ring
  have hInf_unif :
      sInf { r : ℝ | ∃ (k : ℕ) (W_Q : DMC Bool (Fin (k + 1))),
        r = rpObj p hp0' hp1' P_unif W_Q } = binaryEntropy p - Delta p := by
    refine le_antisymm ?_ ?_
    · obtain ⟨θ, hθmem, hθeq⟩ := exists_psi_eq_delta hp0' hp1'
      let W_sym : DMC Bool (Fin 2) :=
        { trans := fun x q => (bsc θ hθmem.1 (by linarith [hθmem.2])).trans x (q.1 == 1)
          nonneg := fun x q => (bsc θ hθmem.1 (by linarith [hθmem.2])).nonneg x _
          sum_one := fun x => by
            rw [Fin.sum_univ_two]
            cases x <;> simp [bsc] <;> ring }
      have hbdd : BddBelow { r : ℝ | ∃ (k : ℕ) (W_Q : DMC Bool (Fin (k + 1))),
          r = rpObj p hp0' hp1' P_unif W_Q } :=
        ⟨0, by rintro _ ⟨_, _, rfl⟩; exact add_nonneg (condMutualInfo_nonneg _) (condMutualInfo_nonneg _)⟩
      refine le_trans (csInf_le hbdd ⟨1, W_sym, rfl⟩) ?_
      rw [rpObj_eq_posterior p hp0' hp1' P_unif W_sym, hH_XY_unif]
      have hPQ : ∀ q : Fin 2, ((rpJoint p hp0' hp1' P_unif W_sym).map fun t => t.1).pmf q = 1 / 2 := by
        intro q
        rw [rpJoint_map_Q_pmf, hP_unif_pmf, hP_unif_pmf]
        fin_cases q <;> simp [W_sym, bsc] <;> ring
      rw [Fin.sum_univ_two, hPQ 0, hPQ 1]
      have h0 : P_unif.pmf true * W_sym.trans true 0 / (1 / 2 : ℝ) = θ := by
        rw [hP_unif_pmf]; simp only [W_sym, bsc]; norm_num
      have h1 : P_unif.pmf true * W_sym.trans true 1 / (1 / 2 : ℝ) = 1 - θ := by
        rw [hP_unif_pmf]; simp only [W_sym, bsc]; norm_num
      rw [if_neg (by norm_num), if_neg (by norm_num), h0, h1, psi_symm, hθeq]
      linarith
    · refine le_csInf ?_ ?_
      · let W0 : DMC Bool (Fin 1) :=
          { trans := fun _ _ => 1, nonneg := fun _ _ => zero_le_one, sum_one := fun _ => by simp }
        exact ⟨rpObj p hp0' hp1' P_unif W0, 0, W0, rfl⟩
      · rintro r ⟨k, W_Q, rfl⟩
        rw [rpObj_eq_posterior p hp0' hp1' P_unif W_Q, hH_XY_unif]
        let P_Q := (rpJoint p hp0' hp1' P_unif W_Q).map fun t => t.1
        have hsum_le :
            (∑ q : Fin (k + 1), if P_Q.pmf q = 0 then 0 else
              P_Q.pmf q * psi p (P_unif.pmf true * W_Q.trans true q / P_Q.pmf q)) ≤ Delta p := by
          calc _ ≤ ∑ q : Fin (k + 1), P_Q.pmf q * Delta p := by
                refine Finset.sum_le_sum fun q _ => ?_
                by_cases hq : P_Q.pmf q = 0
                · simp [hq]
                · rw [if_neg hq]
                  refine mul_le_mul_of_nonneg_left ?_ (P_Q.nonneg q)
                  have hθ0 : 0 ≤ P_unif.pmf true * W_Q.trans true q / P_Q.pmf q :=
                    div_nonneg (mul_nonneg (P_unif.nonneg _) (W_Q.nonneg _ _)) (P_Q.nonneg q)
                  have hθ1 : P_unif.pmf true * W_Q.trans true q / P_Q.pmf q ≤ 1 := by
                    rw [div_le_one (lt_of_le_of_ne (P_Q.nonneg q) (Ne.symm hq))]
                    have hPQ_eq := rpJoint_map_Q_pmf p hp0' hp1' P_unif W_Q q
                    linarith [mul_nonneg (P_unif.nonneg false) (W_Q.nonneg false q)]
                  exact psi_le_delta hp0' hp1' hθ0 hθ1
            _ = Delta p := by rw [← Finset.sum_mul, P_Q.sum_one, one_mul]
        linarith
  unfold rpBound
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨binaryEntropy p - Delta p, P_unif, hInf_unif.symm⟩ ?_
    rintro v ⟨P_X, rfl⟩
    let P_X' : ProbDist Bool := P_X.map Bool.not
    have hmix_eq : (⟨fun x => (1 / 2 : ℝ) * P_X.pmf x + (1 - 1 / 2) * P_X'.pmf x,
        fun x => add_nonneg (mul_nonneg (by norm_num) (P_X.nonneg x)) (mul_nonneg (by norm_num) (P_X'.nonneg x)),
        (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P_X.sum_one, P_X'.sum_one]; ring)⟩ : ProbDist Bool) = P_unif := by
      refine probDist_ext fun x => ?_
      have hPX' : P_X'.pmf x = P_X.pmf (!x) := by
        unfold P_X' ProbDist.map; dsimp only; cases x <;> simp [Fintype.sum_bool]
      change (1 / 2 : ℝ) * P_X.pmf x + (1 - 1 / 2) * P_X'.pmf x = 1 / 2
      rw [hPX']
      have hsum : P_X.pmf x + P_X.pmf (!x) = 1 := by
        have := P_X.sum_one; rw [Fintype.sum_bool] at this; cases x <;> simp <;> linarith
      linarith
    have hInf_symm :
        sInf { r : ℝ | ∃ (k : ℕ) (W_Q : DMC Bool (Fin (k + 1))), r = rpObj p hp0' hp1' P_X' W_Q } =
        sInf { r : ℝ | ∃ (k : ℕ) (W_Q : DMC Bool (Fin (k + 1))), r = rpObj p hp0' hp1' P_X W_Q } := by
      apply congrArg sInf; ext r
      constructor
      · rintro ⟨k, W_Q, rfl⟩
        let W_Q' : DMC Bool (Fin (k + 1)) :=
          DMC.mk (fun x q => W_Q.trans (!x) q) (fun x q => W_Q.nonneg (!x) q) (fun x => W_Q.sum_one (!x))
        refine ⟨k, W_Q', ?_⟩
        have h := rpObj_flip_symm p hp0' hp1' P_X W_Q'
        have hW : (DMC.mk (fun x q => W_Q'.trans (!x) q) (fun x q => W_Q'.nonneg (!x) q)
            (fun x => W_Q'.sum_one (!x))) = W_Q := by
          cases W_Q; congr; funext x q; simp [W_Q']
        rw [hW] at h; exact h
      · rintro ⟨k, W_Q, rfl⟩
        let W_Q' : DMC Bool (Fin (k + 1)) :=
          DMC.mk (fun x q => W_Q.trans (!x) q) (fun x q => W_Q.nonneg (!x) q) (fun x => W_Q.sum_one (!x))
        exact ⟨k, W_Q', (rpObj_flip_symm p hp0' hp1' P_X W_Q).symm⟩
    have hle_unif :
        sInf { r : ℝ | ∃ (k : ℕ) (W_Q : DMC Bool (Fin (k + 1))), r = rpObj p hp0' hp1' P_X W_Q } ≤
        sInf { r : ℝ | ∃ (k : ℕ) (W_Q : DMC Bool (Fin (k + 1))), r = rpObj p hp0' hp1' P_unif W_Q } := by
      refine le_csInf ?_ ?_
      · let W0 : DMC Bool (Fin 1) :=
          { trans := fun _ _ => 1, nonneg := fun _ _ => zero_le_one, sum_one := fun _ => by simp }
        exact ⟨rpObj p hp0' hp1' P_unif W0, 0, W0, rfl⟩
      · rintro r ⟨k, W_Q, rfl⟩
        have hconc := rpObj_concave_in_PX p hp0' hp1' W_Q P_X P_X' (1 / 2) (by norm_num) (by norm_num)
        rw [hmix_eq] at hconc
        have hbdd1 : BddBelow { r : ℝ | ∃ (k : ℕ) (W_Q : DMC Bool (Fin (k + 1))),
            r = rpObj p hp0' hp1' P_X W_Q } :=
          ⟨0, by rintro _ ⟨_, _, rfl⟩; exact add_nonneg (condMutualInfo_nonneg _) (condMutualInfo_nonneg _)⟩
        have hbdd2 : BddBelow { r : ℝ | ∃ (k : ℕ) (W_Q : DMC Bool (Fin (k + 1))),
            r = rpObj p hp0' hp1' P_X' W_Q } :=
          ⟨0, by rintro _ ⟨_, _, rfl⟩; exact add_nonneg (condMutualInfo_nonneg _) (condMutualInfo_nonneg _)⟩
        have h1 : sInf { r : ℝ | ∃ (k : ℕ) (W_Q : DMC Bool (Fin (k + 1))), r = rpObj p hp0' hp1' P_X W_Q } ≤
            rpObj p hp0' hp1' P_X W_Q := csInf_le hbdd1 ⟨k, W_Q, rfl⟩
        have h2 : sInf { r : ℝ | ∃ (k : ℕ) (W_Q : DMC Bool (Fin (k + 1))), r = rpObj p hp0' hp1' P_X' W_Q } ≤
            rpObj p hp0' hp1' P_X' W_Q := csInf_le hbdd2 ⟨k, W_Q, rfl⟩
        rw [hInf_symm] at h2
        linarith
    linarith [hInf_unif]
  · refine le_csSup ?_ ⟨P_unif, hInf_unif.symm⟩
    refine ⟨3, ?_⟩
    rintro v ⟨P_X, rfl⟩
    let W0 : DMC Bool (Fin 1) :=
      { trans := fun _ _ => 1, nonneg := fun _ _ => zero_le_one, sum_one := fun _ => by simp }
    have hbdd : BddBelow { r : ℝ | ∃ (k : ℕ) (W_Q : DMC Bool (Fin (k + 1))),
        r = rpObj p hp0' hp1' P_X W_Q } :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact add_nonneg (condMutualInfo_nonneg _) (condMutualInfo_nonneg _)⟩
    have hle := csInf_le hbdd ⟨0, W0, rfl⟩
    have hle3 : rpObj p hp0' hp1' P_X W0 ≤ 3 := by
      rw [rpObj_eq_posterior p hp0' hp1' P_X W0]
      have hce : condEntropy ((bsc p hp0' hp1').joint P_X) ≤ 1 := by
        have h := condEntropy_le_log2_card ((bsc p hp0' hp1').joint P_X)
        simp only [Fintype.card_bool, Nat.cast_ofNat, log2] at h
        rw [div_self (ne_of_gt (Real.log_pos (by norm_num)))] at h
        exact h
      have hPQ0 : ((rpJoint p hp0' hp1' P_X W0).map fun t => t.1).pmf 0 = 1 := by
        have := ((rpJoint p hp0' hp1' P_X W0).map fun t => t.1).sum_one
        simpa using this
      simp only [Fin.sum_univ_one, hPQ0, one_ne_zero, ↓reduceIte, one_mul, div_one, W0, mul_one]
      have hθ0 : 0 ≤ P_X.pmf true := P_X.nonneg true
      have hθ1 : P_X.pmf true ≤ 1 := by
        have := P_X.sum_one; rw [Fintype.sum_bool] at this; linarith [P_X.nonneg false]
      unfold psi
      have h1 := binaryEntropy_nonneg (P_X.pmf true) hθ0 hθ1
      have h2 := binaryEntropy_nonneg p hp0' hp1'
      have h3 := binaryEntropy_le_one (binaryConv_mem_Icc hθ0 hθ1 hp0' hp1').1
        (binaryConv_mem_Icc hθ0 hθ1 hp0' hp1').2
      linarith
    linarith

/-! ### Part 3: Concavity Tangent Bound, Lower Bound on `Δ(p)`, and Collapse Threshold `p₁` -/

/-- Concavity tangent bound for `binaryEntropy`:
    for `x ∈ (0, 1)` and `y ∈ [0, 1]`, `h(y) ≤ h(x) + (y - x) log₂((1 - x) / x)`. -/
lemma binaryEntropy_le_tangent {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    binaryEntropy y ≤ binaryEntropy x + (y - x) * log2 ((1 - x) / x) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f : ℝ → ℝ := fun u => binaryEntropy u - u * log2 ((1 - x) / x)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    continuousOn_binaryEntropy.sub (continuousOn_id.mul continuousOn_const)
  have hf_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (log2 ((1 - u) / u) - log2 ((1 - x) / x)) u := by
    intro u hu
    have h1 := hasDerivAt_binaryEntropy hu.1 hu.2
    have h2 : HasDerivAt (fun t : ℝ => t * log2 ((1 - x) / x)) (log2 ((1 - x) / x)) u := by
      have h := (hasDerivAt_id u).mul_const (log2 ((1 - x) / x))
      have hfn : (fun t : ℝ => id t * log2 ((1 - x) / x)) = (fun t : ℝ => t * log2 ((1 - x) / x)) := rfl
      rw [hfn] at h; convert h using 1; ring
    exact h1.sub h2
  by_cases hyx : y ≤ x
  · -- f is monotone on [0, x] since deriv ≥ 0
    have hmono : MonotoneOn f (Set.Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (hf_cont.mono (Set.Icc_subset_Icc_right (le_of_lt hx1))) ?_ ?_
      · intro u hu; rw [interior_Icc] at hu
        exact (hf_deriv u ⟨hu.1, lt_trans hu.2 hx1⟩).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [(hf_deriv u ⟨hu.1, lt_trans hu.2 hx1⟩).deriv]
        unfold log2
        have hle : (1 - x) / x ≤ (1 - u) / u := by
          rw [div_le_div_iff₀ hx0 hu.1]; nlinarith [hu.2]
        have := div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos (by linarith) hx0) hle) (le_of_lt hlog2)
        linarith
    have := hmono ⟨hy0, hyx⟩ ⟨le_of_lt hx0, le_rfl⟩ hyx
    dsimp only [f] at this; linarith
  · -- f is antitone on [x, 1] since deriv ≤ 0
    have hxy : x ≤ y := le_of_not_ge hyx
    have hanti : AntitoneOn f (Set.Icc x 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x 1)
        (hf_cont.mono (Set.Icc_subset_Icc_left (le_of_lt hx0))) ?_ ?_
      · intro u hu; rw [interior_Icc] at hu
        exact (hf_deriv u ⟨lt_trans hx0 hu.1, hu.2⟩).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [(hf_deriv u ⟨lt_trans hx0 hu.1, hu.2⟩).deriv]
        unfold log2
        have hle : (1 - u) / u ≤ (1 - x) / x := by
          rw [div_le_div_iff₀ (lt_trans hx0 hu.1) hx0]; nlinarith [hu.1]
        have := div_le_div_of_nonneg_right
          (Real.log_le_log (div_pos (by linarith [hu.2]) (lt_trans hx0 hu.1)) hle) (le_of_lt hlog2)
        linarith
    have := hanti ⟨le_rfl, le_of_lt hx1⟩ ⟨hxy, hy1⟩ hxy
    dsimp only [f] at this; linarith

/-- **Theorem 4(b) (Part 1, eq. (21), Lower Bound on `Δ(p)`)**:
    For every `p ∈ (0, 1/2)`, `Δ(p) ≥ log₂(1 + (p / (1 - p))^{2(1 - 2p)})`. -/
theorem delta_lower_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    log2 (1 + (p / (1 - p)) ^ (2 * (1 - 2 * p))) ≤ Delta p := by
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := by linarith
  have h1mp : 0 < 1 - p := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := 2 * (1 - 2 * p) * log2 ((1 - p) / p)
  set r : ℝ := (p / (1 - p)) ^ (2 * (1 - 2 * p))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hp0 h1mp) _
  have hr_lt_one : r < 1 :=
    Real.rpow_lt_one (le_of_lt (div_pos hp0 h1mp)) ((div_lt_one h1mp).mpr (by linarith)) (by linarith)
  have hr_eq : (2 : ℝ) ^ (-a) = r := by
    dsimp only [r, a]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos (div_pos hp0 h1mp)]
    congr 1; unfold log2
    rw [Real.log_div (ne_of_gt h1mp) (ne_of_gt hp0),
        Real.log_div (ne_of_gt hp0) (ne_of_gt h1mp)]
    field_simp [ne_of_gt hlog2]; ring
  set θ : ℝ := r / (1 + r)
  have hθ_pos : 0 < θ := div_pos hr_pos (by linarith)
  have hθ_half : θ < 1 / 2 := by
    dsimp only [θ]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h1mθ : 1 - θ = 1 / (1 + r) := by dsimp only [θ]; field_simp [ne_of_gt (by linarith : 0 < 1 + r)]; ring
  have hval : binaryEntropy θ - a * θ = log2 (1 + r) := by
    unfold binaryEntropy negPLogP log2
    rw [if_neg (not_le.mpr hθ_pos), if_neg (not_le.mpr (by linarith : 0 < 1 - θ))]
    have hlog_r : Real.log r = -a * Real.log 2 := by
      rw [← hr_eq, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    have hlog_θ : Real.log θ = Real.log r - Real.log (1 + r) :=
      Real.log_div (ne_of_gt hr_pos) (ne_of_gt (by linarith))
    have hlog_1mθ : Real.log (1 - θ) = -Real.log (1 + r) := by
      rw [h1mθ, one_div, Real.log_inv]
    rw [hlog_θ, hlog_1mθ, hlog_r]
    field_simp [ne_of_gt hlog2]; ring
  have hconv_mem := binaryConv_mem_Icc (le_of_lt hθ_pos) (by linarith) hp0' hp1'
  have htang := binaryEntropy_le_tangent hp0 (by linarith) hconv_mem.1 hconv_mem.2
  have hdiff : binaryConv θ p - p = θ * (1 - 2 * p) := by unfold binaryConv; ring
  rw [hdiff] at htang
  have hpsi_ge : binaryEntropy θ - a * θ ≤ psi p θ := by
    unfold psi; dsimp only [a]; linarith
  rw [hval] at hpsi_ge
  exact le_trans hpsi_ge (psi_le_delta hp0' hp1' (le_of_lt hθ_pos) (by linarith))

lemma delta_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : 0 < Delta p := by
  have hlb := delta_lower_bound hp0 hp1
  have hr_pos : 0 < (p / (1 - p)) ^ (2 * (1 - 2 * p)) :=
    Real.rpow_pos_of_pos (div_pos hp0 (by linarith)) _
  have hlog : 0 < log2 (1 + (p / (1 - p)) ^ (2 * (1 - 2 * p))) := by
    unfold log2
    exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))
  linarith

/-- Helper: derivative of `t ↦ log((1 + c t) / (1 - c t))` at `x` with `|c x| < 1`. -/
lemma hasDerivAt_log_one_add_div_sub {c x : ℝ} (hp : 0 < 1 + c * x) (hm : 0 < 1 - c * x) :
    HasDerivAt (fun t : ℝ => Real.log ((1 + c * t) / (1 - c * t))) (2 * c / (1 - (c * x) ^ 2)) x := by
  have hadd : HasDerivAt (fun t : ℝ => 1 + c * t) c x := by
    have h := (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul c)
    have hfn : ((fun _ : ℝ => (1 : ℝ)) + fun y => c * id y) = (fun t => 1 + c * t) := rfl
    rw [hfn] at h; convert h using 1; ring
  have hsub : HasDerivAt (fun t : ℝ => 1 - c * t) (-c) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul c)
    have hfn : ((fun _ : ℝ => (1 : ℝ)) - fun y => c * id y) = (fun t => 1 - c * t) := rfl
    rw [hfn] at h; convert h using 1; ring
  have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 + c * t)) (c / (1 + c * x)) x := by
    have h := (Real.hasDerivAt_log (ne_of_gt hp)).comp x hadd
    have hfn : (Real.log ∘ fun t => 1 + c * t) = (fun t => Real.log (1 + c * t)) := rfl
    rw [hfn] at h; convert h using 1; ring
  have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - c * t)) (-c / (1 - c * x)) x := by
    have h := (Real.hasDerivAt_log (ne_of_gt hm)).comp x hsub
    have hfn : (Real.log ∘ fun t => 1 - c * t) = (fun t => Real.log (1 - c * t)) := rfl
    rw [hfn] at h; convert h using 1; ring
  have heq : ∀ᶠ t in nhds x,
      Real.log ((1 + c * t) / (1 - c * t)) = Real.log (1 + c * t) - Real.log (1 - c * t) := by
    have h1 : ∀ᶠ t in nhds x, 0 < 1 + c * t :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually (Ioi_mem_nhds hp)
    have h2 : ∀ᶠ t in nhds x, 0 < 1 - c * t :=
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually (Ioi_mem_nhds hm)
    filter_upwards [h1, h2] with t ht1 ht2
    exact Real.log_div (ne_of_gt ht1) (ne_of_gt ht2)
  have htot := (hd1.sub hd2).congr_of_eventuallyEq heq
  convert htot using 1
  have hsq : 1 - (c * x) ^ 2 = (1 + c * x) * (1 - c * x) := by ring
  rw [hsq]; field_simp [ne_of_gt hp, ne_of_gt hm]; ring

/-- Helper: derivative of `G(x) = 2(1 - h((1 - ρ x)/2)) - (1 - h((1 - x)/2))` on `(0, 1)`. -/
lemma hasDerivAt_sdpi_diff {ρ x : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ => 2 * (1 - binaryEntropy ((1 - ρ * t) / 2)) - (1 - binaryEntropy ((1 - t) / 2)))
      ((2 * ρ * Real.log ((1 + ρ * x) / (1 - ρ * x)) - Real.log ((1 + x) / (1 - x))) / (2 * Real.log 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ => (1 - ρ * t) / 2) (-ρ / 2) x := by
    have h := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul ρ)).div_const (2 : ℝ)
    have hfn : (fun t : ℝ => ((fun _ : ℝ => (1 : ℝ)) - fun y => ρ * id y) t / 2) = (fun t => (1 - ρ * t) / 2) := rfl
    rw [hfn] at h; convert h using 1; ring
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) / 2) (-1 / 2) x := by
    have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).div_const (2 : ℝ)
    have hfn : (fun t : ℝ => ((fun _ : ℝ => (1 : ℝ)) - (id : ℝ → ℝ)) t / 2) = (fun t => (1 - t) / 2) := rfl
    rw [hfn] at h; convert h using 1; ring
  have harg1_pos : 0 < (1 - ρ * x) / 2 := by nlinarith
  have harg1_lt1 : (1 - ρ * x) / 2 < 1 := by nlinarith
  have harg2_pos : 0 < (1 - x) / 2 := by linarith
  have harg2_lt1 : (1 - x) / 2 < 1 := by linarith
  have hd1 : HasDerivAt (fun t : ℝ => binaryEntropy ((1 - ρ * t) / 2))
      (log2 ((1 + ρ * x) / (1 - ρ * x)) * (-ρ / 2)) x := by
    have h := (hasDerivAt_binaryEntropy harg1_pos harg1_lt1).comp x h1
    have hfn : (binaryEntropy ∘ fun t => (1 - ρ * t) / 2) = (fun t => binaryEntropy ((1 - ρ * t) / 2)) := rfl
    rw [hfn] at h
    have ha : (1 - (1 - ρ * x) / 2) / ((1 - ρ * x) / 2) = (1 + ρ * x) / (1 - ρ * x) := by
      field_simp [ne_of_gt (by nlinarith : 0 < 1 - ρ * x)]; ring
    rwa [ha] at h
  have hd2 : HasDerivAt (fun t : ℝ => binaryEntropy ((1 - t) / 2))
      (log2 ((1 + x) / (1 - x)) * (-1 / 2)) x := by
    have h := (hasDerivAt_binaryEntropy harg2_pos harg2_lt1).comp x h2
    have hfn : (binaryEntropy ∘ fun t => (1 - t) / 2) = (fun t => binaryEntropy ((1 - t) / 2)) := rfl
    rw [hfn] at h
    have ha : (1 - (1 - x) / 2) / ((1 - x) / 2) = (1 + x) / (1 - x) := by
      field_simp [ne_of_gt (by linarith : 0 < 1 - x)]; ring
    rwa [ha] at h
  have htot := (((hasDerivAt_const x (1 : ℝ)).sub hd1).const_mul (2 : ℝ)).sub ((hasDerivAt_const x (1 : ℝ)).sub hd2)
  convert htot using 1
  unfold log2; ring

lemma sdpi_diff_le_zero {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ^ 2 ≤ 1 / 2) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      2 * (1 - binaryEntropy ((1 - ρ * x) / 2)) - (1 - binaryEntropy ((1 - x) / 2)) ≤ 0 := by
  have hρ1 : ρ < 1 := by nlinarith
  let G : ℝ → ℝ := fun x => 2 * (1 - binaryEntropy ((1 - ρ * x) / 2)) - (1 - binaryEntropy ((1 - x) / 2))
  have hG0 : G 0 = 0 := by dsimp only [G]; simp only [mul_zero, sub_zero, binaryEntropy_half]; ring
  let F : ℝ → ℝ := fun x => 2 * ρ * Real.log ((1 + ρ * x) / (1 - ρ * x)) - Real.log ((1 + x) / (1 - x))
  have hF0 : F 0 = 0 := by dsimp only [F]; simp
  have hF_anti : AntitoneOn F (Set.Ico 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) ?_ ?_ ?_
    · refine (continuousOn_const.mul (ContinuousOn.log ?_ ?_)).sub (ContinuousOn.log ?_ ?_)
      · exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).div
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
          (fun x hx => by
            have hx0 : 0 ≤ x := hx.1; have hx1 : x < 1 := hx.2
            change 1 - ρ * x ≠ 0; exact ne_of_gt (by nlinarith))
      · intro x hx; have hx0 : 0 ≤ x := hx.1; have hx1 : x < 1 := hx.2
        exact ne_of_gt (div_pos (by nlinarith) (by nlinarith))
      · exact (continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
          (fun x hx => by have hx1 : x < 1 := hx.2; change 1 - x ≠ 0; exact ne_of_gt (by linarith))
      · intro x hx; exact ne_of_gt (div_pos (by linarith [hx.1]) (by linarith [hx.2]))
    · intro x hx; rw [interior_Ico] at hx
      have hx0 : 0 < x := hx.1; have hx1 : x < 1 := hx.2
      have h1 := hasDerivAt_log_one_add_div_sub (c := ρ) (x := x) (by nlinarith) (by nlinarith)
      have h2 : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (2 / (1 - x ^ 2)) x := by
        simpa using hasDerivAt_log_one_add_div_sub (c := 1) (x := x) (by linarith) (by linarith)
      exact ((h1.const_mul (2 * ρ)).sub h2).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ico] at hx
      have hx0 : 0 < x := hx.1; have hx1 : x < 1 := hx.2
      have h1 := hasDerivAt_log_one_add_div_sub (c := ρ) (x := x) (by nlinarith) (by nlinarith)
      have h2 : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (2 / (1 - x ^ 2)) x := by
        simpa using hasDerivAt_log_one_add_div_sub (c := 1) (x := x) (by linarith) (by linarith)
      have hFderiv : HasDerivAt F (2 * ρ * (2 * ρ / (1 - (ρ * x) ^ 2)) - 2 / (1 - x ^ 2)) x :=
        (h1.const_mul (2 * ρ)).sub h2
      rw [hFderiv.deriv]
      have hrx0 : 0 < ρ * x := mul_pos hρ0 hx0
      have hrx1 : ρ * x < 1 := by nlinarith
      have hd1 : 0 < 1 - (ρ * x) ^ 2 := by nlinarith
      have hd2 : 0 < 1 - x ^ 2 := by nlinarith
      have hsimp : 2 * ρ * (2 * ρ / (1 - (ρ * x) ^ 2)) - 2 / (1 - x ^ 2) =
          2 * ((2 * ρ ^ 2 - 1) - ρ ^ 2 * x ^ 2) / ((1 - (ρ * x) ^ 2) * (1 - x ^ 2)) := by
        rw [mul_div_assoc', div_sub_div _ _ (ne_of_gt hd1) (ne_of_gt hd2)]
        congr 1; ring
      rw [hsimp]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x]) (mul_nonneg (le_of_lt hd1) (le_of_lt hd2))
  have hG_anti : AntitoneOn G (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · refine (continuousOn_const.mul (continuousOn_const.sub (continuousOn_binaryEntropy.comp ?_ ?_))).sub
        (continuousOn_const.sub (continuousOn_binaryEntropy.comp ?_ ?_))
      · fun_prop
      · intro x hx; have hx0 : 0 ≤ x := hx.1; have hx1 : x ≤ 1 := hx.2; exact ⟨by nlinarith, by nlinarith⟩
      · fun_prop
      · intro x hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · intro x hx; rw [interior_Icc] at hx
      exact (hasDerivAt_sdpi_diff hρ0 hρ1 hx.1 hx.2).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hasDerivAt_sdpi_diff hρ0 hρ1 hx.1 hx.2).deriv]
      have hFle : F x ≤ 0 := by
        have := hF_anti ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hx.1, hx.2⟩ (le_of_lt hx.1)
        rwa [hF0] at this
      exact div_nonpos_of_nonpos_of_nonneg hFle (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  intro x hx
  have := hG_anti ⟨le_rfl, zero_le_one⟩ hx hx.1
  rwa [hG0] at this

/-- **Theorem 4(a) (Part 2, eq. (19), Collapse Threshold `p₁ = (1 - 2^{-1/2}) / 2`)**:
    - For all `p ∈ [p₁, 1/2)`, `RP(p) = 1 - h(p) = min(h(p), 1 - h(p))`.
    - For all `p ∈ (0, p₁)`, `RP(p) < min(h(p), 1 - h(p))` strictly. -/
theorem rpBound_collapse_threshold {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    (p1Threshold ≤ p →
      rpBound p (le_of_lt hp0) (by linarith) = 1 - binaryEntropy p ∧
      1 - binaryEntropy p = min (binaryEntropy p) (1 - binaryEntropy p)) ∧
    (p < p1Threshold →
      rpBound p (le_of_lt hp0) (by linarith) < min (binaryEntropy p) (1 - binaryEntropy p)) := by
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := by linarith
  rw [rpBound_eq_binaryEntropy_sub_delta hp0 hp1]
  set ρ : ℝ := 1 - 2 * p
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hpsi_half : psi p (1 / 2) = 2 * binaryEntropy p - 1 := by
    unfold psi binaryConv
    have h1 : (1 / 2 : ℝ) * (1 - p) + (1 - 1 / 2) * p = 1 / 2 := by ring
    rw [h1, binaryEntropy_half]; ring
  have hpsi_diff : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      psi p ((1 - x) / 2) - psi p (1 / 2) =
        2 * (1 - binaryEntropy ((1 - ρ * x) / 2)) - (1 - binaryEntropy ((1 - x) / 2)) := by
    intro x _
    rw [hpsi_half]
    unfold psi binaryConv
    have hconv : (1 - x) / 2 * (1 - p) + (1 - (1 - x) / 2) * p = (1 - ρ * x) / 2 := by
      dsimp only [ρ]; ring
    rw [hconv]; ring
  constructor
  · intro hp_ge
    have hρ_le : ρ ≤ (Real.sqrt 2)⁻¹ := by
      dsimp only [ρ]; rw [← one_sub_two_p1Threshold]; linarith
    have hρ2 : ρ ^ 2 ≤ 1 / 2 := by
      have hsq : ρ ^ 2 ≤ ((Real.sqrt 2)⁻¹) ^ 2 :=
        sq_le_sq' (by linarith [inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]) hρ_le
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← one_div] at hsq
      exact hsq
    have hDelta_eq : Delta p = 2 * binaryEntropy p - 1 := by
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨psi p (1 / 2), ⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩⟩ ?_
        rintro _ ⟨θ, ⟨hθ0, hθhalf⟩, rfl⟩
        set x := 1 - 2 * θ
        have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hθ_eq : θ = (1 - x) / 2 := by dsimp only [x]; ring
        rw [hθ_eq]
        have hle := sdpi_diff_le_zero hρ0 hρ2 x hx
        linarith [hpsi_diff x hx, hpsi_half]
      · rw [← hpsi_half]
        exact psi_le_delta hp0' hp1' (by norm_num) (by norm_num)
    constructor
    · rw [hDelta_eq]; ring
    · have hp1_gt : (1 / 8 : ℝ) < p1Threshold := by
        rw [p1Threshold_eq_sqrt]
        have hsq : (1.4 : ℝ) < Real.sqrt 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have hinv : (Real.sqrt 2)⁻¹ < (1.4 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hsq
        linarith
      have hh_eighth : (1 / 2 : ℝ) < binaryEntropy (1 / 8) := by
        unfold binaryEntropy negPLogP log2
        rw [if_neg (by norm_num), if_neg (by norm_num)]
        have h1 : (1 - (1 / 8 : ℝ)) = 7 / 8 := by norm_num
        rw [h1]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlog2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have hlog8 : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
          have : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) := by norm_num
          rw [this, Real.log_zpow]; push_cast; ring
        have hlog78 : Real.log (7 / 8 : ℝ) ≤ -(1 / 8 : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 8)]
        rw [hlog8]
        have hsimp : -(1 / 8 : ℝ) * (-3 * Real.log 2 / Real.log 2) +
            -(7 / 8 : ℝ) * (Real.log (7 / 8) / Real.log 2) =
            3 / 8 - (7 / 8) * Real.log (7 / 8) / Real.log 2 := by
          field_simp [ne_of_gt hlog2_pos]; ring
        rw [hsimp]
        have hbound : (1 / 8 : ℝ) < -(7 / 8 * Real.log (7 / 8) / Real.log 2) := by
          rw [← neg_div, lt_div_iff₀ hlog2_pos]; nlinarith
        linarith
      have hhp : (1 / 2 : ℝ) < binaryEntropy p := by
        have hmono := binaryEntropy_mono_Icc (a := 1 / 8) (b := p) ⟨by norm_num, by norm_num⟩
          ⟨hp0', le_of_lt hp1⟩ (by linarith [hp1_gt, hp_ge])
        linarith
      rw [min_eq_right (by linarith)]
  · intro hp_lt
    refine lt_min ?_ ?_
    · linarith [delta_pos hp0 hp1]
    · have hρ_gt : (Real.sqrt 2)⁻¹ < ρ := by
        dsimp only [ρ]; rw [← one_sub_two_p1Threshold]; linarith
      have hρ2 : 1 / 2 < ρ ^ 2 := by
        have hsq : ((Real.sqrt 2)⁻¹) ^ 2 < ρ ^ 2 :=
          sq_lt_sq' (by linarith [inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]) hρ_gt
        rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← one_div] at hsq
        exact hsq
      have hF_pos : ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Ioo (0 : ℝ) δ,
          0 < 2 * ρ * Real.log ((1 + ρ * x) / (1 - ρ * x)) - Real.log ((1 + x) / (1 - x)) := by
        let F : ℝ → ℝ := fun x => 2 * ρ * Real.log ((1 + ρ * x) / (1 - ρ * x)) - Real.log ((1 + x) / (1 - x))
        have hF0 : F 0 = 0 := by dsimp only [F]; simp
        have h1 := hasDerivAt_log_one_add_div_sub (c := ρ) (x := 0) (by norm_num) (by norm_num)
        have h2 : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t))) 2 0 := by
          simpa using hasDerivAt_log_one_add_div_sub (c := 1) (x := 0) (by norm_num) (by norm_num)
        have hderiv : HasDerivAt F (2 * (2 * ρ ^ 2 - 1)) 0 := by
          convert (h1.const_mul (2 * ρ)).sub h2 using 1; ring
        have hlim := hderiv.tendsto_slope_zero_right
        rw [Metric.tendsto_nhds] at hlim
        have hev := hlim (2 * ρ ^ 2 - 1) (by linarith)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨r, hr_pos, hr⟩ := hev
        refine ⟨min r (1 / 2), ⟨lt_min hr_pos (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, ?_⟩
        intro x hx
        have hrx : dist x 0 < r := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
          exact lt_of_lt_of_le hx.2 (min_le_left _ _)
        have hslope := hr hrx hx.1
        simp only [Real.dist_eq, smul_eq_mul, zero_add, hF0, sub_zero] at hslope
        have hlt := (abs_lt.mp hslope).1
        have hpos : 0 < x⁻¹ * F x := by linarith
        exact (mul_pos_iff_of_pos_left (inv_pos.mpr hx.1)).mp hpos
      obtain ⟨δ, hδmem, hFpos⟩ := hF_pos
      let G : ℝ → ℝ := fun x => 2 * (1 - binaryEntropy ((1 - ρ * x) / 2)) - (1 - binaryEntropy ((1 - x) / 2))
      have hG0 : G 0 = 0 := by dsimp only [G]; simp only [mul_zero, sub_zero, binaryEntropy_half]; ring
      have hG_strict : StrictMonoOn G (Set.Icc 0 (δ / 2)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2)) ?_ ?_
        · refine (continuousOn_const.mul (continuousOn_const.sub (continuousOn_binaryEntropy.comp ?_ ?_))).sub
            (continuousOn_const.sub (continuousOn_binaryEntropy.comp ?_ ?_))
          · fun_prop
          · intro x hx; have hx0 : 0 ≤ x := hx.1; have hx1 : x ≤ δ / 2 := hx.2
            exact ⟨by nlinarith [hδmem.2], by nlinarith [hδmem.2]⟩
          · fun_prop
          · intro x hx; exact ⟨by linarith [hx.2, hδmem.2], by linarith [hx.1]⟩
        · intro x hx; rw [interior_Icc] at hx
          have hx1 : x < 1 := by linarith [hx.2, hδmem.2]
          rw [(hasDerivAt_sdpi_diff hρ0 hρ1 hx.1 hx1).deriv]
          exact div_pos (hFpos x ⟨hx.1, by linarith [hδmem.1, hx.2]⟩)
            (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
      have hGpos : 0 < G (δ / 2) := by
        rw [← hG0]
        exact hG_strict ⟨le_rfl, by linarith [hδmem.1]⟩ ⟨by linarith [hδmem.1], le_rfl⟩ (by linarith [hδmem.1])
      have hθ_mem : (1 - δ / 2) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hδmem.2], by linarith [hδmem.1]⟩
      have hpsi_gt : 2 * binaryEntropy p - 1 < psi p ((1 - δ / 2) / 2) := by
        have := hpsi_diff (δ / 2) ⟨by linarith [hδmem.1], by linarith [hδmem.2]⟩
        linarith
      have hDelta_gt : 2 * binaryEntropy p - 1 < Delta p :=
        lt_of_lt_of_le hpsi_gt (psi_le_delta hp0' hp1' hθ_mem.1 hθ_mem.2)
      linarith

end InfoTheory.PaperProofs.ObliviousTransferCapacityBsc
