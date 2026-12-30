import InfoTheory.Bridge.CoverThomas
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.Duality
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.LikelihoodSplit
import Mathlib.Tactic

/-!
# Alternating Protocol Trees, Envelopes, Exact Convex Duality (Prop. 1), and Eq. (9)

Formalizes:
- The unnormalized residual entropy `B(s)`, Bayes distortion losses `L₁(s), L₂(s)`,
  and terminal reward `F_λ(s)` on `S = Δ_k × Δ_ℓ` (Eqs. (4)–(6)).
- Finite alternating auxiliary protocol trees `AltTree X Y q turn`, their leaf joint
  distributions, expected distortions, and sum-rate `r(π)` (Eq. (3)).
- Convexity of `q`-round protocol costs (zero extra rounds) and the two-round full-reveal
  point `(C_P, 0, 0)`, completing **Proposition 1** (Exact Convex Duality).
- Partial upper concave envelopes `concA`, `concB`, alternating sequences `G_alt`, `H_alt`,
  `H_alt_tilde`, and the least separately concave majorant `sconc`, proving **Eq. (9)**
  (`Φ_i^{(q)}(λ) = C_P - K · G_{λ,i}^{(q)}(s₀)` and `Φ^*(λ) = C_P - K · G_λ(s₀)`).
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open Finset InfoTheory InfoTheory.Bridge Set

section LikelihoodFunctions

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Total unnormalized mass `Z(s) = ∑_{x, y} u_s(x, y)`. -/
noncomputable def totalMass (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y) : ℝ :=
  ∑ x : X, ∑ y : Y, likelihoodTable P a b x y

/-- Unnormalized row marginal `r_x(s) = ∑_y u_s(x, y)`. -/
noncomputable def rowMass (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y) (x : X) : ℝ :=
  ∑ y : Y, likelihoodTable P a b x y

/-- Unnormalized column marginal `c_y(s) = ∑_x u_s(x, y)`. -/
noncomputable def colMass (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y) (y : Y) : ℝ :=
  ∑ x : X, likelihoodTable P a b x y

lemma likelihoodTable_nonneg (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y)
    (x : X) (y : Y) : 0 ≤ likelihoodTable P a b x y :=
  mul_nonneg (mul_nonneg (P.nonneg (x, y)) (a.nonneg x)) (b.nonneg y)

lemma rowMass_nonneg (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y) (x : X) :
    0 ≤ rowMass P a b x :=
  sum_nonneg fun y _ => likelihoodTable_nonneg P a b x y

lemma colMass_nonneg (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y) (y : Y) :
    0 ≤ colMass P a b y :=
  sum_nonneg fun x _ => likelihoodTable_nonneg P a b x y

lemma totalMass_nonneg (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y) :
    0 ≤ totalMass P a b :=
  sum_nonneg fun x _ => rowMass_nonneg P a b x

lemma sum_rowMass (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y) :
    ∑ x : X, rowMass P a b x = totalMass P a b := rfl

lemma sum_colMass (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y) :
    ∑ y : Y, colMass P a b y = totalMass P a b := by
  unfold colMass totalMass
  exact sum_comm

lemma totalMass_le_one (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y) :
    totalMass P a b ≤ 1 := by
  have ha : ∀ x, a.pmf x ≤ 1 := fun x => by
    rw [← a.sum_one]; exact single_le_sum (fun z _ => a.nonneg z) (mem_univ x)
  have hb : ∀ y, b.pmf y ≤ 1 := fun y => by
    rw [← b.sum_one]; exact single_le_sum (fun z _ => b.nonneg z) (mem_univ y)
  calc totalMass P a b
      = ∑ z : X × Y, P.pmf z * (a.pmf z.1 * b.pmf z.2) := by
        rw [Fintype.sum_prod_type]; unfold totalMass likelihoodTable
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ ≤ ∑ z : X × Y, P.pmf z * 1 := by
        refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg z)
        simpa using mul_le_mul (ha z.1) (hb z.2) (b.nonneg z.2) zero_le_one
    _ = 1 := by simp [P.sum_one]

/-- Unnormalized residual entropy reward `B(s)` (Eq. (4)). -/
noncomputable def residualEntropy (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y) : ℝ :=
  2 * (∑ x : X, ∑ y : Y, negPLogP (likelihoodTable P a b x y))
    - (∑ y : Y, negPLogP (colMass P a b y))
    - (∑ x : X, negPLogP (rowMass P a b x))

/-- Cut-set entropy constant `C_P = H(X | Y) + H(Y | X)`. -/
noncomputable def cutSetConstant (P : ProbDist (X × Y)) : ℝ :=
  condEntropy P + condEntropy (P.map Prod.swap)

lemma cutSetConstant_nonneg (P : ProbDist (X × Y)) : 0 ≤ cutSetConstant P :=
  add_nonneg (condEntropy_nonneg P) (condEntropy_nonneg (P.map Prod.swap))

lemma negPLogP_div_pos {u Z : ℝ} (hu : 0 ≤ u) (hZ : 0 < Z) :
    Z * negPLogP (u / Z) = negPLogP u + u * log2 Z := by
  by_cases hu0 : u ≤ 0
  · have hEq : u = 0 := le_antisymm hu0 hu
    subst hEq
    simp [negPLogP]
  · have hpos : 0 < u := lt_of_not_ge hu0
    have hdiv : 0 < u / Z := div_pos hpos hZ
    unfold negPLogP
    rw [if_neg (not_le.mpr hdiv), if_neg (not_le.mpr hpos), log2_div_pos hpos hZ]
    field_simp [hZ.ne']
    ring

/-- Normalized conditional distribution `u_s / Z(s)` when `Z(s) > 0`. -/
noncomputable def normalizedTable (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y)
    (hZ : 0 < totalMass P a b) : ProbDist (X × Y) where
  pmf := fun z => likelihoodTable P a b z.1 z.2 / totalMass P a b
  nonneg := fun z => div_nonneg (likelihoodTable_nonneg P a b z.1 z.2) hZ.le
  sum_one := by
    rw [← sum_div, Fintype.sum_prod_type]
    exact div_self hZ.ne'

lemma residualEntropy_eq_Z_mul_cutSet (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y)
    (hZ : 0 < totalMass P a b) :
    residualEntropy P a b = totalMass P a b * cutSetConstant (normalizedTable P a b hZ) := by
  set Z := totalMass P a b
  set Q := normalizedTable P a b hZ
  have hfst : ∀ x, Q.fst.pmf x = rowMass P a b x / Z := fun x => by
    change (∑ y : Y, likelihoodTable P a b x y / Z) = (∑ y : Y, likelihoodTable P a b x y) / Z
    rw [← sum_div]
  have hsnd : ∀ y, Q.snd.pmf y = colMass P a b y / Z := fun y => by
    change (∑ x : X, likelihoodTable P a b x y / Z) = (∑ x : X, likelihoodTable P a b x y) / Z
    rw [← sum_div]
  have hQ : Z * shannonEntropy Q =
      (∑ x : X, ∑ y : Y, negPLogP (likelihoodTable P a b x y)) + Z * log2 Z := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type, mul_sum]
    simp_rw [mul_sum]
    have hpt : ∀ x y, Z * negPLogP (Q.pmf (x, y)) =
        negPLogP (likelihoodTable P a b x y) + likelihoodTable P a b x y * log2 Z :=
      fun x y => negPLogP_div_pos (likelihoodTable_nonneg P a b x y) hZ
    simp_rw [hpt, sum_add_distrib, ← sum_mul]
    rfl
  have hQfst : Z * shannonEntropy Q.fst =
      (∑ x : X, negPLogP (rowMass P a b x)) + Z * log2 Z := by
    unfold shannonEntropy
    rw [mul_sum]
    have hpt : ∀ x, Z * negPLogP (Q.fst.pmf x) =
        negPLogP (rowMass P a b x) + rowMass P a b x * log2 Z := fun x => by
      rw [hfst x]; exact negPLogP_div_pos (rowMass_nonneg P a b x) hZ
    simp_rw [hpt, sum_add_distrib, ← sum_mul]
    rw [sum_rowMass]
  have hQsnd : Z * shannonEntropy Q.snd =
      (∑ y : Y, negPLogP (colMass P a b y)) + Z * log2 Z := by
    unfold shannonEntropy
    rw [mul_sum]
    have hpt : ∀ y, Z * negPLogP (Q.snd.pmf y) =
        negPLogP (colMass P a b y) + colMass P a b y * log2 Z := fun y => by
      rw [hsnd y]; exact negPLogP_div_pos (colMass_nonneg P a b y) hZ
    simp_rw [hpt, sum_add_distrib, ← sum_mul]
    rw [sum_colMass]
  have hcut : cutSetConstant Q = 2 * shannonEntropy Q - shannonEntropy Q.snd - shannonEntropy Q.fst := by
    unfold cutSetConstant condEntropy
    rw [shannonEntropy_swap, snd_map_swap]
    ring
  rw [hcut]
  unfold residualEntropy
  linarith

lemma residualEntropy_eq_zero_of_totalMass_zero (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y)
    (hZ : totalMass P a b = 0) : residualEntropy P a b = 0 := by
  have hu : ∀ x y, likelihoodTable P a b x y = 0 := fun x y => by
    have hle : likelihoodTable P a b x y ≤ totalMass P a b := by
      calc likelihoodTable P a b x y
          ≤ rowMass P a b x :=
            single_le_sum (fun y' _ => likelihoodTable_nonneg P a b x y') (mem_univ y)
        _ ≤ totalMass P a b :=
            single_le_sum (fun x' _ => rowMass_nonneg P a b x') (mem_univ x)
    linarith [likelihoodTable_nonneg P a b x y]
  have hr : ∀ x, rowMass P a b x = 0 := fun x => by
    unfold rowMass; simp [hu]
  have hc : ∀ y, colMass P a b y = 0 := fun y => by
    unfold colMass; simp [hu]
  unfold residualEntropy
  simp [hu, hr, hc, negPLogP_zero]

lemma residualEntropy_nonneg (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y) :
    0 ≤ residualEntropy P a b := by
  rcases eq_or_lt_of_le (totalMass_nonneg P a b) with hZ | hZ
  · rw [residualEntropy_eq_zero_of_totalMass_zero P a b hZ.symm]
  · rw [residualEntropy_eq_Z_mul_cutSet P a b hZ]
    exact mul_nonneg hZ.le (cutSetConstant_nonneg _)

lemma residualEntropy_le_Z_mul_log2_card [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y) :
    residualEntropy P a b ≤ totalMass P a b * log2 (Fintype.card X * Fintype.card Y : ℝ) := by
  rcases eq_or_lt_of_le (totalMass_nonneg P a b) with hZ | hZ
  · rw [residualEntropy_eq_zero_of_totalMass_zero P a b hZ.symm, ← hZ, zero_mul]
  · rw [residualEntropy_eq_Z_mul_cutSet P a b hZ]
    refine mul_le_mul_of_nonneg_left ?_ hZ.le
    have h1 : condEntropy (normalizedTable P a b hZ) ≤ log2 (Fintype.card X : ℝ) :=
      condEntropy_le_log2_card _
    have h2 : condEntropy ((normalizedTable P a b hZ).map Prod.swap) ≤ log2 (Fintype.card Y : ℝ) :=
      condEntropy_le_log2_card _
    have hX : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hY : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    unfold cutSetConstant
    rw [log2_mul_pos hX hY]
    linarith

/-- Unnormalized leaf distortion for fixed deterministic reconstruction `φ₁ : Y → X`. -/
noncomputable def leafLoss1 (P : ProbDist (X × Y)) (d₁ : X → X → ℝ)
    (a : ProbDist X) (b : ProbDist Y) (φ₁ : Y → X) : ℝ :=
  ∑ x : X, ∑ y : Y, likelihoodTable P a b x y * d₁ x (φ₁ y)

/-- Unnormalized leaf distortion for fixed deterministic reconstruction `φ₂ : X → Y`. -/
noncomputable def leafLoss2 (P : ProbDist (X × Y)) (d₂ : Y → Y → ℝ)
    (a : ProbDist X) (b : ProbDist Y) (φ₂ : X → Y) : ℝ :=
  ∑ x : X, ∑ y : Y, likelihoodTable P a b x y * d₂ y (φ₂ x)

/-- Bayes-optimal unnormalized distortion loss `L₁(s)` (Eq. (5)). -/
noncomputable def bayesLoss1 [Nonempty X] (P : ProbDist (X × Y)) (d₁ : X → X → ℝ)
    (a : ProbDist X) (b : ProbDist Y) : ℝ :=
  ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty
    (fun xhat : X => ∑ x : X, likelihoodTable P a b x y * d₁ x xhat)

/-- Bayes-optimal unnormalized distortion loss `L₂(s)` (Eq. (5)). -/
noncomputable def bayesLoss2 [Nonempty Y] (P : ProbDist (X × Y)) (d₂ : Y → Y → ℝ)
    (a : ProbDist X) (b : ProbDist Y) : ℝ :=
  ∑ x : X, Finset.univ.inf' Finset.univ_nonempty
    (fun yhat : Y => ∑ y : Y, likelihoodTable P a b x y * d₂ y yhat)

lemma bayesLoss1_le_leafLoss1 [Nonempty X] (P : ProbDist (X × Y)) (d₁ : X → X → ℝ)
    (a : ProbDist X) (b : ProbDist Y) (φ₁ : Y → X) :
    bayesLoss1 P d₁ a b ≤ leafLoss1 P d₁ a b φ₁ := by
  unfold bayesLoss1 leafLoss1
  rw [sum_comm]
  exact sum_le_sum fun y _ => inf'_le _ (mem_univ (φ₁ y))

lemma exists_bayesOptimal_dec1 [Nonempty X] (P : ProbDist (X × Y)) (d₁ : X → X → ℝ)
    (a : ProbDist X) (b : ProbDist Y) :
    ∃ φ₁ : Y → X, leafLoss1 P d₁ a b φ₁ = bayesLoss1 P d₁ a b := by
  have h : ∀ y : Y, ∃ xhat : X,
      (∑ x : X, likelihoodTable P a b x y * d₁ x xhat) =
        Finset.univ.inf' Finset.univ_nonempty
          (fun xh : X => ∑ x : X, likelihoodTable P a b x y * d₁ x xh) := by
    intro y
    obtain ⟨xhat, _, hx⟩ := exists_mem_eq_inf' Finset.univ_nonempty
      (fun xh : X => ∑ x : X, likelihoodTable P a b x y * d₁ x xh)
    exact ⟨xhat, hx.symm⟩
  choose φ₁ hφ₁ using h
  refine ⟨φ₁, ?_⟩
  unfold leafLoss1 bayesLoss1
  rw [sum_comm]
  exact sum_congr rfl fun y _ => hφ₁ y

lemma bayesLoss2_le_leafLoss2 [Nonempty Y] (P : ProbDist (X × Y)) (d₂ : Y → Y → ℝ)
    (a : ProbDist X) (b : ProbDist Y) (φ₂ : X → Y) :
    bayesLoss2 P d₂ a b ≤ leafLoss2 P d₂ a b φ₂ := by
  unfold bayesLoss2 leafLoss2
  exact sum_le_sum fun x _ => inf'_le _ (mem_univ (φ₂ x))

lemma exists_bayesOptimal_dec2 [Nonempty Y] (P : ProbDist (X × Y)) (d₂ : Y → Y → ℝ)
    (a : ProbDist X) (b : ProbDist Y) :
    ∃ φ₂ : X → Y, leafLoss2 P d₂ a b φ₂ = bayesLoss2 P d₂ a b := by
  have h : ∀ x : X, ∃ yhat : Y,
      (∑ y : Y, likelihoodTable P a b x y * d₂ y yhat) =
        Finset.univ.inf' Finset.univ_nonempty
          (fun yh : Y => ∑ y : Y, likelihoodTable P a b x y * d₂ y yh) := by
    intro x
    obtain ⟨yhat, _, hy⟩ := exists_mem_eq_inf' Finset.univ_nonempty
      (fun yh : Y => ∑ y : Y, likelihoodTable P a b x y * d₂ y yh)
    exact ⟨yhat, hy.symm⟩
  choose φ₂ hφ₂ using h
  refine ⟨φ₂, ?_⟩
  unfold leafLoss2 bayesLoss2
  exact sum_congr rfl fun x _ => hφ₂ x

lemma bayesLoss1_nonneg [Nonempty X] (P : ProbDist (X × Y)) (d₁ : X → X → ℝ)
    (hd₁ : ∀ x x', 0 ≤ d₁ x x') (a : ProbDist X) (b : ProbDist Y) :
    0 ≤ bayesLoss1 P d₁ a b := by
  unfold bayesLoss1
  exact sum_nonneg fun y _ => le_inf' _ _ fun xhat _ =>
    sum_nonneg fun x _ => mul_nonneg (likelihoodTable_nonneg P a b x y) (hd₁ x xhat)

lemma bayesLoss2_nonneg [Nonempty Y] (P : ProbDist (X × Y)) (d₂ : Y → Y → ℝ)
    (hd₂ : ∀ y y', 0 ≤ d₂ y y') (a : ProbDist X) (b : ProbDist Y) :
    0 ≤ bayesLoss2 P d₂ a b := by
  unfold bayesLoss2
  exact sum_nonneg fun x _ => le_inf' _ _ fun yhat _ =>
    sum_nonneg fun y _ => mul_nonneg (likelihoodTable_nonneg P a b x y) (hd₂ y yhat)

/-- Unnormalized terminal reward `F_λ(s) = B(s) - λ₁ L₁(s) - λ₂ L₂(s)` (Eq. (6)). -/
noncomputable def terminalReward [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) (lam : ℝ × ℝ)
    (a : ProbDist X) (b : ProbDist Y) : ℝ :=
  residualEntropy P a b - lam.1 * bayesLoss1 P d₁ a b - lam.2 * bayesLoss2 P d₂ a b

lemma terminalReward_le_log2_card [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hd₁ : ∀ x x', 0 ≤ d₁ x x') (hd₂ : ∀ y y', 0 ≤ d₂ y y')
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam) (a : ProbDist X) (b : ProbDist Y) :
    terminalReward P d₁ d₂ lam a b ≤ log2 (Fintype.card X * Fintype.card Y : ℝ) := by
  unfold terminalReward
  have hB := residualEntropy_le_Z_mul_log2_card P a b
  have hZ := totalMass_le_one P a b
  have hK : 1 ≤ (Fintype.card X * Fintype.card Y : ℝ) := by
    have h1 : 1 ≤ Fintype.card X := Fintype.card_pos
    have h2 : 1 ≤ Fintype.card Y := Fintype.card_pos
    exact_mod_cast Nat.mul_pos h1 h2
  have hlog : 0 ≤ log2 (Fintype.card X * Fintype.card Y : ℝ) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg hK) (Real.log_pos (by norm_num)).le
  have hB' : residualEntropy P a b ≤ log2 (Fintype.card X * Fintype.card Y : ℝ) := by
    nlinarith
  have hL1 := mul_nonneg hlam.1 (bayesLoss1_nonneg P d₁ hd₁ a b)
  have hL2 := mul_nonneg hlam.2 (bayesLoss2_nonneg P d₂ hd₂ a b)
  linarith

end LikelihoodFunctions

/-! ### Partial Upper Concave Envelopes and Separately Concave Hull -/

section Envelopes

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Partial upper concave envelope in the first simplex factor `a ∈ Δ_k`. -/
noncomputable def concA (f : ProbDist X → ProbDist Y → ℝ)
    (a : ProbDist X) (b : ProbDist Y) : ℝ :=
  sSup { r : ℝ | ∃ (m : ℕ) (v : ProbDist (Fin (m + 1))) (child : Fin (m + 1) → ProbDist X),
    (∀ x, ∑ j, v.pmf j * (child j).pmf x = a.pmf x) ∧
    r = ∑ j, v.pmf j * f (child j) b }

/-- Partial upper concave envelope in the second simplex factor `b ∈ Δ_ℓ`. -/
noncomputable def concB (f : ProbDist X → ProbDist Y → ℝ)
    (a : ProbDist X) (b : ProbDist Y) : ℝ :=
  sSup { r : ℝ | ∃ (m : ℕ) (v : ProbDist (Fin (m + 1))) (child : Fin (m + 1) → ProbDist Y),
    (∀ y, ∑ j, v.pmf j * (child j).pmf y = b.pmf y) ∧
    r = ∑ j, v.pmf j * f a (child j) }

def IsConcaveA (f : ProbDist X → ProbDist Y → ℝ) : Prop :=
  ∀ (a : ProbDist X) (b : ProbDist Y) (m : ℕ) (v : ProbDist (Fin (m + 1)))
    (child : Fin (m + 1) → ProbDist X),
    (∀ x, ∑ j, v.pmf j * (child j).pmf x = a.pmf x) →
    ∑ j, v.pmf j * f (child j) b ≤ f a b

def IsConcaveB (f : ProbDist X → ProbDist Y → ℝ) : Prop :=
  ∀ (a : ProbDist X) (b : ProbDist Y) (m : ℕ) (v : ProbDist (Fin (m + 1)))
    (child : Fin (m + 1) → ProbDist Y),
    (∀ y, ∑ j, v.pmf j * (child j).pmf y = b.pmf y) →
    ∑ j, v.pmf j * f a (child j) ≤ f a b

def IsSepConcave (f : ProbDist X → ProbDist Y → ℝ) : Prop :=
  IsConcaveA f ∧ IsConcaveB f

/-- Pointwise least separately concave majorant `sconc(f)`. -/
noncomputable def sconc (f : ProbDist X → ProbDist Y → ℝ)
    (a : ProbDist X) (b : ProbDist Y) : ℝ :=
  sInf { r : ℝ | ∃ g : ProbDist X → ProbDist Y → ℝ,
    IsSepConcave g ∧ (∀ a' b', f a' b' ≤ g a' b') ∧ r = g a b }

lemma concA_set_nonempty (f : ProbDist X → ProbDist Y → ℝ) (a : ProbDist X) (b : ProbDist Y) :
    { r : ℝ | ∃ (m : ℕ) (v : ProbDist (Fin (m + 1))) (child : Fin (m + 1) → ProbDist X),
      (∀ x, ∑ j, v.pmf j * (child j).pmf x = a.pmf x) ∧
      r = ∑ j, v.pmf j * f (child j) b }.Nonempty := by
  refine ⟨f a b, 0, ProbDist.uniform, fun _ => a, ?_, ?_⟩
  · intro x; simp [ProbDist.uniform]
  · simp [ProbDist.uniform]

lemma concB_set_nonempty (f : ProbDist X → ProbDist Y → ℝ) (a : ProbDist X) (b : ProbDist Y) :
    { r : ℝ | ∃ (m : ℕ) (v : ProbDist (Fin (m + 1))) (child : Fin (m + 1) → ProbDist Y),
      (∀ y, ∑ j, v.pmf j * (child j).pmf y = b.pmf y) ∧
      r = ∑ j, v.pmf j * f a (child j) }.Nonempty := by
  refine ⟨f a b, 0, ProbDist.uniform, fun _ => b, ?_, ?_⟩
  · intro y; simp [ProbDist.uniform]
  · simp [ProbDist.uniform]

lemma concA_set_bddAbove {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M)
    (a : ProbDist X) (b : ProbDist Y) :
    BddAbove { r : ℝ | ∃ (m : ℕ) (v : ProbDist (Fin (m + 1))) (child : Fin (m + 1) → ProbDist X),
      (∀ x, ∑ j, v.pmf j * (child j).pmf x = a.pmf x) ∧
      r = ∑ j, v.pmf j * f (child j) b } := by
  refine ⟨M, ?_⟩
  rintro _ ⟨m, v, child, _, rfl⟩
  calc ∑ j, v.pmf j * f (child j) b
      ≤ ∑ j, v.pmf j * M := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM _ _) (v.nonneg j)
    _ = M := by rw [← sum_mul, v.sum_one, one_mul]

lemma concB_set_bddAbove {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M)
    (a : ProbDist X) (b : ProbDist Y) :
    BddAbove { r : ℝ | ∃ (m : ℕ) (v : ProbDist (Fin (m + 1))) (child : Fin (m + 1) → ProbDist Y),
      (∀ y, ∑ j, v.pmf j * (child j).pmf y = b.pmf y) ∧
      r = ∑ j, v.pmf j * f a (child j) } := by
  refine ⟨M, ?_⟩
  rintro _ ⟨m, v, child, _, rfl⟩
  calc ∑ j, v.pmf j * f a (child j)
      ≤ ∑ j, v.pmf j * M := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM _ _) (v.nonneg j)
    _ = M := by rw [← sum_mul, v.sum_one, one_mul]

lemma le_concA {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M)
    (a : ProbDist X) (b : ProbDist Y) : f a b ≤ concA f a b := by
  apply le_csSup (concA_set_bddAbove hM a b)
  exact ⟨0, ProbDist.uniform, fun _ => a, fun x => by simp [ProbDist.uniform], by simp [ProbDist.uniform]⟩

lemma le_concB {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M)
    (a : ProbDist X) (b : ProbDist Y) : f a b ≤ concB f a b := by
  apply le_csSup (concB_set_bddAbove hM a b)
  exact ⟨0, ProbDist.uniform, fun _ => b, fun y => by simp [ProbDist.uniform], by simp [ProbDist.uniform]⟩

lemma concA_le_const {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M)
    (a : ProbDist X) (b : ProbDist Y) : concA f a b ≤ M :=
  csSup_le (concA_set_nonempty f a b) (concA_set_bddAbove hM a b).choose_spec |> fun _ => by
    apply csSup_le (concA_set_nonempty f a b)
    rintro _ ⟨m, v, child, _, rfl⟩
    calc ∑ j, v.pmf j * f (child j) b
        ≤ ∑ j, v.pmf j * M := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM _ _) (v.nonneg j)
      _ = M := by rw [← sum_mul, v.sum_one, one_mul]

lemma concB_le_const {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M)
    (a : ProbDist X) (b : ProbDist Y) : concB f a b ≤ M := by
  apply csSup_le (concB_set_nonempty f a b)
  rintro _ ⟨m, v, child, _, rfl⟩
  calc ∑ j, v.pmf j * f a (child j)
      ≤ ∑ j, v.pmf j * M := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM _ _) (v.nonneg j)
    _ = M := by rw [← sum_mul, v.sum_one, one_mul]

lemma concA_mono {f g : ProbDist X → ProbDist Y → ℝ} {M : ℝ}
    (hfg : ∀ a b, f a b ≤ g a b) (hM : ∀ a b, g a b ≤ M)
    (a : ProbDist X) (b : ProbDist Y) : concA f a b ≤ concA g a b := by
  apply csSup_le (concA_set_nonempty f a b)
  rintro _ ⟨m, v, child, hbary, rfl⟩
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfg _ _) (v.nonneg j)).trans ?_
  exact le_csSup (concA_set_bddAbove hM a b) ⟨m, v, child, hbary, rfl⟩

lemma concB_mono {f g : ProbDist X → ProbDist Y → ℝ} {M : ℝ}
    (hfg : ∀ a b, f a b ≤ g a b) (hM : ∀ a b, g a b ≤ M)
    (a : ProbDist X) (b : ProbDist Y) : concB f a b ≤ concB g a b := by
  apply csSup_le (concB_set_nonempty f a b)
  rintro _ ⟨m, v, child, hbary, rfl⟩
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfg _ _) (v.nonneg j)).trans ?_
  exact le_csSup (concB_set_bddAbove hM a b) ⟨m, v, child, hbary, rfl⟩

lemma concA_le_of_isConcaveA {f g : ProbDist X → ProbDist Y → ℝ}
    (hg : IsConcaveA g) (hfg : ∀ a b, f a b ≤ g a b) (a : ProbDist X) (b : ProbDist Y) :
    concA f a b ≤ g a b := by
  apply csSup_le (concA_set_nonempty f a b)
  rintro _ ⟨m, v, child, hbary, rfl⟩
  exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfg _ _) (v.nonneg j)).trans
    (hg a b m v child hbary)

lemma concB_le_of_isConcaveB {f g : ProbDist X → ProbDist Y → ℝ}
    (hg : IsConcaveB g) (hfg : ∀ a b, f a b ≤ g a b) (a : ProbDist X) (b : ProbDist Y) :
    concB f a b ≤ g a b := by
  apply csSup_le (concB_set_nonempty f a b)
  rintro _ ⟨m, v, child, hbary, rfl⟩
  exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfg _ _) (v.nonneg j)).trans
    (hg a b m v child hbary)

/-- `concA f` is concave in `a` whenever `f` is bounded above. -/
lemma isConcaveA_concA {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M) :
    IsConcaveA (concA f) := by
  intro a b m v child hbary
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hex : ∀ j : Fin (m + 1),
      ∃ (mj : ℕ) (vj : ProbDist (Fin (mj + 1))) (cj : Fin (mj + 1) → ProbDist X),
        (∀ x, ∑ i, vj.pmf i * (cj i).pmf x = (child j).pmf x) ∧
        concA f (child j) b - ε < ∑ i, vj.pmf i * f (cj i) b := by
    intro j
    obtain ⟨r, ⟨mj, vj, cj, hb, rfl⟩, hr⟩ :=
      exists_lt_of_lt_csSup (concA_set_nonempty f (child j) b) (sub_lt_self _ hε)
    exact ⟨mj, vj, cj, hb, hr⟩
  choose mj vj cj hbj hlt using hex
  -- Flatten the sigma type `Σ j : Fin (m + 1), Fin (mj j + 1)` into `Fin (N + 1)`
  let σ := Σ j : Fin (m + 1), Fin (mj j + 1)
  have hcard : 0 < Fintype.card σ := by
    have : Nonempty σ := ⟨⟨0, 0⟩⟩
    exact Fintype.card_pos
  let N := Fintype.card σ - 1
  have hN : N + 1 = Fintype.card σ := Nat.sub_add_cancel hcard
  let e' : Fin (N + 1) ≃ σ := (finCongr hN).trans (Fintype.equivFin σ).symm
  let w : ProbDist (Fin (N + 1)) :=
    { pmf := fun k => v.pmf (e' k).1 * (vj (e' k).1).pmf (e' k).2
      nonneg := fun k => mul_nonneg (v.nonneg _) ((vj _).nonneg _)
      sum_one := by
        rw [Equiv.sum_comp e' (fun p : σ => v.pmf p.1 * (vj p.1).pmf p.2)]
        rw [Fintype.sum_sigma]
        have hs : ∀ j, ∑ i, v.pmf j * (vj j).pmf i = v.pmf j := fun j => by
          rw [← mul_sum, (vj j).sum_one, mul_one]
        simp_rw [hs]
        exact v.sum_one }
  let c : Fin (N + 1) → ProbDist X := fun k => cj (e' k).1 (e' k).2
  have hbary' : ∀ x, ∑ k, w.pmf k * (c k).pmf x = a.pmf x := fun x => by
    change ∑ k : Fin (N + 1), (v.pmf (e' k).1 * (vj (e' k).1).pmf (e' k).2) * (cj (e' k).1 (e' k).2).pmf x = a.pmf x
    rw [Equiv.sum_comp e' (fun p : σ => (v.pmf p.1 * (vj p.1).pmf p.2) * (cj p.1 p.2).pmf x)]
    rw [Fintype.sum_sigma]
    simp_rw [mul_assoc, ← mul_sum, hbj, hbary]
  have hval : ∑ k, w.pmf k * f (c k) b ≤ concA f a b :=
    le_csSup (concA_set_bddAbove hM a b) ⟨N, w, c, hbary', rfl⟩
  have hsum_eq : ∑ k, w.pmf k * f (c k) b = ∑ j, v.pmf j * ∑ i, (vj j).pmf i * f (cj j i) b := by
    change ∑ k : Fin (N + 1), (v.pmf (e' k).1 * (vj (e' k).1).pmf (e' k).2) * f (cj (e' k).1 (e' k).2) b = _
    rw [Equiv.sum_comp e' (fun p : σ => (v.pmf p.1 * (vj p.1).pmf p.2) * f (cj p.1 p.2) b)]
    rw [Fintype.sum_sigma]
    simp_rw [mul_assoc, ← mul_sum]
  have h1 : ∑ j, v.pmf j * (concA f (child j) b - ε) ≤ ∑ j, v.pmf j * ∑ i, (vj j).pmf i * f (cj j i) b :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hlt j).le (v.nonneg j)
  have h2 : ∑ j, v.pmf j * (concA f (child j) b - ε) = (∑ j, v.pmf j * concA f (child j) b) - ε := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, v.sum_one, one_mul]
  linarith

/-- `concB f` is concave in `b` whenever `f` is bounded above. -/
lemma isConcaveB_concB {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M) :
    IsConcaveB (concB f) := by
  intro a b m v child hbary
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hex : ∀ j : Fin (m + 1),
      ∃ (mj : ℕ) (vj : ProbDist (Fin (mj + 1))) (cj : Fin (mj + 1) → ProbDist Y),
        (∀ y, ∑ i, vj.pmf i * (cj i).pmf y = (child j).pmf y) ∧
        concB f a (child j) - ε < ∑ i, vj.pmf i * f a (cj i) := by
    intro j
    obtain ⟨r, ⟨mj, vj, cj, hb, rfl⟩, hr⟩ :=
      exists_lt_of_lt_csSup (concB_set_nonempty f a (child j)) (sub_lt_self _ hε)
    exact ⟨mj, vj, cj, hb, hr⟩
  choose mj vj cj hbj hlt using hex
  let σ := Σ j : Fin (m + 1), Fin (mj j + 1)
  have hcard : 0 < Fintype.card σ := by
    have : Nonempty σ := ⟨⟨0, 0⟩⟩
    exact Fintype.card_pos
  let N := Fintype.card σ - 1
  have hN : N + 1 = Fintype.card σ := Nat.sub_add_cancel hcard
  let e' : Fin (N + 1) ≃ σ := (finCongr hN).trans (Fintype.equivFin σ).symm
  let w : ProbDist (Fin (N + 1)) :=
    { pmf := fun k => v.pmf (e' k).1 * (vj (e' k).1).pmf (e' k).2
      nonneg := fun k => mul_nonneg (v.nonneg _) ((vj _).nonneg _)
      sum_one := by
        rw [Equiv.sum_comp e' (fun p : σ => v.pmf p.1 * (vj p.1).pmf p.2)]
        rw [Fintype.sum_sigma]
        have hs : ∀ j, ∑ i, v.pmf j * (vj j).pmf i = v.pmf j := fun j => by
          rw [← mul_sum, (vj j).sum_one, mul_one]
        simp_rw [hs]
        exact v.sum_one }
  let c : Fin (N + 1) → ProbDist Y := fun k => cj (e' k).1 (e' k).2
  have hbary' : ∀ y, ∑ k, w.pmf k * (c k).pmf y = b.pmf y := fun y => by
    change ∑ k : Fin (N + 1), (v.pmf (e' k).1 * (vj (e' k).1).pmf (e' k).2) * (cj (e' k).1 (e' k).2).pmf y = b.pmf y
    rw [Equiv.sum_comp e' (fun p : σ => (v.pmf p.1 * (vj p.1).pmf p.2) * (cj p.1 p.2).pmf y)]
    rw [Fintype.sum_sigma]
    simp_rw [mul_assoc, ← mul_sum, hbj, hbary]
  have hval : ∑ k, w.pmf k * f a (c k) ≤ concB f a b :=
    le_csSup (concB_set_bddAbove hM a b) ⟨N, w, c, hbary', rfl⟩
  have hsum_eq : ∑ k, w.pmf k * f a (c k) = ∑ j, v.pmf j * ∑ i, (vj j).pmf i * f a (cj j i) := by
    change ∑ k : Fin (N + 1), (v.pmf (e' k).1 * (vj (e' k).1).pmf (e' k).2) * f a (cj (e' k).1 (e' k).2) = _
    rw [Equiv.sum_comp e' (fun p : σ => (v.pmf p.1 * (vj p.1).pmf p.2) * f a (cj p.1 p.2))]
    rw [Fintype.sum_sigma]
    simp_rw [mul_assoc, ← mul_sum]
  have h1 : ∑ j, v.pmf j * (concB f a (child j) - ε) ≤ ∑ j, v.pmf j * ∑ i, (vj j).pmf i * f a (cj j i) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hlt j).le (v.nonneg j)
  have h2 : ∑ j, v.pmf j * (concB f a (child j) - ε) = (∑ j, v.pmf j * concB f a (child j)) - ε := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, v.sum_one, one_mul]
  linarith

/-- Alternating envelope family `G^{(q)}_{1}` (`turn = true`) and `G^{(q)}_{2}` (`turn = false`) (Eq. (8)). -/
noncomputable def G_alt (f : ProbDist X → ProbDist Y → ℝ) :
    ℕ → Bool → ProbDist X → ProbDist Y → ℝ
  | 0, _ => f
  | q + 1, true => concA (G_alt f q false)
  | q + 1, false => concB (G_alt f q true)

/-- Bottom-up alternating sequence `H^{(r)}` starting with `concA` (even `r`) then `concB` (odd `r`). -/
noncomputable def H_alt (f : ProbDist X → ProbDist Y → ℝ) :
    ℕ → ProbDist X → ProbDist Y → ℝ
  | 0 => f
  | r + 1 => if r % 2 = 0 then concA (H_alt f r) else concB (H_alt f r)

/-- Symmetric bottom-up alternating sequence `H̃^{(r)}` starting with `concB` (even `r`) then `concA` (odd `r`). -/
noncomputable def H_alt_tilde (f : ProbDist X → ProbDist Y → ℝ) :
    ℕ → ProbDist X → ProbDist Y → ℝ
  | 0 => f
  | r + 1 => if r % 2 = 0 then concB (H_alt_tilde f r) else concA (H_alt_tilde f r)

lemma G_alt_le_const {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M) :
    ∀ (q : ℕ) (turn : Bool) (a : ProbDist X) (b : ProbDist Y), G_alt f q turn a b ≤ M
  | 0, _, a, b => hM a b
  | q + 1, true, a, b => concA_le_const (G_alt_le_const hM q false) a b
  | q + 1, false, a, b => concB_le_const (G_alt_le_const hM q true) a b

lemma H_alt_le_const {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M) :
    ∀ (r : ℕ) (a : ProbDist X) (b : ProbDist Y), H_alt f r a b ≤ M
  | 0, a, b => hM a b
  | r + 1, a, b => by
    unfold H_alt
    split_ifs
    · exact concA_le_const (H_alt_le_const hM r) a b
    · exact concB_le_const (H_alt_le_const hM r) a b

lemma H_alt_tilde_le_const {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M) :
    ∀ (r : ℕ) (a : ProbDist X) (b : ProbDist Y), H_alt_tilde f r a b ≤ M
  | 0, a, b => hM a b
  | r + 1, a, b => by
    unfold H_alt_tilde
    split_ifs
    · exact concB_le_const (H_alt_tilde_le_const hM r) a b
    · exact concA_le_const (H_alt_tilde_le_const hM r) a b

lemma H_alt_mono_step {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M)
    (r : ℕ) (a : ProbDist X) (b : ProbDist Y) :
    H_alt f r a b ≤ H_alt f (r + 1) a b := by
  simp only [H_alt]
  split_ifs
  · exact le_concA (H_alt_le_const hM r) a b
  · exact le_concB (H_alt_le_const hM r) a b

lemma H_alt_mono {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (a : ProbDist X) (b : ProbDist Y) :
    H_alt f r₁ a b ≤ H_alt f r₂ a b := by
  induction hr with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (H_alt_mono_step hM _ a b)

lemma H_alt_tilde_mono_step {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M)
    (r : ℕ) (a : ProbDist X) (b : ProbDist Y) :
    H_alt_tilde f r a b ≤ H_alt_tilde f (r + 1) a b := by
  simp only [H_alt_tilde]
  split_ifs
  · exact le_concB (H_alt_tilde_le_const hM r) a b
  · exact le_concA (H_alt_tilde_le_const hM r) a b

lemma H_alt_tilde_mono {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (a : ProbDist X) (b : ProbDist Y) :
    H_alt_tilde f r₁ a b ≤ H_alt_tilde f r₂ a b := by
  induction hr with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (H_alt_tilde_mono_step hM _ a b)

lemma H_alt_eq_G_alt (f : ProbDist X → ProbDist Y → ℝ) :
    ∀ r : ℕ, H_alt f r = G_alt f r (decide (r % 2 = 1))
  | 0 => rfl
  | r + 1 => by
    have ih := H_alt_eq_G_alt f r
    by_cases h : r % 2 = 0
    · have h1 : (r + 1) % 2 = 1 := by omega
      have h0 : ¬ (r % 2 = 1) := by omega
      ext a b
      simp [H_alt, h, h1, G_alt, ih, h0]
    · have h1 : ¬ ((r + 1) % 2 = 1) := by omega
      have h0 : r % 2 = 1 := by omega
      ext a b
      simp [H_alt, h, h1, G_alt, ih, h0]

lemma H_alt_tilde_eq_G_alt (f : ProbDist X → ProbDist Y → ℝ) :
    ∀ r : ℕ, H_alt_tilde f r = G_alt f r (decide (r % 2 = 0))
  | 0 => rfl
  | r + 1 => by
    have ih := H_alt_tilde_eq_G_alt f r
    by_cases h : r % 2 = 0
    · have h1 : ¬ ((r + 1) % 2 = 0) := by omega
      ext a b
      simp [H_alt_tilde, h, h1, G_alt, ih]
    · have h1 : (r + 1) % 2 = 0 := by omega
      ext a b
      simp [H_alt_tilde, h, h1, G_alt, ih]

lemma G_alt_le_G_alt_succ {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M) :
    ∀ (q : ℕ) (turn : Bool) (a : ProbDist X) (b : ProbDist Y),
      G_alt f q (!turn) a b ≤ G_alt f (q + 1) turn a b
  | q, true, a, b => le_concA (G_alt_le_const hM q false) a b
  | q, false, a, b => le_concB (G_alt_le_const hM q true) a b

lemma G_alt_mono {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M) :
    ∀ (q : ℕ) (turn : Bool) (a : ProbDist X) (b : ProbDist Y),
      G_alt f q turn a b ≤ G_alt f (q + 1) turn a b
  | 0, true, a, b => le_concA hM a b
  | 0, false, a, b => le_concB hM a b
  | q + 1, true, a, b =>
    concA_mono (G_alt_mono hM q false) (G_alt_le_const hM (q + 1) false) a b
  | q + 1, false, a, b =>
    concB_mono (G_alt_mono hM q true) (G_alt_le_const hM (q + 1) true) a b

/-- `H^{(q-1)} ≤ G^{(q)}_1` for every `q ≥ 1`. -/
lemma H_alt_pred_le_G_alt_true {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M)
    {q : ℕ} (hq : 1 ≤ q) (a : ProbDist X) (b : ProbDist Y) :
    H_alt f (q - 1) a b ≤ G_alt f q true a b := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  change H_alt f r a b ≤ G_alt f (r + 1) true a b
  rw [H_alt_eq_G_alt]
  by_cases h : r % 2 = 1
  · simp only [h, decide_true]
    exact G_alt_mono hM r true a b
  · simp only [h, decide_false]
    exact G_alt_le_G_alt_succ hM r true a b

/-- `H̃^{(q-1)} ≤ G^{(q)}_2` for every `q ≥ 1`. -/
lemma H_alt_tilde_pred_le_G_alt_false {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ}
    (hM : ∀ a b, f a b ≤ M) {q : ℕ} (hq : 1 ≤ q) (a : ProbDist X) (b : ProbDist Y) :
    H_alt_tilde f (q - 1) a b ≤ G_alt f q false a b := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  change H_alt_tilde f r a b ≤ G_alt f (r + 1) false a b
  rw [H_alt_tilde_eq_G_alt]
  by_cases h : r % 2 = 0
  · simp only [h, decide_true]
    exact G_alt_le_G_alt_succ hM r false a b
  · simp only [h, decide_false]
    exact G_alt_mono hM r false a b

lemma H_alt_le_of_isSepConcave {f g : ProbDist X → ProbDist Y → ℝ}
    (hg : IsSepConcave g) (hfg : ∀ a b, f a b ≤ g a b) :
    ∀ (r : ℕ) (a : ProbDist X) (b : ProbDist Y), H_alt f r a b ≤ g a b
  | 0, a, b => hfg a b
  | r + 1, a, b => by
    unfold H_alt
    split_ifs
    · exact concA_le_of_isConcaveA hg.1 (H_alt_le_of_isSepConcave hg hfg r) a b
    · exact concB_le_of_isConcaveB hg.2 (H_alt_le_of_isSepConcave hg hfg r) a b

lemma G_alt_le_of_isSepConcave {f g : ProbDist X → ProbDist Y → ℝ}
    (hg : IsSepConcave g) (hfg : ∀ a b, f a b ≤ g a b) :
    ∀ (q : ℕ) (turn : Bool) (a : ProbDist X) (b : ProbDist Y), G_alt f q turn a b ≤ g a b
  | 0, _, a, b => hfg a b
  | q + 1, true, a, b => concA_le_of_isConcaveA hg.1 (G_alt_le_of_isSepConcave hg hfg q false) a b
  | q + 1, false, a, b => concB_le_of_isConcaveB hg.2 (G_alt_le_of_isSepConcave hg hfg q true) a b

/-- `sconc f` equals the pointwise supremum `⨆ r, H_alt f r` and `⨆ q, G_alt f q turn`. -/
theorem sconc_eq_iSup_H_alt {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M)
    (a : ProbDist X) (b : ProbDist Y) :
    sconc f a b = ⨆ r : ℕ, H_alt f r a b := by
  let g (a' : ProbDist X) (b' : ProbDist Y) : ℝ := ⨆ r : ℕ, H_alt f r a' b'
  have hbdd : ∀ a' b', BddAbove (Set.range fun r : ℕ => H_alt f r a' b') := fun a' b' =>
    ⟨M, by rintro _ ⟨r, rfl⟩; exact H_alt_le_const hM r a' b'⟩
  have hfg : ∀ a' b', f a' b' ≤ g a' b' := fun a' b' =>
    le_ciSup (hbdd a' b') 0
  have hgA : IsConcaveA g := by
    intro a' b' m v child hbary
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hex : ∀ j : Fin (m + 1), ∃ r : ℕ, g (child j) b' - ε < H_alt f r (child j) b' := by
      intro j
      obtain ⟨r, hr⟩ := exists_lt_of_lt_ciSup (sub_lt_self (g (child j) b') hε)
      exact ⟨r, hr⟩
    choose rj hrj using hex
    let R := Finset.univ.sup rj
    let R' := if R % 2 = 0 then R else R + 1
    have hR' : R' % 2 = 0 := by dsimp [R']; split_ifs <;> omega
    have hleR' : ∀ j, rj j ≤ R' := fun j =>
      (Finset.le_sup (mem_univ j)).trans (by dsimp [R']; split_ifs <;> omega)
    have hstep : ∑ j, v.pmf j * H_alt f R' (child j) b' ≤ H_alt f (R' + 1) a' b' := by
      have hEq : H_alt f (R' + 1) a' b' = concA (H_alt f R') a' b' := by simp [H_alt, hR']
      rw [hEq]
      exact le_csSup (concA_set_bddAbove (H_alt_le_const hM R') a' b') ⟨m, v, child, hbary, rfl⟩
    have h1 : (∑ j, v.pmf j * g (child j) b') - ε ≤ ∑ j, v.pmf j * H_alt f R' (child j) b' := by
      have hsub : (∑ j, v.pmf j * g (child j) b') - ε = ∑ j, v.pmf j * (g (child j) b' - ε) := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, v.sum_one, one_mul]
      rw [hsub]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        ((hrj j).le.trans (H_alt_mono hM (hleR' j) (child j) b')) (v.nonneg j)
    have h2 : H_alt f (R' + 1) a' b' ≤ g a' b' := le_ciSup (hbdd a' b') (R' + 1)
    linarith
  have hgB : IsConcaveB g := by
    intro a' b' m v child hbary
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hex : ∀ j : Fin (m + 1), ∃ r : ℕ, g a' (child j) - ε < H_alt f r a' (child j) := by
      intro j
      obtain ⟨r, hr⟩ := exists_lt_of_lt_ciSup (sub_lt_self (g a' (child j)) hε)
      exact ⟨r, hr⟩
    choose rj hrj using hex
    let R := Finset.univ.sup rj
    let R' := if R % 2 = 1 then R else R + 1
    have hR' : R' % 2 ≠ 0 := by dsimp [R']; split_ifs <;> omega
    have hleR' : ∀ j, rj j ≤ R' := fun j =>
      (Finset.le_sup (mem_univ j)).trans (by dsimp [R']; split_ifs <;> omega)
    have hstep : ∑ j, v.pmf j * H_alt f R' a' (child j) ≤ H_alt f (R' + 1) a' b' := by
      have hEq : H_alt f (R' + 1) a' b' = concB (H_alt f R') a' b' := by simp [H_alt, hR']
      rw [hEq]
      exact le_csSup (concB_set_bddAbove (H_alt_le_const hM R') a' b') ⟨m, v, child, hbary, rfl⟩
    have h1 : (∑ j, v.pmf j * g a' (child j)) - ε ≤ ∑ j, v.pmf j * H_alt f R' a' (child j) := by
      have hsub : (∑ j, v.pmf j * g a' (child j)) - ε = ∑ j, v.pmf j * (g a' (child j) - ε) := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, v.sum_one, one_mul]
      rw [hsub]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        ((hrj j).le.trans (H_alt_mono hM (hleR' j) a' (child j))) (v.nonneg j)
    have h2 : H_alt f (R' + 1) a' b' ≤ g a' b' := le_ciSup (hbdd a' b') (R' + 1)
    linarith
  have hne : { r : ℝ | ∃ h : ProbDist X → ProbDist Y → ℝ,
      IsSepConcave h ∧ (∀ a' b', f a' b' ≤ h a' b') ∧ r = h a b }.Nonempty :=
    ⟨g a b, g, ⟨hgA, hgB⟩, hfg, rfl⟩
  have hlb : BddBelow { r : ℝ | ∃ h : ProbDist X → ProbDist Y → ℝ,
      IsSepConcave h ∧ (∀ a' b', f a' b' ≤ h a' b') ∧ r = h a b } := by
    refine ⟨g a b, ?_⟩
    rintro _ ⟨h, hh, hfh, rfl⟩
    exact ciSup_le fun r => H_alt_le_of_isSepConcave hh hfh r a b
  apply le_antisymm
  · exact csInf_le hlb ⟨g, ⟨hgA, hgB⟩, hfg, rfl⟩
  · apply le_csInf hne
    rintro _ ⟨h, hh, hfh, rfl⟩
    exact ciSup_le fun r => H_alt_le_of_isSepConcave hh hfh r a b

lemma sconc_isSepConcave {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M) :
    IsSepConcave (sconc f) := by
  have hEq : sconc f = fun a b => ⨆ r : ℕ, H_alt f r a b := by
    ext a b; exact sconc_eq_iSup_H_alt hM a b
  -- `sconc f` is the infimum of separately concave majorants, hence separately concave
  have hbdd : ∀ a b, BddBelow { r : ℝ | ∃ h : ProbDist X → ProbDist Y → ℝ,
      IsSepConcave h ∧ (∀ a' b', f a' b' ≤ h a' b') ∧ r = h a b } := fun a b =>
    ⟨f a b, by rintro _ ⟨h, _, hfh, rfl⟩; exact hfh a b⟩
  have hconst : IsSepConcave (fun (_ : ProbDist X) (_ : ProbDist Y) => M) :=
    ⟨fun _ _ _ v _ _ => by rw [← Finset.sum_mul, v.sum_one, one_mul],
     fun _ _ _ v _ _ => by rw [← Finset.sum_mul, v.sum_one, one_mul]⟩
  constructor
  · intro a b m v child hbary
    apply le_csInf (show { r : ℝ | ∃ h : ProbDist X → ProbDist Y → ℝ,
        IsSepConcave h ∧ (∀ a' b', f a' b' ≤ h a' b') ∧ r = h a b }.Nonempty from
      ⟨M, fun _ _ => M, hconst, hM, rfl⟩)
    rintro _ ⟨h, hh, hfh, rfl⟩
    calc ∑ j, v.pmf j * sconc f (child j) b
        ≤ ∑ j, v.pmf j * h (child j) b :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (csInf_le (hbdd (child j) b) ⟨h, hh, hfh, rfl⟩) (v.nonneg j)
      _ ≤ h a b := hh.1 a b m v child hbary
  · intro a b m v child hbary
    apply le_csInf (show { r : ℝ | ∃ h : ProbDist X → ProbDist Y → ℝ,
        IsSepConcave h ∧ (∀ a' b', f a' b' ≤ h a' b') ∧ r = h a b }.Nonempty from
      ⟨M, fun _ _ => M, hconst, hM, rfl⟩)
    rintro _ ⟨h, hh, hfh, rfl⟩
    calc ∑ j, v.pmf j * sconc f a (child j)
        ≤ ∑ j, v.pmf j * h a (child j) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (csInf_le (hbdd a (child j)) ⟨h, hh, hfh, rfl⟩) (v.nonneg j)
      _ ≤ h a b := hh.2 a b m v child hbary

lemma le_sconc {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M)
    (a : ProbDist X) (b : ProbDist Y) : f a b ≤ sconc f a b := by
  rw [sconc_eq_iSup_H_alt hM]
  exact le_ciSup ⟨M, by rintro _ ⟨r, rfl⟩; exact H_alt_le_const hM r a b⟩ 0

lemma sconc_le_of_isSepConcave {f g : ProbDist X → ProbDist Y → ℝ} {M : ℝ}
    (hM : ∀ a b, f a b ≤ M) (hg : IsSepConcave g) (hfg : ∀ a b, f a b ≤ g a b)
    (a : ProbDist X) (b : ProbDist Y) : sconc f a b ≤ g a b := by
  rw [sconc_eq_iSup_H_alt hM]
  exact ciSup_le fun r => H_alt_le_of_isSepConcave hg hfh r a b where
    hfh := hfg

theorem sconc_eq_iSup_G_alt {f : ProbDist X → ProbDist Y → ℝ} {M : ℝ} (hM : ∀ a b, f a b ≤ M)
    (turn : Bool) (a : ProbDist X) (b : ProbDist Y) :
    sconc f a b = ⨆ q : ℕ, G_alt f q turn a b := by
  apply le_antisymm
  · rw [sconc_eq_iSup_H_alt hM]
    apply ciSup_le fun r => ?_
    have hbdd : BddAbove (Set.range fun q : ℕ => G_alt f q turn a b) :=
      ⟨M, by rintro _ ⟨q, rfl⟩; exact G_alt_le_const hM q turn a b⟩
    rw [H_alt_eq_G_alt]
    by_cases h : decide (r % 2 = 1) = turn
    · rw [h]; exact le_ciSup hbdd r
    · have hnot : decide (r % 2 = 1) = !turn := by cases turn <;> simp_all
      rw [hnot]
      exact (G_alt_le_G_alt_succ hM r turn a b).trans (le_ciSup hbdd (r + 1))
  · apply ciSup_le fun q => ?_
    exact G_alt_le_of_isSepConcave (sconc_isSepConcave hM) (le_sconc hM) q turn a b

end Envelopes

/-! ### Alternating Auxiliary Protocol Trees, Proposition 1, and Eq. (9) -/

section ProtocolTrees

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A finite `q`-round alternating auxiliary protocol tree starting at Terminal 1 (`true`)
or Terminal 2 (`false`). Each node uses a finite message alphabet `Fin (m + 1)`. -/
inductive AltTree (X Y : Type*) [Fintype X] [Fintype Y] : ℕ → Bool → Type _
  | leaf (turn : Bool) (φ₁ : Y → X) (φ₂ : X → Y) : AltTree X Y 0 turn
  | nodeA {q : ℕ} (m : ℕ) (K : X → ProbDist (Fin (m + 1)))
      (next : Fin (m + 1) → AltTree X Y q false) : AltTree X Y (q + 1) true
  | nodeB {q : ℕ} (m : ℕ) (K : Y → ProbDist (Fin (m + 1)))
      (next : Fin (m + 1) → AltTree X Y q true) : AltTree X Y (q + 1) false

/-- Unnormalized leaf-weighted residual entropy `∑_t ω_t B(s_t)`. -/
noncomputable def treeResidualEntropy (P : ProbDist (X × Y)) :
    ∀ {q : ℕ} {turn : Bool}, ProbDist X → ProbDist Y → AltTree X Y q turn → ℝ
  | 0, _, a, b, .leaf _ _ _ => residualEntropy P a b
  | _ + 1, true, a, b, .nodeA _ K next =>
      ∑ j, splitWeight a K j * treeResidualEntropy P (splitPosterior a K j) b (next j)
  | _ + 1, false, a, b, .nodeB _ K next =>
      ∑ j, splitWeight b K j * treeResidualEntropy P a (splitPosterior b K j) (next j)

/-- Unnormalized leaf-weighted Terminal-2 distortion `∑_t ω_t L_1^{φ₁}(s_t)`. -/
noncomputable def treeDist1Unnorm (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) :
    ∀ {q : ℕ} {turn : Bool}, ProbDist X → ProbDist Y → AltTree X Y q turn → ℝ
  | 0, _, a, b, .leaf _ φ₁ _ => leafLoss1 P d₁ a b φ₁
  | _ + 1, true, a, b, .nodeA _ K next =>
      ∑ j, splitWeight a K j * treeDist1Unnorm P d₁ (splitPosterior a K j) b (next j)
  | _ + 1, false, a, b, .nodeB _ K next =>
      ∑ j, splitWeight b K j * treeDist1Unnorm P d₁ a (splitPosterior b K j) (next j)

/-- Unnormalized leaf-weighted Terminal-1 distortion `∑_t ω_t L_2^{φ₂}(s_t)`. -/
noncomputable def treeDist2Unnorm (P : ProbDist (X × Y)) (d₂ : Y → Y → ℝ) :
    ∀ {q : ℕ} {turn : Bool}, ProbDist X → ProbDist Y → AltTree X Y q turn → ℝ
  | 0, _, a, b, .leaf _ _ φ₂ => leafLoss2 P d₂ a b φ₂
  | _ + 1, true, a, b, .nodeA _ K next =>
      ∑ j, splitWeight a K j * treeDist2Unnorm P d₂ (splitPosterior a K j) b (next j)
  | _ + 1, false, a, b, .nodeB _ K next =>
      ∑ j, splitWeight b K j * treeDist2Unnorm P d₂ a (splitPosterior b K j) (next j)

/-- Unnormalized penalized tree payoff `∑_t ω_t (B(s_t) - λ₁ L₁^{φ₁}(s_t) - λ₂ L₂^{φ₂}(s_t))`. -/
noncomputable def treePayoff (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (lam : ℝ × ℝ) {q : ℕ} {turn : Bool} (a : ProbDist X) (b : ProbDist Y)
    (π : AltTree X Y q turn) : ℝ :=
  treeResidualEntropy P a b π - lam.1 * treeDist1Unnorm P d₁ a b π - lam.2 * treeDist2Unnorm P d₂ a b π

lemma treePayoff_nodeA (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (lam : ℝ × ℝ) {q m : ℕ} (a : ProbDist X) (b : ProbDist Y)
    (K : X → ProbDist (Fin (m + 1))) (next : Fin (m + 1) → AltTree X Y q false) :
    treePayoff P d₁ d₂ lam a b (.nodeA m K next) =
      ∑ j, splitWeight a K j * treePayoff P d₁ d₂ lam (splitPosterior a K j) b (next j) := by
  simp only [treePayoff, treeResidualEntropy, treeDist1Unnorm, treeDist2Unnorm]
  simp_rw [mul_sub, sum_sub_distrib]
  have h1 : lam.1 * ∑ j, splitWeight a K j * treeDist1Unnorm P d₁ (splitPosterior a K j) b (next j) =
      ∑ j, splitWeight a K j * (lam.1 * treeDist1Unnorm P d₁ (splitPosterior a K j) b (next j)) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have h2 : lam.2 * ∑ j, splitWeight a K j * treeDist2Unnorm P d₂ (splitPosterior a K j) b (next j) =
      ∑ j, splitWeight a K j * (lam.2 * treeDist2Unnorm P d₂ (splitPosterior a K j) b (next j)) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [h1, h2]

lemma treePayoff_nodeB (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (lam : ℝ × ℝ) {q m : ℕ} (a : ProbDist X) (b : ProbDist Y)
    (K : Y → ProbDist (Fin (m + 1))) (next : Fin (m + 1) → AltTree X Y q true) :
    treePayoff P d₁ d₂ lam a b (.nodeB m K next) =
      ∑ j, splitWeight b K j * treePayoff P d₁ d₂ lam a (splitPosterior b K j) (next j) := by
  simp only [treePayoff, treeResidualEntropy, treeDist1Unnorm, treeDist2Unnorm]
  simp_rw [mul_sub, sum_sub_distrib]
  have h1 : lam.1 * ∑ j, splitWeight b K j * treeDist1Unnorm P d₁ a (splitPosterior b K j) (next j) =
      ∑ j, splitWeight b K j * (lam.1 * treeDist1Unnorm P d₁ a (splitPosterior b K j) (next j)) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have h2 : lam.2 * ∑ j, splitWeight b K j * treeDist2Unnorm P d₂ a (splitPosterior b K j) (next j) =
      ∑ j, splitWeight b K j * (lam.2 * treeDist2Unnorm P d₂ a (splitPosterior b K j) (next j)) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [h1, h2]

lemma treePayoff_le_log2_card [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hd₁ : ∀ x x', 0 ≤ d₁ x x') (hd₂ : ∀ y y', 0 ≤ d₂ y y')
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam) :
    ∀ {q : ℕ} {turn : Bool} (a : ProbDist X) (b : ProbDist Y) (π : AltTree X Y q turn),
      treePayoff P d₁ d₂ lam a b π ≤ log2 (Fintype.card X * Fintype.card Y : ℝ)
  | 0, _, a, b, .leaf _ φ₁ φ₂ => by
    have hF := terminalReward_le_log2_card P d₁ d₂ hd₁ hd₂ hlam a b
    unfold treePayoff treeResidualEntropy treeDist1Unnorm treeDist2Unnorm
    unfold terminalReward at hF
    have h1 := mul_le_mul_of_nonneg_left (bayesLoss1_le_leafLoss1 P d₁ a b φ₁) hlam.1
    have h2 := mul_le_mul_of_nonneg_left (bayesLoss2_le_leafLoss2 P d₂ a b φ₂) hlam.2
    linarith
  | q + 1, true, a, b, .nodeA m K next => by
    rw [treePayoff_nodeA]
    calc ∑ j, splitWeight a K j * treePayoff P d₁ d₂ lam (splitPosterior a K j) b (next j)
        ≤ ∑ j, splitWeight a K j * log2 (Fintype.card X * Fintype.card Y : ℝ) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (treePayoff_le_log2_card P d₁ d₂ hd₁ hd₂ hlam _ _ (next j)) (splitWeight_nonneg a K j)
      _ = log2 (Fintype.card X * Fintype.card Y : ℝ) := by
          rw [← sum_mul, splitWeight_sum_one, one_mul]
  | q + 1, false, a, b, .nodeB m K next => by
    rw [treePayoff_nodeB]
    calc ∑ j, splitWeight b K j * treePayoff P d₁ d₂ lam a (splitPosterior b K j) (next j)
        ≤ ∑ j, splitWeight b K j * log2 (Fintype.card X * Fintype.card Y : ℝ) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (treePayoff_le_log2_card P d₁ d₂ hd₁ hd₂ hlam _ _ (next j)) (splitWeight_nonneg b K j)
      _ = log2 (Fintype.card X * Fintype.card Y : ℝ) := by
          rw [← sum_mul, splitWeight_sum_one, one_mul]

/-- A trivial constant-message `q`-round tree, showing `AltTree X Y q turn` is always nonempty. -/
noncomputable def trivialAltTree [Nonempty X] [Nonempty Y] :
    ∀ (q : ℕ) (turn : Bool), AltTree X Y q turn
  | 0, turn => .leaf turn (fun _ => Classical.arbitrary X) (fun _ => Classical.arbitrary Y)
  | q + 1, true => .nodeA 0 (fun _ => ProbDist.uniform) (fun _ => trivialAltTree q false)
  | q + 1, false => .nodeB 0 (fun _ => ProbDist.uniform) (fun _ => trivialAltTree q true)

lemma treePayoff_set_nonempty [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) (lam : ℝ × ℝ)
    (q : ℕ) (turn : Bool) (a : ProbDist X) (b : ProbDist Y) :
    { r : ℝ | ∃ π : AltTree X Y q turn, r = treePayoff P d₁ d₂ lam a b π }.Nonempty :=
  ⟨_, trivialAltTree q turn, rfl⟩

lemma treePayoff_set_bddAbove [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hd₁ : ∀ x x', 0 ≤ d₁ x x') (hd₂ : ∀ y y', 0 ≤ d₂ y y')
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam) (q : ℕ) (turn : Bool) (a : ProbDist X) (b : ProbDist Y) :
    BddAbove { r : ℝ | ∃ π : AltTree X Y q turn, r = treePayoff P d₁ d₂ lam a b π } :=
  ⟨log2 (Fintype.card X * Fintype.card Y : ℝ), by
    rintro _ ⟨π, rfl⟩
    exact treePayoff_le_log2_card P d₁ d₂ hd₁ hd₂ hlam a b π⟩

/-- Exact identity between `G_alt (F_λ) q turn a b` and the supremum of `treePayoff` over all
`q`-round alternating trees `π : AltTree X Y q turn`. -/
theorem G_alt_eq_sSup_treePayoff [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hd₁ : ∀ x x', 0 ≤ d₁ x x') (hd₂ : ∀ y y', 0 ≤ d₂ y y')
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam) :
    ∀ (q : ℕ) (turn : Bool) (a : ProbDist X) (b : ProbDist Y),
      G_alt (terminalReward P d₁ d₂ lam) q turn a b =
        sSup { r : ℝ | ∃ π : AltTree X Y q turn, r = treePayoff P d₁ d₂ lam a b π }
  | 0, turn, a, b => by
    have hle : ∀ π : AltTree X Y 0 turn,
        treePayoff P d₁ d₂ lam a b π ≤ terminalReward P d₁ d₂ lam a b := by
      rintro ⟨_, φ₁, φ₂⟩
      unfold treePayoff treeResidualEntropy treeDist1Unnorm treeDist2Unnorm terminalReward
      have h1 := mul_le_mul_of_nonneg_left (bayesLoss1_le_leafLoss1 P d₁ a b φ₁) hlam.1
      have h2 := mul_le_mul_of_nonneg_left (bayesLoss2_le_leafLoss2 P d₂ a b φ₂) hlam.2
      linarith
    obtain ⟨φ₁, hφ₁⟩ := exists_bayesOptimal_dec1 P d₁ a b
    obtain ⟨φ₂, hφ₂⟩ := exists_bayesOptimal_dec2 P d₂ a b
    have hmem : terminalReward P d₁ d₂ lam a b ∈
        { r : ℝ | ∃ π : AltTree X Y 0 turn, r = treePayoff P d₁ d₂ lam a b π } :=
      ⟨.leaf turn φ₁ φ₂, by
        unfold treePayoff treeResidualEntropy treeDist1Unnorm treeDist2Unnorm terminalReward
        rw [hφ₁, hφ₂]⟩
    have hbdd := treePayoff_set_bddAbove P d₁ d₂ hd₁ hd₂ hlam 0 turn a b
    apply le_antisymm
    · exact le_csSup hbdd hmem
    · exact csSup_le ⟨_, hmem⟩ (by rintro _ ⟨π, rfl⟩; exact hle π)
  | q + 1, true, a, b => by
    have ih := G_alt_eq_sSup_treePayoff P d₁ d₂ hd₁ hd₂ hlam q false
    set M := log2 (Fintype.card X * Fintype.card Y : ℝ)
    have hM : ∀ a' b', terminalReward P d₁ d₂ lam a' b' ≤ M :=
      terminalReward_le_log2_card P d₁ d₂ hd₁ hd₂ hlam
    have hG_le : ∀ a' b', G_alt (terminalReward P d₁ d₂ lam) q false a' b' ≤ M :=
      G_alt_le_const hM q false
    have hbdd_q1 := treePayoff_set_bddAbove P d₁ d₂ hd₁ hd₂ hlam (q + 1) true a b
    apply le_antisymm
    · -- `concA (G_alt q false) ≤ sSup treePayoff`
      change concA (G_alt (terminalReward P d₁ d₂ lam) q false) a b ≤ _
      apply csSup_le (concA_set_nonempty _ a b)
      rintro _ ⟨m, v, child, hbary, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hex : ∀ j : Fin (m + 1), ∃ πj : AltTree X Y q false,
          G_alt (terminalReward P d₁ d₂ lam) q false (child j) b - ε <
            treePayoff P d₁ d₂ lam (child j) b πj := by
        intro j
        rw [ih (child j) b]
        obtain ⟨r, ⟨πj, rfl⟩, hr⟩ := exists_lt_of_lt_csSup
          (treePayoff_set_nonempty P d₁ d₂ lam q false (child j) b) (sub_lt_self _ hε)
        exact ⟨πj, hr⟩
      choose πj hπj using hex
      let K := kernelOfSplit a v child hbary
      let π : AltTree X Y (q + 1) true := .nodeA m K πj
      have hpay : treePayoff P d₁ d₂ lam a b π =
          ∑ j, v.pmf j * treePayoff P d₁ d₂ lam (child j) b (πj j) := by
        rw [treePayoff_nodeA]
        refine sum_congr rfl fun j _ => ?_
        rw [kernelOfSplit_weight a v child hbary j]
        by_cases hv : v.pmf j = 0
        · simp [hv]
        · have hvpos : 0 < v.pmf j := lt_of_le_of_ne (v.nonneg j) (Ne.symm hv)
          have hpost : splitPosterior a K j = child j := by
            cases hsp : splitPosterior a K j
            cases hch : child j
            congr 1
            funext x
            have h1 := splitPosterior_joint a K j x
            rw [kernelOfSplit_weight a v child hbary j, kernelOfSplit_joint a v child hbary x j] at h1
            rw [hsp, hch] at h1
            exact mul_left_cancel₀ hvpos.ne' h1
          rw [hpost]
      have hle : treePayoff P d₁ d₂ lam a b π ≤
          sSup { r : ℝ | ∃ π' : AltTree X Y (q + 1) true, r = treePayoff P d₁ d₂ lam a b π' } :=
        le_csSup hbdd_q1 ⟨π, rfl⟩
      have h1 : (∑ j, v.pmf j * G_alt (terminalReward P d₁ d₂ lam) q false (child j) b) - ε ≤
          ∑ j, v.pmf j * treePayoff P d₁ d₂ lam (child j) b (πj j) := by
        have hsub : (∑ j, v.pmf j * G_alt (terminalReward P d₁ d₂ lam) q false (child j) b) - ε =
            ∑ j, v.pmf j * (G_alt (terminalReward P d₁ d₂ lam) q false (child j) b - ε) := by
          simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, v.sum_one, one_mul]
        rw [hsub]
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hπj j).le (v.nonneg j)
      linarith
    · -- `sSup treePayoff ≤ concA (G_alt q false)`
      apply csSup_le (treePayoff_set_nonempty P d₁ d₂ lam (q + 1) true a b)
      rintro _ ⟨π, rfl⟩
      cases π with
      | nodeA m K next =>
        rw [treePayoff_nodeA]
        let v : ProbDist (Fin (m + 1)) :=
          { pmf := splitWeight a K
            nonneg := splitWeight_nonneg a K
            sum_one := splitWeight_sum_one a K }
        have hstep : ∑ j, splitWeight a K j *
              treePayoff P d₁ d₂ lam (splitPosterior a K j) b (next j) ≤
            ∑ j, v.pmf j * G_alt (terminalReward P d₁ d₂ lam) q false (splitPosterior a K j) b := by
          refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (v.nonneg j)
          rw [ih (splitPosterior a K j) b]
          exact le_csSup (treePayoff_set_bddAbove P d₁ d₂ hd₁ hd₂ hlam q false _ _) ⟨next j, rfl⟩
        exact hstep.trans (le_csSup (concA_set_bddAbove hG_le a b)
          ⟨m, v, splitPosterior a K, splitPosterior_barycenter a K, rfl⟩)
  | q + 1, false, a, b => by
    have ih := G_alt_eq_sSup_treePayoff P d₁ d₂ hd₁ hd₂ hlam q true
    set M := log2 (Fintype.card X * Fintype.card Y : ℝ)
    have hM : ∀ a' b', terminalReward P d₁ d₂ lam a' b' ≤ M :=
      terminalReward_le_log2_card P d₁ d₂ hd₁ hd₂ hlam
    have hG_le : ∀ a' b', G_alt (terminalReward P d₁ d₂ lam) q true a' b' ≤ M :=
      G_alt_le_const hM q true
    have hbdd_q1 := treePayoff_set_bddAbove P d₁ d₂ hd₁ hd₂ hlam (q + 1) false a b
    apply le_antisymm
    · change concB (G_alt (terminalReward P d₁ d₂ lam) q true) a b ≤ _
      apply csSup_le (concB_set_nonempty _ a b)
      rintro _ ⟨m, v, child, hbary, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hex : ∀ j : Fin (m + 1), ∃ πj : AltTree X Y q true,
          G_alt (terminalReward P d₁ d₂ lam) q true a (child j) - ε <
            treePayoff P d₁ d₂ lam a (child j) πj := by
        intro j
        rw [ih a (child j)]
        obtain ⟨r, ⟨πj, rfl⟩, hr⟩ := exists_lt_of_lt_csSup
          (treePayoff_set_nonempty P d₁ d₂ lam q true a (child j)) (sub_lt_self _ hε)
        exact ⟨πj, hr⟩
      choose πj hπj using hex
      let K := kernelOfSplit b v child hbary
      let π : AltTree X Y (q + 1) false := .nodeB m K πj
      have hpay : treePayoff P d₁ d₂ lam a b π =
          ∑ j, v.pmf j * treePayoff P d₁ d₂ lam a (child j) (πj j) := by
        rw [treePayoff_nodeB]
        refine sum_congr rfl fun j _ => ?_
        rw [kernelOfSplit_weight b v child hbary j]
        by_cases hv : v.pmf j = 0
        · simp [hv]
        · have hvpos : 0 < v.pmf j := lt_of_le_of_ne (v.nonneg j) (Ne.symm hv)
          have hpost : splitPosterior b K j = child j := by
            cases hsp : splitPosterior b K j
            cases hch : child j
            congr 1
            funext y
            have h1 := splitPosterior_joint b K j y
            rw [kernelOfSplit_weight b v child hbary j, kernelOfSplit_joint b v child hbary y j] at h1
            rw [hsp, hch] at h1
            exact mul_left_cancel₀ hvpos.ne' h1
          rw [hpost]
      have hle : treePayoff P d₁ d₂ lam a b π ≤
          sSup { r : ℝ | ∃ π' : AltTree X Y (q + 1) false, r = treePayoff P d₁ d₂ lam a b π' } :=
        le_csSup hbdd_q1 ⟨π, rfl⟩
      have h1 : (∑ j, v.pmf j * G_alt (terminalReward P d₁ d₂ lam) q true a (child j)) - ε ≤
          ∑ j, v.pmf j * treePayoff P d₁ d₂ lam a (child j) (πj j) := by
        have hsub : (∑ j, v.pmf j * G_alt (terminalReward P d₁ d₂ lam) q true a (child j)) - ε =
            ∑ j, v.pmf j * (G_alt (terminalReward P d₁ d₂ lam) q true a (child j) - ε) := by
          simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, v.sum_one, one_mul]
        rw [hsub]
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hπj j).le (v.nonneg j)
      linarith
    · apply csSup_le (treePayoff_set_nonempty P d₁ d₂ lam (q + 1) false a b)
      rintro _ ⟨π, rfl⟩
      cases π with
      | nodeB m K next =>
        rw [treePayoff_nodeB]
        let v : ProbDist (Fin (m + 1)) :=
          { pmf := splitWeight b K
            nonneg := splitWeight_nonneg b K
            sum_one := splitWeight_sum_one b K }
        have hstep : ∑ j, splitWeight b K j *
              treePayoff P d₁ d₂ lam a (splitPosterior b K j) (next j) ≤
            ∑ j, v.pmf j * G_alt (terminalReward P d₁ d₂ lam) q true a (splitPosterior b K j) := by
          refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (v.nonneg j)
          rw [ih a (splitPosterior b K j)]
          exact le_csSup (treePayoff_set_bddAbove P d₁ d₂ hd₁ hd₂ hlam q true _ _) ⟨next j, rfl⟩
        exact hstep.trans (le_csSup (concB_set_bddAbove hG_le a b)
          ⟨m, v, splitPosterior b K, splitPosterior_barycenter b K, rfl⟩)

/-! ### Protocol Costs, Convexity, Full Reveal, Proposition 1, and Eq. (9) -/

/-- Sum-rate `r(π) = C_P - K · ∑_t ω_t B(s_t)` of an alternating tree `π` at the uniform root. -/
noncomputable def treeRate [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    {q : ℕ} {turn : Bool} (π : AltTree X Y q turn) : ℝ :=
  cutSetConstant P -
    (Fintype.card X * Fintype.card Y : ℝ) * treeResidualEntropy P ProbDist.uniform ProbDist.uniform π

/-- Expected Terminal-2 distortion `δ₁(π) = K · ∑_t ω_t L₁^{φ₁}(s_t)` at the uniform root. -/
noncomputable def treeDist1 [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y)) (d₁ : X → X → ℝ)
    {q : ℕ} {turn : Bool} (π : AltTree X Y q turn) : ℝ :=
  (Fintype.card X * Fintype.card Y : ℝ) * treeDist1Unnorm P d₁ ProbDist.uniform ProbDist.uniform π

/-- Expected Terminal-1 distortion `δ₂(π) = K · ∑_t ω_t L₂^{φ₂}(s_t)` at the uniform root. -/
noncomputable def treeDist2 [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y)) (d₂ : Y → Y → ℝ)
    {q : ℕ} {turn : Bool} (π : AltTree X Y q turn) : ℝ :=
  (Fintype.card X * Fintype.card Y : ℝ) * treeDist2Unnorm P d₂ ProbDist.uniform ProbDist.uniform π

lemma treeRate_add_penalty [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) (lam : ℝ × ℝ) {q : ℕ} {turn : Bool}
    (π : AltTree X Y q turn) :
    treeRate P π + lam.1 * treeDist1 P d₁ π + lam.2 * treeDist2 P d₂ π =
      cutSetConstant P -
        (Fintype.card X * Fintype.card Y : ℝ) *
          treePayoff P d₁ d₂ lam ProbDist.uniform ProbDist.uniform π := by
  unfold treeRate treeDist1 treeDist2 treePayoff
  ring

/-- The set of `(r(π), δ₁(π), δ₂(π))` over all `q`-round alternating trees starting at `turn`. -/
def protocolCosts [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) (q : ℕ) (turn : Bool) : Set RateDistortionPoint :=
  { p | ∃ π : AltTree X Y q turn, p = (treeRate P π, treeDist1 P d₁ π, treeDist2 P d₂ π) }

/-- Fixed-round penalized optimum `Φ_i^{(q)}(λ)` (Eq. (2)). -/
noncomputable def phiAlt [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) (q : ℕ) (turn : Bool) (lam : ℝ × ℝ) : ℝ :=
  penaltyValue (protocolCosts P d₁ d₂ q turn) lam

/-- Unrestricted infinite-round penalized optimum `Φ^*(λ) = inf_{q ≥ 1} Φ_1^{(q)}(λ)`. -/
noncomputable def phiStar [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) (lam : ℝ × ℝ) : ℝ :=
  ⨅ q : ℕ, phiAlt P d₁ d₂ (q + 1) true lam

/-- Fixed-round minimum sum-rate `R_{sum, i}^{(q)}(D)` from the closed upward protocol region `C_i^{(q)}`. -/
noncomputable def rSumAlt [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) (q : ℕ) (turn : Bool) (D : ℝ × ℝ) : ℝ :=
  rateSection (protocolRegion (protocolCosts P d₁ d₂ q turn)) D

/-- Fixed-round time-sharing minimum sum-rate `R_{sum}^{(q)}(D)`. -/
noncomputable def rSumTimeSharing [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) (q : ℕ) (D : ℝ × ℝ) : ℝ :=
  rateSection (protocolRegion (convexHull ℝ
    (protocolCosts P d₁ d₂ q true ∪ protocolCosts P d₁ d₂ q false))) D

/-- Unrestricted infinite-round rate-distortion region `C = cl(⋃_{q ≥ 1} C_1^{(q)})`. -/
def unrestrictedRegion [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) : Set RateDistortionPoint :=
  protocolRegion (⋃ q : ℕ, protocolCosts P d₁ d₂ (q + 1) true)

/-- Unrestricted infinite-round minimum sum-rate `R_{sum}^*(D)`. -/
noncomputable def rSumStar [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) (D : ℝ × ℝ) : ℝ :=
  rateSection (unrestrictedRegion P d₁ d₂) D

/-- Helper: `sInf ((fun r => c - K * r) '' T) = c - K * sSup T` for `K > 0`. -/
private lemma csInf_sub_mul_image {T : Set ℝ} (hTne : T.Nonempty) (hTbdd : BddAbove T)
    {c K : ℝ} (hK : 0 < K) :
    sInf ((fun r => c - K * r) '' T) = c - K * sSup T := by
  have himg_ne : ((fun r => c - K * r) '' T).Nonempty := hTne.image _
  have himg_lb : BddBelow ((fun r => c - K * r) '' T) := by
    refine ⟨c - K * sSup T, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have hle := le_csSup hTbdd hr
    nlinarith
  apply le_antisymm
  · apply le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r, hr, hlt⟩ := exists_lt_of_lt_csSup hTne (sub_lt_self (sSup T) (div_pos hε hK))
    have h1 : sInf ((fun r => c - K * r) '' T) ≤ c - K * r :=
      csInf_le himg_lb ⟨r, hr, rfl⟩
    have h2 : K * (sSup T - ε / K) < K * r := mul_lt_mul_of_pos_left hlt hK
    have h3 : K * (ε / K) = ε := mul_div_cancel₀ ε hK.ne'
    nlinarith
  · apply le_csInf himg_ne
    rintro _ ⟨r, hr, rfl⟩
    have hle := le_csSup hTbdd hr
    nlinarith

/-- **Eq. (9) (Envelope representation of `Φ_i^{(q)}` and `Φ^*`)**:
`Φ_i^{(q)}(λ) = C_P - K · G_{λ, i}^{(q)}(s₀)` for all `q`, `i ∈ {1, 2}`, and
`Φ^*(λ) = C_P - K · G_λ(s₀)` where `G_λ = sconc(F_λ)`. -/
theorem eq9_envelope_representation [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hd₁ : ∀ x x', 0 ≤ d₁ x x') (hd₂ : ∀ y y', 0 ≤ d₂ y y')
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam) :
    (∀ (q : ℕ) (turn : Bool),
      phiAlt P d₁ d₂ q turn lam =
        cutSetConstant P -
          (Fintype.card X * Fintype.card Y : ℝ) *
            G_alt (terminalReward P d₁ d₂ lam) q turn ProbDist.uniform ProbDist.uniform) ∧
    phiStar P d₁ d₂ lam =
      cutSetConstant P -
        (Fintype.card X * Fintype.card Y : ℝ) *
          sconc (terminalReward P d₁ d₂ lam) ProbDist.uniform ProbDist.uniform := by
  set K : ℝ := (Fintype.card X * Fintype.card Y : ℝ)
  have hKpos : 0 < K := by
    have h1 : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    have h2 : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
    exact mul_pos h1 h2
  have hphi : ∀ (q : ℕ) (turn : Bool),
      phiAlt P d₁ d₂ q turn lam =
        cutSetConstant P - K * G_alt (terminalReward P d₁ d₂ lam) q turn ProbDist.uniform ProbDist.uniform := by
    intro q turn
    rw [G_alt_eq_sSup_treePayoff P d₁ d₂ hd₁ hd₂ hlam q turn ProbDist.uniform ProbDist.uniform]
    unfold phiAlt penaltyValue
    let T := { r : ℝ | ∃ π : AltTree X Y q turn,
      r = treePayoff P d₁ d₂ lam ProbDist.uniform ProbDist.uniform π }
    have hTne : T.Nonempty := treePayoff_set_nonempty P d₁ d₂ lam q turn _ _
    have hTbdd : BddAbove T := treePayoff_set_bddAbove P d₁ d₂ hd₁ hd₂ hlam q turn _ _
    have hS : ((fun p : RateDistortionPoint => p.1 + lam.1 * p.2.1 + lam.2 * p.2.2) ''
        protocolCosts P d₁ d₂ q turn) = (fun r => cutSetConstant P - K * r) '' T := by
      ext y
      constructor
      · rintro ⟨_, ⟨π, rfl⟩, rfl⟩
        exact ⟨_, ⟨π, rfl⟩, (treeRate_add_penalty P d₁ d₂ lam π).symm⟩
      · rintro ⟨_, ⟨π, rfl⟩, rfl⟩
        exact ⟨_, ⟨π, rfl⟩, treeRate_add_penalty P d₁ d₂ lam π⟩
    rw [hS]
    exact csInf_sub_mul_image hTne hTbdd hKpos
  refine ⟨hphi, ?_⟩
  unfold phiStar
  simp_rw [hphi]
  set M := log2 (Fintype.card X * Fintype.card Y : ℝ)
  have hM : ∀ a b, terminalReward P d₁ d₂ lam a b ≤ M :=
    terminalReward_le_log2_card P d₁ d₂ hd₁ hd₂ hlam
  rw [sconc_eq_iSup_G_alt hM true ProbDist.uniform ProbDist.uniform]
  have hG_sup : (⨆ q : ℕ, G_alt (terminalReward P d₁ d₂ lam) (q + 1) true ProbDist.uniform ProbDist.uniform) =
      (⨆ q : ℕ, G_alt (terminalReward P d₁ d₂ lam) q true ProbDist.uniform ProbDist.uniform) := by
    have hbdd : BddAbove (Set.range fun q : ℕ =>
        G_alt (terminalReward P d₁ d₂ lam) q true ProbDist.uniform ProbDist.uniform) :=
      ⟨M, by rintro _ ⟨q, rfl⟩; exact G_alt_le_const hM q true _ _⟩
    have hbdd1 : BddAbove (Set.range fun q : ℕ =>
        G_alt (terminalReward P d₁ d₂ lam) (q + 1) true ProbDist.uniform ProbDist.uniform) :=
      ⟨M, by rintro _ ⟨q, rfl⟩; exact G_alt_le_const hM (q + 1) true _ _⟩
    apply le_antisymm
    · exact ciSup_le fun q => le_ciSup hbdd (q + 1)
    · apply ciSup_le fun q => ?_
      cases q with
      | zero => exact (G_alt_mono hM 0 true _ _).trans (le_ciSup hbdd1 0)
      | succ q => exact le_ciSup hbdd1 q
  rw [← hG_sup]
  have hrange : (Set.range fun q : ℕ => cutSetConstant P - K *
      G_alt (terminalReward P d₁ d₂ lam) (q + 1) true ProbDist.uniform ProbDist.uniform) =
      (fun r => cutSetConstant P - K * r) ''
        Set.range (fun q : ℕ => G_alt (terminalReward P d₁ d₂ lam) (q + 1) true ProbDist.uniform ProbDist.uniform) := by
    ext y; simp [Set.mem_image]
  change sInf (Set.range _) = cutSetConstant P - K * sSup (Set.range _)
  rw [hrange]
  exact csInf_sub_mul_image (Set.range_nonempty _)
    ⟨M, by rintro _ ⟨q, rfl⟩; exact G_alt_le_const hM (q + 1) true _ _⟩ hKpos

/-! ### Concavity of `B(s)`, Nonnegativity, Convexity, Full Reveal, and Proposition 1 -/

private lemma negPLogP_mul_nonneg {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) :
    negPLogP (α * t) = α * negPLogP t + t * negPLogP α := by
  by_cases hα0 : α = 0
  · subst hα0; simp [negPLogP_zero]
  by_cases ht0 : t = 0
  · subst ht0; simp [negPLogP_zero]
  have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hprod : 0 < α * t := mul_pos hαp htp
  unfold negPLogP
  rw [if_neg (not_le.mpr hprod), if_neg (not_le.mpr htp), if_neg (not_le.mpr hαp),
    log2_mul_pos hαp htp]
  ring

/-- Log-sum inequality for `negPLogP`: for `u_j ≥ 0` and `c_j ≥ 0` with `u_j = 0` whenever `c_j = 0`,
`∑_j (negPLogP u_j - (u_j / c_j) ...)` — more simply, for `u_j, c_j ≥ 0` with `∑ u_j = U` and
`∑ c_j = C`, `∑_j (u_j log₂ (u_j / c_j)) ≥ U log₂ (U / C)`, i.e.
`∑_j (negPLogP (∑_x u_{j,x}) - ∑_x negPLogP u_{j,x}) ≤ negPLogP (∑_x U_x) - ∑_x negPLogP U_x`
equivalently `∑_j (∑_x negPLogP u_{j,x} - negPLogP c_j) ≤ ∑_x negPLogP U_x - negPLogP C`. -/
lemma condEntropy_unnorm_concave {ι α : Type*} [Fintype ι] [Fintype α]
    (u : ι → α → ℝ) (hu : ∀ j x, 0 ≤ u j x) :
    ∑ j : ι, (∑ x : α, negPLogP (u j x) - negPLogP (∑ x : α, u j x)) ≤
      ∑ x : α, negPLogP (∑ j : ι, u j x) - negPLogP (∑ j : ι, ∑ x : α, u j x) := by
  -- Use `Real.log x ≤ x - 1`: for each `j, x` with `u j x > 0`, let `U x = ∑_j u j x`, `c j = ∑_x u j x`, `C = ∑_j c j`.
  -- Then `u j x * log2 ((c j * U x) / (u j x * C)) ≤ (1 / ln 2) * (c j * U x / C - u j x)`.
  -- Summing over `j, x` gives `0` on the RHS!
  set c : ι → ℝ := fun j => ∑ x : α, u j x
  set U : α → ℝ := fun x => ∑ j : ι, u j x
  set C : ℝ := ∑ j : ι, c j
  have hc : ∀ j, 0 ≤ c j := fun j => sum_nonneg fun x _ => hu j x
  have hU : ∀ x, 0 ≤ U x := fun x => sum_nonneg fun j _ => hu j x
  have hC : 0 ≤ C := sum_nonneg fun j _ => hc j
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · have hu0 : ∀ j x, u j x = 0 := fun j x => by
      have h1 : u j x ≤ c j := single_le_sum (fun x' _ => hu j x') (mem_univ x)
      have h2 : c j ≤ C := single_le_sum (fun j' _ => hc j') (mem_univ j)
      linarith [hu j x]
    have hL : ∑ j : ι, (∑ x : α, negPLogP (u j x) - negPLogP (∑ x : α, u j x)) = 0 := by
      simp [hu0, negPLogP_zero]
    have hR : ∑ x : α, negPLogP (∑ j : ι, u j x) - negPLogP (∑ j : ι, ∑ x : α, u j x) = 0 := by
      simp [hu0, negPLogP_zero]
    rw [hL, hR]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- For each `(j, x)`, define `Δ j x := u j x * (log (c j * U x) - log (u j x * C))` when `u j x > 0`, else `0`.
  have hpt : ∀ j x, (if u j x ≤ 0 then 0 else u j x * Real.log ((c j * U x) / (u j x * C))) ≤
      c j * U x / C - u j x := by
    intro j x
    split_ifs with hle
    · have h0 : u j x = 0 := le_antisymm hle (hu j x)
      rw [h0, sub_zero]
      exact div_nonneg (mul_nonneg (hc j) (hU x)) hCpos.le
    · have hupos : 0 < u j x := lt_of_not_ge hle
      have hcpos : 0 < c j := lt_of_lt_of_le hupos (single_le_sum (fun x' _ => hu j x') (mem_univ x))
      have hUpos : 0 < U x := lt_of_lt_of_le hupos (single_le_sum (fun j' _ => hu j' x) (mem_univ j))
      have hratio : 0 < (c j * U x) / (u j x * C) := div_pos (mul_pos hcpos hUpos) (mul_pos hupos hCpos)
      have hlog := Real.log_le_sub_one_of_pos hratio
      have hmul := mul_le_mul_of_nonneg_left hlog hupos.le
      have hEq : u j x * ((c j * U x) / (u j x * C) - 1) = c j * U x / C - u j x := by
        field_simp [hupos.ne', hCpos.ne']
      linarith
  have hsum_le : ∑ j : ι, ∑ x : α,
      (if u j x ≤ 0 then 0 else u j x * Real.log ((c j * U x) / (u j x * C))) ≤ 0 := by
    calc ∑ j : ι, ∑ x : α, (if u j x ≤ 0 then 0 else u j x * Real.log ((c j * U x) / (u j x * C)))
        ≤ ∑ j : ι, ∑ x : α, (c j * U x / C - u j x) :=
          sum_le_sum fun j _ => sum_le_sum fun x _ => hpt j x
      _ = 0 := by
          simp_rw [sum_sub_distrib, ← sum_div, ← mul_sum]
          have hsumU : ∑ x : α, U x = C := by
            unfold U C c; exact sum_comm
          rw [hsumU, ← sum_mul]
          have hsumc : ∑ j : ι, c j = C := rfl
          rw [hsumc, mul_div_cancel_right₀ C hCpos.ne', sub_self]
  -- Now relate the LHS to `Real.log 2 * (LHS - RHS)`
  have hterm : ∀ j x,
      (if u j x ≤ 0 then 0 else u j x * Real.log ((c j * U x) / (u j x * C))) =
        (if u j x ≤ 0 then 0 else -u j x * Real.log (u j x)) -
        (if u j x ≤ 0 then 0 else -u j x * Real.log (c j)) -
        (if u j x ≤ 0 then 0 else -u j x * Real.log (U x)) +
        (if u j x ≤ 0 then 0 else -u j x * Real.log C) := by
    intro j x
    split_ifs with hle
    · ring
    · have hupos : 0 < u j x := lt_of_not_ge hle
      have hcpos : 0 < c j := lt_of_lt_of_le hupos (single_le_sum (fun x' _ => hu j x') (mem_univ x))
      have hUpos : 0 < U x := lt_of_lt_of_le hupos (single_le_sum (fun j' _ => hu j' x) (mem_univ j))
      rw [Real.log_div (mul_pos hcpos hUpos).ne' (mul_pos hupos hCpos).ne',
        Real.log_mul hcpos.ne' hUpos.ne', Real.log_mul hupos.ne' hCpos.ne']
      ring
  have hsum_c : ∀ j, ∑ x : α, (if u j x ≤ 0 then 0 else -u j x * Real.log (c j)) =
      if c j ≤ 0 then 0 else -c j * Real.log (c j) := by
    intro j
    by_cases hcj : c j ≤ 0
    · have h0 : c j = 0 := le_antisymm hcj (hc j)
      rw [if_pos hcj]
      apply sum_eq_zero; intro x _
      have : u j x = 0 := le_antisymm
        ((single_le_sum (fun x' _ => hu j x') (mem_univ x)).trans h0.le) (hu j x)
      simp [this]
    · rw [if_neg hcj]
      have hEq : ∀ x, (if u j x ≤ 0 then 0 else -u j x * Real.log (c j)) = -u j x * Real.log (c j) := by
        intro x; split_ifs with h
        · have : u j x = 0 := le_antisymm h (hu j x); simp [this]
        · rfl
      simp_rw [hEq, neg_mul, Finset.sum_neg_distrib, ← sum_mul]; rfl
  have hsum_U : ∀ x, ∑ j : ι, (if u j x ≤ 0 then 0 else -u j x * Real.log (U x)) =
      if U x ≤ 0 then 0 else -U x * Real.log (U x) := by
    intro x
    by_cases hUx : U x ≤ 0
    · have h0 : U x = 0 := le_antisymm hUx (hU x)
      rw [if_pos hUx]
      apply sum_eq_zero; intro j _
      have : u j x = 0 := le_antisymm
        ((single_le_sum (fun j' _ => hu j' x) (mem_univ j)).trans h0.le) (hu j x)
      simp [this]
    · rw [if_neg hUx]
      have hEq : ∀ j, (if u j x ≤ 0 then 0 else -u j x * Real.log (U x)) = -u j x * Real.log (U x) := by
        intro j; split_ifs with h
        · have : u j x = 0 := le_antisymm h (hu j x); simp [this]
        · rfl
      simp_rw [hEq, neg_mul, Finset.sum_neg_distrib, ← sum_mul]; rfl
  have hsum_C : ∑ j : ι, ∑ x : α, (if u j x ≤ 0 then 0 else -u j x * Real.log C) = -C * Real.log C := by
    have hEq : ∀ j x, (if u j x ≤ 0 then 0 else -u j x * Real.log C) = -u j x * Real.log C := by
      intro j x; split_ifs with h
      · have : u j x = 0 := le_antisymm h (hu j x); simp [this]
      · rfl
    simp_rw [hEq, neg_mul, Finset.sum_neg_distrib, ← sum_mul]
    rfl
  have hconv : ∀ p : ℝ, Real.log 2 * negPLogP p = if p ≤ 0 then 0 else -p * Real.log p := fun p => by
    unfold negPLogP log2
    split_ifs
    · ring
    · field_simp [hlog2.ne']
  have hmul_le : Real.log 2 * (∑ j : ι, (∑ x : α, negPLogP (u j x) - negPLogP (c j))) ≤
      Real.log 2 * (∑ x : α, negPLogP (U x) - negPLogP C) := by
    simp_rw [mul_sum, mul_sub, mul_sum, hconv]
    rw [if_neg (not_le.mpr hCpos)]
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib] at hsum_le
    rw [hsum_C] at hsum_le
    simp_rw [hsum_c] at hsum_le
    have hswap : ∑ j : ι, ∑ x : α, (if u j x ≤ 0 then 0 else -u j x * Real.log (U x)) =
        ∑ x : α, if U x ≤ 0 then 0 else -U x * Real.log (U x) := by
      rw [sum_comm]; exact sum_congr rfl fun x _ => hsum_U x
    rw [hswap] at hsum_le
    rw [Finset.sum_sub_distrib]
    linarith
  exact le_of_mul_le_mul_left hmul_le hlog2

/-- `residualEntropy P` is separately concave in `a` and `b`. -/
lemma residualEntropy_isSepConcave (P : ProbDist (X × Y)) :
    IsSepConcave (residualEntropy P) := by
  constructor
  · -- Concave in `a`
    intro a b m v child hbary
    -- Split `B(s) = H_1(s) + H_2(s)` where `H_2(a', b)` is linear in `a'` and `H_1(a', b)` is concave in `a'`
    have h2 : ∀ a' : ProbDist X,
        (∑ x : X, ∑ y : Y, negPLogP (likelihoodTable P a' b x y)) -
          (∑ x : X, negPLogP (rowMass P a' b x)) =
        ∑ x : X, a'.pmf x *
          ((∑ y : Y, negPLogP (P.pmf (x, y) * b.pmf y)) - negPLogP (∑ y : Y, P.pmf (x, y) * b.pmf y)) := by
      intro a'
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      have hrow : rowMass P a' b x = a'.pmf x * ∑ y : Y, P.pmf (x, y) * b.pmf y := by
        unfold rowMass likelihoodTable
        rw [mul_sum]
        refine sum_congr rfl fun y _ => by ring
      rw [hrow, negPLogP_mul_nonneg (a'.nonneg x)
        (sum_nonneg fun y _ => mul_nonneg (P.nonneg (x, y)) (b.nonneg y))]
      have hterm : ∀ y, negPLogP (likelihoodTable P a' b x y) =
          a'.pmf x * negPLogP (P.pmf (x, y) * b.pmf y) + (P.pmf (x, y) * b.pmf y) * negPLogP (a'.pmf x) := by
        intro y
        have hEq : likelihoodTable P a' b x y = a'.pmf x * (P.pmf (x, y) * b.pmf y) := by
          unfold likelihoodTable; ring
        rw [hEq, negPLogP_mul_nonneg (a'.nonneg x) (mul_nonneg (P.nonneg (x, y)) (b.nonneg y))]
      simp_rw [hterm, sum_add_distrib, ← mul_sum, ← sum_mul]
      ring
    have h2_lin : ∑ j, v.pmf j * ((∑ x, ∑ y, negPLogP (likelihoodTable P (child j) b x y)) -
        ∑ x, negPLogP (rowMass P (child j) b x)) =
      (∑ x, ∑ y, negPLogP (likelihoodTable P a b x y)) - ∑ x, negPLogP (rowMass P a b x) := by
      simp_rw [h2, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp_rw [← mul_assoc, ← sum_mul, hbary x]
    -- Now `H_1` is concave by `condEntropy_unnorm_concave` for each `y`
    have h1_conc : ∑ j, v.pmf j * ((∑ x, ∑ y, negPLogP (likelihoodTable P (child j) b x y)) -
        ∑ y, negPLogP (colMass P (child j) b y)) ≤
      (∑ x, ∑ y, negPLogP (likelihoodTable P a b x y)) - ∑ y, negPLogP (colMass P a b y) := by
      -- For each `y`, scale by `v.pmf j`
      have hy : ∀ y : Y,
          ∑ j : Fin (m + 1), v.pmf j * (∑ x : X, negPLogP (likelihoodTable P (child j) b x y) -
            negPLogP (colMass P (child j) b y)) ≤
          ∑ x : X, negPLogP (likelihoodTable P a b x y) - negPLogP (colMass P a b y) := by
        intro y
        have hscale : ∀ j : Fin (m + 1),
            v.pmf j * (∑ x : X, negPLogP (likelihoodTable P (child j) b x y) -
              negPLogP (colMass P (child j) b y)) =
            ∑ x : X, negPLogP (v.pmf j * likelihoodTable P (child j) b x y) -
              negPLogP (∑ x : X, v.pmf j * likelihoodTable P (child j) b x y) := by
          intro j
          rw [← mul_sum]
          have hcol : ∑ x : X, likelihoodTable P (child j) b x y = colMass P (child j) b y := rfl
          rw [hcol, negPLogP_mul_nonneg (v.nonneg j) (colMass_nonneg P (child j) b y)]
          have ht : ∀ x, negPLogP (v.pmf j * likelihoodTable P (child j) b x y) =
              v.pmf j * negPLogP (likelihoodTable P (child j) b x y) +
                likelihoodTable P (child j) b x y * negPLogP (v.pmf j) := fun x =>
            negPLogP_mul_nonneg (v.nonneg j) (likelihoodTable_nonneg P (child j) b x y)
          simp_rw [ht, sum_add_distrib, ← mul_sum, ← sum_mul]
          rw [hcol]; ring
        simp_rw [hscale]
        have hconc := condEntropy_unnorm_concave
          (fun j x => v.pmf j * likelihoodTable P (child j) b x y)
          (fun j x => mul_nonneg (v.nonneg j) (likelihoodTable_nonneg P (child j) b x y))
        have hsum_x : ∀ x, ∑ j, v.pmf j * likelihoodTable P (child j) b x y =
            likelihoodTable P a b x y := fun x => by
          unfold likelihoodTable
          calc ∑ j, v.pmf j * (P.pmf (x, y) * (child j).pmf x * b.pmf y)
              = (∑ j, v.pmf j * (child j).pmf x) * (P.pmf (x, y) * b.pmf y) := by
                rw [sum_mul]; refine sum_congr rfl fun j _ => by ring
            _ = a.pmf x * (P.pmf (x, y) * b.pmf y) := by rw [hbary x]
            _ = _ := by ring
        have hsum_all : ∑ j, ∑ x, v.pmf j * likelihoodTable P (child j) b x y = colMass P a b y := by
          rw [sum_comm]; simp_rw [hsum_x]; rfl
        simp_rw [hsum_x] at hconc
        rw [hsum_all] at hconc
        exact hconc
      have hL : ∑ j, v.pmf j * ((∑ x, ∑ y, negPLogP (likelihoodTable P (child j) b x y)) -
          ∑ y, negPLogP (colMass P (child j) b y)) =
        ∑ y, ∑ j, v.pmf j * (∑ x, negPLogP (likelihoodTable P (child j) b x y) -
          negPLogP (colMass P (child j) b y)) := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm (s := univ) (t := univ) (f := fun x y => negPLogP (likelihoodTable P (child j) b x y)),
          ← sum_sub_distrib, mul_sum]
      have hR : (∑ x, ∑ y, negPLogP (likelihoodTable P a b x y)) - ∑ y, negPLogP (colMass P a b y) =
          ∑ y, (∑ x, negPLogP (likelihoodTable P a b x y) - negPLogP (colMass P a b y)) := by
        rw [sum_comm, ← sum_sub_distrib]
      rw [hL, hR]
      exact sum_le_sum fun y _ => hy y
    have hB : ∀ a' : ProbDist X, residualEntropy P a' b =
        ((∑ x, ∑ y, negPLogP (likelihoodTable P a' b x y)) - ∑ y, negPLogP (colMass P a' b y)) +
        ((∑ x, ∑ y, negPLogP (likelihoodTable P a' b x y)) - ∑ x, negPLogP (rowMass P a' b x)) := by
      intro a'; unfold residualEntropy; ring
    simp_rw [hB, mul_add, sum_add_distrib]
    linarith
  · -- Concave in `b` (symmetric)
    intro a b m v child hbary
    have h1 : ∀ b' : ProbDist Y,
        (∑ x : X, ∑ y : Y, negPLogP (likelihoodTable P a b' x y)) -
          (∑ y : Y, negPLogP (colMass P a b' y)) =
        ∑ y : Y, b'.pmf y *
          ((∑ x : X, negPLogP (P.pmf (x, y) * a.pmf x)) - negPLogP (∑ x : X, P.pmf (x, y) * a.pmf x)) := by
      intro b'
      rw [sum_comm, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      have hcol : colMass P a b' y = b'.pmf y * ∑ x : X, P.pmf (x, y) * a.pmf x := by
        unfold colMass likelihoodTable
        rw [mul_sum]
        refine sum_congr rfl fun x _ => by ring
      rw [hcol, negPLogP_mul_nonneg (b'.nonneg y)
        (sum_nonneg fun x _ => mul_nonneg (P.nonneg (x, y)) (a.nonneg x))]
      have hterm : ∀ x, negPLogP (likelihoodTable P a b' x y) =
          b'.pmf y * negPLogP (P.pmf (x, y) * a.pmf x) + (P.pmf (x, y) * a.pmf x) * negPLogP (b'.pmf y) := by
        intro x
        have hEq : likelihoodTable P a b' x y = b'.pmf y * (P.pmf (x, y) * a.pmf x) := by
          unfold likelihoodTable; ring
        rw [hEq, negPLogP_mul_nonneg (b'.nonneg y) (mul_nonneg (P.nonneg (x, y)) (a.nonneg x))]
      simp_rw [hterm, sum_add_distrib, ← mul_sum, ← sum_mul]
      ring
    have h1_lin : ∑ j, v.pmf j * ((∑ x, ∑ y, negPLogP (likelihoodTable P a (child j) x y)) -
        ∑ y, negPLogP (colMass P a (child j) y)) =
      (∑ x, ∑ y, negPLogP (likelihoodTable P a b x y)) - ∑ y, negPLogP (colMass P a b y) := by
      simp_rw [h1, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      simp_rw [← mul_assoc, ← sum_mul, hbary y]
    have h2_conc : ∑ j, v.pmf j * ((∑ x, ∑ y, negPLogP (likelihoodTable P a (child j) x y)) -
        ∑ x, negPLogP (rowMass P a (child j) x)) ≤
      (∑ x, ∑ y, negPLogP (likelihoodTable P a b x y)) - ∑ x, negPLogP (rowMass P a b x) := by
      have hx : ∀ x : X,
          ∑ j : Fin (m + 1), v.pmf j * (∑ y : Y, negPLogP (likelihoodTable P a (child j) x y) -
            negPLogP (rowMass P a (child j) x)) ≤
          ∑ y : Y, negPLogP (likelihoodTable P a b x y) - negPLogP (rowMass P a b x) := by
        intro x
        have hscale : ∀ j : Fin (m + 1),
            v.pmf j * (∑ y : Y, negPLogP (likelihoodTable P a (child j) x y) -
              negPLogP (rowMass P a (child j) x)) =
            ∑ y : Y, negPLogP (v.pmf j * likelihoodTable P a (child j) x y) -
              negPLogP (∑ y : Y, v.pmf j * likelihoodTable P a (child j) x y) := by
          intro j
          rw [← mul_sum]
          have hrow : ∑ y : Y, likelihoodTable P a (child j) x y = rowMass P a (child j) x := rfl
          rw [hrow, negPLogP_mul_nonneg (v.nonneg j) (rowMass_nonneg P a (child j) x)]
          have ht : ∀ y, negPLogP (v.pmf j * likelihoodTable P a (child j) x y) =
              v.pmf j * negPLogP (likelihoodTable P a (child j) x y) +
                likelihoodTable P a (child j) x y * negPLogP (v.pmf j) := fun y =>
            negPLogP_mul_nonneg (v.nonneg j) (likelihoodTable_nonneg P a (child j) x y)
          simp_rw [ht, sum_add_distrib, ← mul_sum, ← sum_mul]
          rw [hrow]; ring
        simp_rw [hscale]
        have hconc := condEntropy_unnorm_concave
          (fun j y => v.pmf j * likelihoodTable P a (child j) x y)
          (fun j y => mul_nonneg (v.nonneg j) (likelihoodTable_nonneg P a (child j) x y))
        have hsum_y : ∀ y, ∑ j, v.pmf j * likelihoodTable P a (child j) x y =
            likelihoodTable P a b x y := fun y => by
          unfold likelihoodTable
          calc ∑ j, v.pmf j * (P.pmf (x, y) * a.pmf x * (child j).pmf y)
              = (∑ j, v.pmf j * (child j).pmf y) * (P.pmf (x, y) * a.pmf x) := by
                rw [sum_mul]; refine sum_congr rfl fun j _ => by ring
            _ = b.pmf y * (P.pmf (x, y) * a.pmf x) := by rw [hbary y]
            _ = _ := by ring
        have hsum_all : ∑ j, ∑ y, v.pmf j * likelihoodTable P a (child j) x y = rowMass P a b x := by
          rw [sum_comm]; simp_rw [hsum_y]; rfl
        simp_rw [hsum_y] at hconc
        rw [hsum_all] at hconc
        exact hconc
      have hL : ∑ j, v.pmf j * ((∑ x, ∑ y, negPLogP (likelihoodTable P a (child j) x y)) -
          ∑ x, negPLogP (rowMass P a (child j) x)) =
        ∑ x, ∑ j, v.pmf j * (∑ y, negPLogP (likelihoodTable P a (child j) x y) -
          negPLogP (rowMass P a (child j) x)) := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [← sum_sub_distrib, mul_sum]
      have hR : (∑ x, ∑ y, negPLogP (likelihoodTable P a b x y)) - ∑ x, negPLogP (rowMass P a b x) =
          ∑ x, (∑ y, negPLogP (likelihoodTable P a b x y) - negPLogP (rowMass P a b x)) := by
        rw [← sum_sub_distrib]
      rw [hL, hR]
      exact sum_le_sum fun x _ => hx x
    have hB : ∀ b' : ProbDist Y, residualEntropy P a b' =
        ((∑ x, ∑ y, negPLogP (likelihoodTable P a b' x y)) - ∑ y, negPLogP (colMass P a b' y)) +
        ((∑ x, ∑ y, negPLogP (likelihoodTable P a b' x y)) - ∑ x, negPLogP (rowMass P a b' x)) := by
      intro b'; unfold residualEntropy; ring
    simp_rw [hB, mul_add, sum_add_distrib]
    linarith

lemma treeResidualEntropy_le_parent (P : ProbDist (X × Y)) :
    ∀ {q : ℕ} {turn : Bool} (a : ProbDist X) (b : ProbDist Y) (π : AltTree X Y q turn),
      treeResidualEntropy P a b π ≤ residualEntropy P a b
  | 0, _, a, b, .leaf _ _ _ => le_rfl
  | q + 1, true, a, b, .nodeA m K next => by
    unfold treeResidualEntropy
    let v : ProbDist (Fin (m + 1)) :=
      { pmf := splitWeight a K, nonneg := splitWeight_nonneg a K, sum_one := splitWeight_sum_one a K }
    calc ∑ j, splitWeight a K j * treeResidualEntropy P (splitPosterior a K j) b (next j)
        ≤ ∑ j, v.pmf j * residualEntropy P (splitPosterior a K j) b :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (treeResidualEntropy_le_parent P _ _ (next j)) (v.nonneg j)
      _ ≤ residualEntropy P a b :=
          (residualEntropy_isSepConcave P).1 a b m v (splitPosterior a K) (splitPosterior_barycenter a K)
  | q + 1, false, a, b, .nodeB m K next => by
    unfold treeResidualEntropy
    let v : ProbDist (Fin (m + 1)) :=
      { pmf := splitWeight b K, nonneg := splitWeight_nonneg b K, sum_one := splitWeight_sum_one b K }
    calc ∑ j, splitWeight b K j * treeResidualEntropy P a (splitPosterior b K j) (next j)
        ≤ ∑ j, v.pmf j * residualEntropy P a (splitPosterior b K j) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (treeResidualEntropy_le_parent P _ _ (next j)) (v.nonneg j)
      _ ≤ residualEntropy P a b :=
          (residualEntropy_isSepConcave P).2 a b m v (splitPosterior b K) (splitPosterior_barycenter b K)

lemma totalMass_uniform [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y)) :
    totalMass P ProbDist.uniform ProbDist.uniform = 1 / (Fintype.card X * Fintype.card Y : ℝ) := by
  unfold totalMass likelihoodTable ProbDist.uniform
  dsimp only
  have h : ∀ x : X, ∀ y : Y,
      P.pmf (x, y) * (1 / (Fintype.card X : ℝ)) * (1 / (Fintype.card Y : ℝ)) =
      P.pmf (x, y) * (1 / (Fintype.card X * Fintype.card Y : ℝ)) := fun x y => by ring
  simp_rw [h, ← sum_mul]
  rw [← Fintype.sum_prod_type, P.sum_one, one_mul]

lemma residualEntropy_uniform [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y)) :
    (Fintype.card X * Fintype.card Y : ℝ) * residualEntropy P ProbDist.uniform ProbDist.uniform =
      cutSetConstant P := by
  have hKpos : 0 < (Fintype.card X * Fintype.card Y : ℝ) := by
    exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hZ : 0 < totalMass P ProbDist.uniform ProbDist.uniform := by
    rw [totalMass_uniform]; exact div_pos one_pos hKpos
  rw [residualEntropy_eq_Z_mul_cutSet P ProbDist.uniform ProbDist.uniform hZ]
  have hnorm : normalizedTable P ProbDist.uniform ProbDist.uniform hZ = P := by
    cases P with | mk pmf nonneg sum_one =>
    unfold normalizedTable
    congr 1
    funext ⟨x, y⟩
    have htm := totalMass_uniform (ProbDist.mk pmf nonneg sum_one)
    change likelihoodTable { pmf := pmf, nonneg := nonneg, sum_one := sum_one }
        ProbDist.uniform ProbDist.uniform x y /
        totalMass { pmf := pmf, nonneg := nonneg, sum_one := sum_one }
        ProbDist.uniform ProbDist.uniform = pmf (x, y)
    rw [htm]
    dsimp only [likelihoodTable, ProbDist.uniform]
    have hXne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hYne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hXne, hYne]
  rw [hnorm, totalMass_uniform]
  field_simp [hKpos.ne']

lemma treeRate_nonneg [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    {q : ℕ} {turn : Bool} (π : AltTree X Y q turn) : 0 ≤ treeRate P π := by
  unfold treeRate
  have hK : 0 ≤ (Fintype.card X * Fintype.card Y : ℝ) := by positivity
  have hle := mul_le_mul_of_nonneg_left
    (treeResidualEntropy_le_parent P ProbDist.uniform ProbDist.uniform π) hK
  rw [residualEntropy_uniform] at hle
  linarith

lemma treeDist1Unnorm_nonneg (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (hd₁ : ∀ x x', 0 ≤ d₁ x x') :
    ∀ {q : ℕ} {turn : Bool} (a : ProbDist X) (b : ProbDist Y) (π : AltTree X Y q turn),
      0 ≤ treeDist1Unnorm P d₁ a b π
  | 0, _, a, b, .leaf _ φ₁ _ =>
    sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (likelihoodTable_nonneg P a b x y) (hd₁ x (φ₁ y))
  | _ + 1, true, a, b, .nodeA _ K next =>
    sum_nonneg fun j _ => mul_nonneg (splitWeight_nonneg a K j)
      (treeDist1Unnorm_nonneg P d₁ hd₁ _ _ (next j))
  | _ + 1, false, a, b, .nodeB _ K next =>
    sum_nonneg fun j _ => mul_nonneg (splitWeight_nonneg b K j)
      (treeDist1Unnorm_nonneg P d₁ hd₁ _ _ (next j))

lemma treeDist2Unnorm_nonneg (P : ProbDist (X × Y)) (d₂ : Y → Y → ℝ) (hd₂ : ∀ y y', 0 ≤ d₂ y y') :
    ∀ {q : ℕ} {turn : Bool} (a : ProbDist X) (b : ProbDist Y) (π : AltTree X Y q turn),
      0 ≤ treeDist2Unnorm P d₂ a b π
  | 0, _, a, b, .leaf _ _ φ₂ =>
    sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (likelihoodTable_nonneg P a b x y) (hd₂ y (φ₂ x))
  | _ + 1, true, a, b, .nodeA _ K next =>
    sum_nonneg fun j _ => mul_nonneg (splitWeight_nonneg a K j)
      (treeDist2Unnorm_nonneg P d₂ hd₂ _ _ (next j))
  | _ + 1, false, a, b, .nodeB _ K next =>
    sum_nonneg fun j _ => mul_nonneg (splitWeight_nonneg b K j)
      (treeDist2Unnorm_nonneg P d₂ hd₂ _ _ (next j))

lemma protocolCosts_nonneg [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hd₁ : ∀ x x', 0 ≤ d₁ x x') (hd₂ : ∀ y y', 0 ≤ d₂ y y')
    (q : ℕ) (turn : Bool) :
    ∀ p ∈ protocolCosts P d₁ d₂ q turn, 0 ≤ p := by
  rintro _ ⟨π, rfl⟩
  exact ⟨treeRate_nonneg P π,
    mul_nonneg (by positivity) (treeDist1Unnorm_nonneg P d₁ hd₁ _ _ π),
    mul_nonneg (by positivity) (treeDist2Unnorm_nonneg P d₂ hd₂ _ _ π)⟩

/-- Mixing two `(q + 1)`-round trees starting at the same terminal with weights `(α, β)`
(`α, β ≥ 0`, `α + β = 1`) uses zero extra rounds by prepending an independent bit to round 1. -/
theorem protocolCosts_convex [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) (q : ℕ) (turn : Bool) :
    Convex ℝ (protocolCosts P d₁ d₂ (q + 1) turn) := by
  rintro _ ⟨π₁, rfl⟩ _ ⟨π₂, rfl⟩ α β hα hβ hαβ
  cases turn with
  | true =>
    cases π₁ with | nodeA m₁ K₁ next₁ =>
    cases π₂ with | nodeA m₂ K₂ next₂ =>
    -- Combine message alphabets `Fin (m₁ + 1) ⊕ Fin (m₂ + 1)` into `Fin (m₁ + m₂ + 2)`
    let e : Fin (m₁ + m₂ + 2) ≃ Fin (m₁ + 1) ⊕ Fin (m₂ + 1) :=
      (finCongr (by omega : m₁ + m₂ + 2 = (m₁ + 1) + (m₂ + 1))).trans finSumFinEquiv.symm
    let K : X → ProbDist (Fin (m₁ + m₂ + 2)) := fun x =>
      { pmf := fun k => match e k with
          | Sum.inl i => α * (K₁ x).pmf i
          | Sum.inr j => β * (K₂ x).pmf j
        nonneg := fun k => by
          cases e k with
          | inl i => exact mul_nonneg hα ((K₁ x).nonneg i)
          | inr j => exact mul_nonneg hβ ((K₂ x).nonneg j)
        sum_one := by
          trans ∑ s : Fin (m₁ + 1) ⊕ Fin (m₂ + 1),
            match s with | Sum.inl i => α * (K₁ x).pmf i | Sum.inr j => β * (K₂ x).pmf j
          · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
          · rw [Fintype.sum_sum_type, ← mul_sum, ← mul_sum, (K₁ x).sum_one, (K₂ x).sum_one]
            linarith }
    let next : Fin (m₁ + m₂ + 2) → AltTree X Y q false := fun k =>
      match e k with | Sum.inl i => next₁ i | Sum.inr j => next₂ j
    refine ⟨.nodeA (m₁ + m₂ + 1) K next, ?_⟩
    -- Helper: for any function `F : ProbDist X → AltTree X Y q false → ℝ`, the weighted sum mixes linearly
    have hmix : ∀ (F : ProbDist X → AltTree X Y q false → ℝ),
        ∑ k, splitWeight ProbDist.uniform K k * F (splitPosterior ProbDist.uniform K k) (next k) =
        α * (∑ i, splitWeight ProbDist.uniform K₁ i * F (splitPosterior ProbDist.uniform K₁ i) (next₁ i)) +
        β * (∑ j, splitWeight ProbDist.uniform K₂ j * F (splitPosterior ProbDist.uniform K₂ j) (next₂ j)) := by
      intro F
      have hterm : ∀ k : Fin (m₁ + m₂ + 2),
          splitWeight ProbDist.uniform K k * F (splitPosterior ProbDist.uniform K k) (next k) =
          match e k with
          | Sum.inl i => α * (splitWeight ProbDist.uniform K₁ i * F (splitPosterior ProbDist.uniform K₁ i) (next₁ i))
          | Sum.inr j => β * (splitWeight ProbDist.uniform K₂ j * F (splitPosterior ProbDist.uniform K₂ j) (next₂ j)) := by
        intro k
        dsimp only [next]
        cases he : e k with
        | inl i =>
          have hw : splitWeight ProbDist.uniform K k = α * splitWeight ProbDist.uniform K₁ i := by
            unfold splitWeight; simp only [K, he, mul_left_comm, ← mul_sum]
          rw [hw]
          by_cases h0 : α * splitWeight ProbDist.uniform K₁ i = 0
          · rw [h0, zero_mul]
            rcases mul_eq_zero.mp h0 with rfl | h1
            · simp
            · simp [h1]
          · have hαp : 0 < α := lt_of_le_of_ne hα (fun h => h0 (by simp [← h]))
            have hw1 : 0 < splitWeight ProbDist.uniform K₁ i :=
              lt_of_le_of_ne (splitWeight_nonneg _ _ _) (fun h => h0 (by simp [← h]))
            have hpost : splitPosterior ProbDist.uniform K k = splitPosterior ProbDist.uniform K₁ i := by
              have hpos : 0 < splitWeight ProbDist.uniform K k := by rw [hw]; exact mul_pos hαp hw1
              unfold splitPosterior
              rw [dif_pos hpos, dif_pos hw1]
              congr 1; funext x
              simp only [K, he, hw]
              field_simp [hαp.ne', hw1.ne']
            rw [hpost]; ring
        | inr j =>
          have hw : splitWeight ProbDist.uniform K k = β * splitWeight ProbDist.uniform K₂ j := by
            unfold splitWeight; simp only [K, he, mul_left_comm, ← mul_sum]
          rw [hw]
          by_cases h0 : β * splitWeight ProbDist.uniform K₂ j = 0
          · rw [h0, zero_mul]
            rcases mul_eq_zero.mp h0 with rfl | h1
            · simp
            · simp [h1]
          · have hβp : 0 < β := lt_of_le_of_ne hβ (fun h => h0 (by simp [← h]))
            have hw2 : 0 < splitWeight ProbDist.uniform K₂ j :=
              lt_of_le_of_ne (splitWeight_nonneg _ _ _) (fun h => h0 (by simp [← h]))
            have hpost : splitPosterior ProbDist.uniform K k = splitPosterior ProbDist.uniform K₂ j := by
              have hpos : 0 < splitWeight ProbDist.uniform K k := by rw [hw]; exact mul_pos hβp hw2
              unfold splitPosterior
              rw [dif_pos hpos, dif_pos hw2]
              congr 1; funext x
              simp only [K, he, hw]
              field_simp [hβp.ne', hw2.ne']
            rw [hpost]; ring
      simp_rw [hterm]
      trans ∑ s : Fin (m₁ + 1) ⊕ Fin (m₂ + 1),
        match s with
        | Sum.inl i => α * (splitWeight ProbDist.uniform K₁ i * F (splitPosterior ProbDist.uniform K₁ i) (next₁ i))
        | Sum.inr j => β * (splitWeight ProbDist.uniform K₂ j * F (splitPosterior ProbDist.uniform K₂ j) (next₂ j))
      · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      · rw [Fintype.sum_sum_type, ← mul_sum, ← mul_sum]
    have hR := hmix (fun a π => treeResidualEntropy P a ProbDist.uniform π)
    have hD1 := hmix (fun a π => treeDist1Unnorm P d₁ a ProbDist.uniform π)
    have hD2 := hmix (fun a π => treeDist2Unnorm P d₂ a ProbDist.uniform π)
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · simp only [treeRate, treeResidualEntropy]; rw [hR]
      have hC : cutSetConstant P = (α + β) * cutSetConstant P := by rw [hαβ, one_mul]
      linarith
    · simp only [treeDist1, treeDist1Unnorm]; rw [hD1]; ring
    · simp only [treeDist2, treeDist2Unnorm]; rw [hD2]; ring
  | false =>
    cases π₁ with | nodeB m₁ K₁ next₁ =>
    cases π₂ with | nodeB m₂ K₂ next₂ =>
    let e : Fin (m₁ + m₂ + 2) ≃ Fin (m₁ + 1) ⊕ Fin (m₂ + 1) :=
      (finCongr (by omega : m₁ + m₂ + 2 = (m₁ + 1) + (m₂ + 1))).trans finSumFinEquiv.symm
    let K : Y → ProbDist (Fin (m₁ + m₂ + 2)) := fun y =>
      { pmf := fun k => match e k with
          | Sum.inl i => α * (K₁ y).pmf i
          | Sum.inr j => β * (K₂ y).pmf j
        nonneg := fun k => by
          cases e k with
          | inl i => exact mul_nonneg hα ((K₁ y).nonneg i)
          | inr j => exact mul_nonneg hβ ((K₂ y).nonneg j)
        sum_one := by
          trans ∑ s : Fin (m₁ + 1) ⊕ Fin (m₂ + 1),
            match s with | Sum.inl i => α * (K₁ y).pmf i | Sum.inr j => β * (K₂ y).pmf j
          · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
          · rw [Fintype.sum_sum_type, ← mul_sum, ← mul_sum, (K₁ y).sum_one, (K₂ y).sum_one]
            linarith }
    let next : Fin (m₁ + m₂ + 2) → AltTree X Y q true := fun k =>
      match e k with | Sum.inl i => next₁ i | Sum.inr j => next₂ j
    refine ⟨.nodeB (m₁ + m₂ + 1) K next, ?_⟩
    have hmix : ∀ (F : ProbDist Y → AltTree X Y q true → ℝ),
        ∑ k, splitWeight ProbDist.uniform K k * F (splitPosterior ProbDist.uniform K k) (next k) =
        α * (∑ i, splitWeight ProbDist.uniform K₁ i * F (splitPosterior ProbDist.uniform K₁ i) (next₁ i)) +
        β * (∑ j, splitWeight ProbDist.uniform K₂ j * F (splitPosterior ProbDist.uniform K₂ j) (next₂ j)) := by
      intro F
      have hterm : ∀ k : Fin (m₁ + m₂ + 2),
          splitWeight ProbDist.uniform K k * F (splitPosterior ProbDist.uniform K k) (next k) =
          match e k with
          | Sum.inl i => α * (splitWeight ProbDist.uniform K₁ i * F (splitPosterior ProbDist.uniform K₁ i) (next₁ i))
          | Sum.inr j => β * (splitWeight ProbDist.uniform K₂ j * F (splitPosterior ProbDist.uniform K₂ j) (next₂ j)) := by
        intro k
        dsimp only [next]
        cases he : e k with
        | inl i =>
          have hw : splitWeight ProbDist.uniform K k = α * splitWeight ProbDist.uniform K₁ i := by
            unfold splitWeight; simp only [K, he, mul_left_comm, ← mul_sum]
          rw [hw]
          by_cases h0 : α * splitWeight ProbDist.uniform K₁ i = 0
          · rw [h0, zero_mul]
            rcases mul_eq_zero.mp h0 with rfl | h1
            · simp
            · simp [h1]
          · have hαp : 0 < α := lt_of_le_of_ne hα (fun h => h0 (by simp [← h]))
            have hw1 : 0 < splitWeight ProbDist.uniform K₁ i :=
              lt_of_le_of_ne (splitWeight_nonneg _ _ _) (fun h => h0 (by simp [← h]))
            have hpost : splitPosterior ProbDist.uniform K k = splitPosterior ProbDist.uniform K₁ i := by
              have hpos : 0 < splitWeight ProbDist.uniform K k := by rw [hw]; exact mul_pos hαp hw1
              unfold splitPosterior
              rw [dif_pos hpos, dif_pos hw1]
              congr 1; funext y
              simp only [K, he, hw]
              field_simp [hαp.ne', hw1.ne']
            rw [hpost]; ring
        | inr j =>
          have hw : splitWeight ProbDist.uniform K k = β * splitWeight ProbDist.uniform K₂ j := by
            unfold splitWeight; simp only [K, he, mul_left_comm, ← mul_sum]
          rw [hw]
          by_cases h0 : β * splitWeight ProbDist.uniform K₂ j = 0
          · rw [h0, zero_mul]
            rcases mul_eq_zero.mp h0 with rfl | h1
            · simp
            · simp [h1]
          · have hβp : 0 < β := lt_of_le_of_ne hβ (fun h => h0 (by simp [← h]))
            have hw2 : 0 < splitWeight ProbDist.uniform K₂ j :=
              lt_of_le_of_ne (splitWeight_nonneg _ _ _) (fun h => h0 (by simp [← h]))
            have hpost : splitPosterior ProbDist.uniform K k = splitPosterior ProbDist.uniform K₂ j := by
              have hpos : 0 < splitWeight ProbDist.uniform K k := by rw [hw]; exact mul_pos hβp hw2
              unfold splitPosterior
              rw [dif_pos hpos, dif_pos hw2]
              congr 1; funext y
              simp only [K, he, hw]
              field_simp [hβp.ne', hw2.ne']
            rw [hpost]; ring
      simp_rw [hterm]
      trans ∑ s : Fin (m₁ + 1) ⊕ Fin (m₂ + 1),
        match s with
        | Sum.inl i => α * (splitWeight ProbDist.uniform K₁ i * F (splitPosterior ProbDist.uniform K₁ i) (next₁ i))
        | Sum.inr j => β * (splitWeight ProbDist.uniform K₂ j * F (splitPosterior ProbDist.uniform K₂ j) (next₂ j))
      · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      · rw [Fintype.sum_sum_type, ← mul_sum, ← mul_sum]
    have hR := hmix (fun b π => treeResidualEntropy P ProbDist.uniform b π)
    have hD1 := hmix (fun b π => treeDist1Unnorm P d₁ ProbDist.uniform b π)
    have hD2 := hmix (fun b π => treeDist2Unnorm P d₂ ProbDist.uniform b π)
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · simp only [treeRate, treeResidualEntropy]; rw [hR]
      have hC : cutSetConstant P = (α + β) * cutSetConstant P := by rw [hαβ, one_mul]
      linarith
    · simp only [treeDist1, treeDist1Unnorm]; rw [hD1]; ring
    · simp only [treeDist2, treeDist2Unnorm]; rw [hD2]; ring

/-- Pad a `q`-round tree with one dummy constant message at the end to get a `(q + 1)`-round tree
with identical rate and distortions. -/
noncomputable def padAltTree : ∀ {q : ℕ} {turn : Bool}, AltTree X Y q turn → AltTree X Y (q + 1) turn
  | 0, true, .leaf _ φ₁ φ₂ =>
      .nodeA 0 (fun _ => ProbDist.uniform) (fun _ => .leaf false φ₁ φ₂)
  | 0, false, .leaf _ φ₁ φ₂ =>
      .nodeB 0 (fun _ => ProbDist.uniform) (fun _ => .leaf true φ₁ φ₂)
  | _ + 1, true, .nodeA m K next => .nodeA m K (fun j => padAltTree (next j))
  | _ + 1, false, .nodeB m K next => .nodeB m K (fun j => padAltTree (next j))

lemma splitPosterior_uniform_zero {α : Type*} [Fintype α] (a : ProbDist α) :
    splitPosterior a (fun _ => (ProbDist.uniform : ProbDist (Fin 1))) 0 = a := by
  have hw : splitWeight a (fun _ => (ProbDist.uniform : ProbDist (Fin 1))) 0 = 1 := by
    unfold splitWeight ProbDist.uniform; simp [a.sum_one]
  unfold splitPosterior
  rw [dif_pos (by rw [hw]; norm_num)]
  cases a; congr 1; funext x; rw [hw]; simp [ProbDist.uniform]

lemma padAltTree_residualEntropy (P : ProbDist (X × Y)) :
    ∀ {q : ℕ} {turn : Bool} (a : ProbDist X) (b : ProbDist Y) (π : AltTree X Y q turn),
      treeResidualEntropy P a b (padAltTree π) = treeResidualEntropy P a b π
  | 0, true, a, b, .leaf _ _ _ => by
    change ∑ j : Fin 1, splitWeight a (fun _ => (ProbDist.uniform : ProbDist (Fin 1))) j *
      residualEntropy P (splitPosterior a (fun _ => ProbDist.uniform) j) b = residualEntropy P a b
    have hw : splitWeight a (fun _ => (ProbDist.uniform : ProbDist (Fin 1))) 0 = 1 := by
      unfold splitWeight ProbDist.uniform; simp [a.sum_one]
    rw [Fin.sum_univ_one, splitPosterior_uniform_zero, hw, one_mul]
  | 0, false, a, b, .leaf _ _ _ => by
    change ∑ j : Fin 1, splitWeight b (fun _ => (ProbDist.uniform : ProbDist (Fin 1))) j *
      residualEntropy P a (splitPosterior b (fun _ => ProbDist.uniform) j) = residualEntropy P a b
    have hw : splitWeight b (fun _ => (ProbDist.uniform : ProbDist (Fin 1))) 0 = 1 := by
      unfold splitWeight ProbDist.uniform; simp [b.sum_one]
    rw [Fin.sum_univ_one, splitPosterior_uniform_zero, hw, one_mul]
  | _ + 1, true, a, b, .nodeA _ K next => by
    unfold padAltTree treeResidualEntropy
    exact sum_congr rfl fun j _ => by rw [padAltTree_residualEntropy]
  | _ + 1, false, a, b, .nodeB _ K next => by
    unfold padAltTree treeResidualEntropy
    exact sum_congr rfl fun j _ => by rw [padAltTree_residualEntropy]

lemma padAltTree_dist1Unnorm (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) :
    ∀ {q : ℕ} {turn : Bool} (a : ProbDist X) (b : ProbDist Y) (π : AltTree X Y q turn),
      treeDist1Unnorm P d₁ a b (padAltTree π) = treeDist1Unnorm P d₁ a b π
  | 0, true, a, b, .leaf _ φ₁ _ => by
    change ∑ j : Fin 1, splitWeight a (fun _ => (ProbDist.uniform : ProbDist (Fin 1))) j *
      leafLoss1 P d₁ (splitPosterior a (fun _ => ProbDist.uniform) j) b φ₁ = leafLoss1 P d₁ a b φ₁
    have hw : splitWeight a (fun _ => (ProbDist.uniform : ProbDist (Fin 1))) 0 = 1 := by
      unfold splitWeight ProbDist.uniform; simp [a.sum_one]
    rw [Fin.sum_univ_one, splitPosterior_uniform_zero, hw, one_mul]
  | 0, false, a, b, .leaf _ φ₁ _ => by
    change ∑ j : Fin 1, splitWeight b (fun _ => (ProbDist.uniform : ProbDist (Fin 1))) j *
      leafLoss1 P d₁ a (splitPosterior b (fun _ => ProbDist.uniform) j) φ₁ = leafLoss1 P d₁ a b φ₁
    have hw : splitWeight b (fun _ => (ProbDist.uniform : ProbDist (Fin 1))) 0 = 1 := by
      unfold splitWeight ProbDist.uniform; simp [b.sum_one]
    rw [Fin.sum_univ_one, splitPosterior_uniform_zero, hw, one_mul]
  | _ + 1, true, a, b, .nodeA _ K next => by
    unfold padAltTree treeDist1Unnorm
    exact sum_congr rfl fun j _ => by rw [padAltTree_dist1Unnorm]
  | _ + 1, false, a, b, .nodeB _ K next => by
    unfold padAltTree treeDist1Unnorm
    exact sum_congr rfl fun j _ => by rw [padAltTree_dist1Unnorm]

lemma padAltTree_dist2Unnorm (P : ProbDist (X × Y)) (d₂ : Y → Y → ℝ) :
    ∀ {q : ℕ} {turn : Bool} (a : ProbDist X) (b : ProbDist Y) (π : AltTree X Y q turn),
      treeDist2Unnorm P d₂ a b (padAltTree π) = treeDist2Unnorm P d₂ a b π
  | 0, true, a, b, .leaf _ _ φ₂ => by
    change ∑ j : Fin 1, splitWeight a (fun _ => (ProbDist.uniform : ProbDist (Fin 1))) j *
      leafLoss2 P d₂ (splitPosterior a (fun _ => ProbDist.uniform) j) b φ₂ = leafLoss2 P d₂ a b φ₂
    have hw : splitWeight a (fun _ => (ProbDist.uniform : ProbDist (Fin 1))) 0 = 1 := by
      unfold splitWeight ProbDist.uniform; simp [a.sum_one]
    rw [Fin.sum_univ_one, splitPosterior_uniform_zero, hw, one_mul]
  | 0, false, a, b, .leaf _ _ φ₂ => by
    change ∑ j : Fin 1, splitWeight b (fun _ => (ProbDist.uniform : ProbDist (Fin 1))) j *
      leafLoss2 P d₂ a (splitPosterior b (fun _ => ProbDist.uniform) j) φ₂ = leafLoss2 P d₂ a b φ₂
    have hw : splitWeight b (fun _ => (ProbDist.uniform : ProbDist (Fin 1))) 0 = 1 := by
      unfold splitWeight ProbDist.uniform; simp [b.sum_one]
    rw [Fin.sum_univ_one, splitPosterior_uniform_zero, hw, one_mul]
  | _ + 1, true, a, b, .nodeA _ K next => by
    unfold padAltTree treeDist2Unnorm
    exact sum_congr rfl fun j _ => by rw [padAltTree_dist2Unnorm]
  | _ + 1, false, a, b, .nodeB _ K next => by
    unfold padAltTree treeDist2Unnorm
    exact sum_congr rfl fun j _ => by rw [padAltTree_dist2Unnorm]

lemma protocolCosts_mono [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) (turn : Bool) :
    protocolCosts P d₁ d₂ q₁ turn ⊆ protocolCosts P d₁ d₂ q₂ turn := by
  induction hq with
  | refl => exact Subset.rfl
  | step _ ih =>
    refine ih.trans ?_
    rintro _ ⟨π, rfl⟩
    exact ⟨padAltTree π, by
      simp [treeRate, treeDist1, treeDist2, padAltTree_residualEntropy,
        padAltTree_dist1Unnorm, padAltTree_dist2Unnorm]⟩

/-- Point-mass distribution `δ_{x₀}` on a finite type. -/
def pointMass {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) : ProbDist α where
  pmf := fun x => if x = x₀ then 1 else 0
  nonneg := fun x => by split_ifs <;> norm_num
  sum_one := by simp

lemma residualEntropy_pointMass [DecidableEq X] [DecidableEq Y]
    (P : ProbDist (X × Y)) (x₀ : X) (y₀ : Y) :
    residualEntropy P (pointMass x₀) (pointMass y₀) = 0 := by
  have hu : ∀ x y, likelihoodTable P (pointMass x₀) (pointMass y₀) x y =
      if x = x₀ ∧ y = y₀ then P.pmf (x₀, y₀) else 0 := fun x y => by
    unfold likelihoodTable pointMass
    by_cases hx : x = x₀ <;> by_cases hy : y = y₀ <;> simp [hx, hy]
  have hr : ∀ x, rowMass P (pointMass x₀) (pointMass y₀) x =
      if x = x₀ then P.pmf (x₀, y₀) else 0 := fun x => by
    unfold rowMass; simp_rw [hu]
    by_cases hx : x = x₀ <;> simp [hx]
  have hc : ∀ y, colMass P (pointMass x₀) (pointMass y₀) y =
      if y = y₀ then P.pmf (x₀, y₀) else 0 := fun y => by
    unfold colMass; simp_rw [hu]
    by_cases hy : y = y₀ <;> simp [hy]
  unfold residualEntropy
  simp_rw [hu, hr, hc]
  have h1 : ∑ x : X, ∑ y : Y, negPLogP (if x = x₀ ∧ y = y₀ then P.pmf (x₀, y₀) else 0) =
      negPLogP (P.pmf (x₀, y₀)) := by
    rw [Finset.sum_eq_single x₀]
    · rw [Finset.sum_eq_single y₀]
      · simp
      · intro y _ hy; simp [hy, negPLogP_zero]
      · intro h; exact absurd (Finset.mem_univ y₀) h
    · intro x _ hx; apply sum_eq_zero; intro y _; simp [hx, negPLogP_zero]
    · intro h; exact absurd (Finset.mem_univ x₀) h
  have h2 : ∑ y : Y, negPLogP (if y = y₀ then P.pmf (x₀, y₀) else 0) =
      negPLogP (P.pmf (x₀, y₀)) := by
    rw [Finset.sum_eq_single y₀]
    · simp
    · intro y _ hy; simp [hy, negPLogP_zero]
    · intro h; exact absurd (Finset.mem_univ y₀) h
  have h3 : ∑ x : X, negPLogP (if x = x₀ then P.pmf (x₀, y₀) else 0) =
      negPLogP (P.pmf (x₀, y₀)) := by
    rw [Finset.sum_eq_single x₀]
    · simp
    · intro x _ hx; simp [hx, negPLogP_zero]
    · intro h; exact absurd (Finset.mem_univ x₀) h
  rw [h1, h2, h3]; ring

/-- Two-round full reveal places `(C_P, 0, 0)` in `protocolCosts P d₁ d₂ q turn` for every `q ≥ 2`. -/
theorem fullReveal_mem_protocolCosts [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hd₁_diag : ∀ x, d₁ x x = 0) (hd₂_diag : ∀ y, d₂ y y = 0)
    {q : ℕ} (hq : 2 ≤ q) (turn : Bool) :
    (cutSetConstant P, 0, 0) ∈ protocolCosts P d₁ d₂ q turn := by
  classical
  refine protocolCosts_mono P d₁ d₂ hq turn ?_
  have hkx : 0 < Fintype.card X := Fintype.card_pos
  have hky : 0 < Fintype.card Y := Fintype.card_pos
  let mx := Fintype.card X - 1
  let my := Fintype.card Y - 1
  have hmx : mx + 1 = Fintype.card X := Nat.sub_add_cancel hkx
  have hmy : my + 1 = Fintype.card Y := Nat.sub_add_cancel hky
  let ex : X ≃ Fin (mx + 1) := (Fintype.equivFin X).trans (finCongr hmx.symm)
  let ey : Y ≃ Fin (my + 1) := (Fintype.equivFin Y).trans (finCongr hmy.symm)
  let Kx : X → ProbDist (Fin (mx + 1)) := fun x => pointMass (ex x)
  let Ky : Y → ProbDist (Fin (my + 1)) := fun y => pointMass (ey y)
  have hpostX : ∀ i : Fin (mx + 1), splitPosterior ProbDist.uniform Kx i = pointMass (ex.symm i) := by
    intro i
    have hw : splitWeight ProbDist.uniform Kx i = 1 / (Fintype.card X : ℝ) := by
      unfold splitWeight Kx pointMass ProbDist.uniform
      dsimp only
      rw [Finset.sum_eq_single (ex.symm i)]
      · simp
      · intro x _ hx; have hne : ex x ≠ i := fun h => hx (ex.symm_apply_eq.mpr h.symm).symm; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpos : 0 < splitWeight ProbDist.uniform Kx i := by
      rw [hw]; exact div_pos one_pos (Nat.cast_pos.mpr hkx)
    unfold splitPosterior
    rw [dif_pos hpos]
    congr 1; funext x
    rw [hw]
    simp only [Kx, pointMass, ProbDist.uniform]
    by_cases hx : x = ex.symm i
    · subst hx
      have hne : (1 : ℝ) / (Fintype.card X : ℝ) ≠ 0 := (div_pos one_pos (Nat.cast_pos.mpr hkx)).ne'
      simp [div_self hne]
    · have hne : i ≠ ex x := fun h => hx (ex.symm_apply_eq.mpr h).symm
      simp [hx, hne]
  have hpostY : ∀ j : Fin (my + 1), splitPosterior ProbDist.uniform Ky j = pointMass (ey.symm j) := by
    intro j
    have hw : splitWeight ProbDist.uniform Ky j = 1 / (Fintype.card Y : ℝ) := by
      unfold splitWeight Ky pointMass ProbDist.uniform
      dsimp only
      rw [Finset.sum_eq_single (ey.symm j)]
      · simp
      · intro y _ hy; have hne : ey y ≠ j := fun h => hy (ey.symm_apply_eq.mpr h.symm).symm; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpos : 0 < splitWeight ProbDist.uniform Ky j := by
      rw [hw]; exact div_pos one_pos (Nat.cast_pos.mpr hky)
    unfold splitPosterior
    rw [dif_pos hpos]
    congr 1; funext y
    rw [hw]
    simp only [Ky, pointMass, ProbDist.uniform]
    by_cases hy : y = ey.symm j
    · subst hy
      have hne : (1 : ℝ) / (Fintype.card Y : ℝ) ≠ 0 := (div_pos one_pos (Nat.cast_pos.mpr hky)).ne'
      simp [div_self hne]
    · have hne : j ≠ ey y := fun h => hy (ey.symm_apply_eq.mpr h).symm
      simp [hy, hne]
  have hloss1 : ∀ x₀ y₀, leafLoss1 P d₁ (pointMass x₀) (pointMass y₀) (fun _ => x₀) = 0 := by
    intro x₀ y₀; unfold leafLoss1 likelihoodTable pointMass
    apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
    by_cases hx : x = x₀
    · subst hx; simp [hd₁_diag]
    · simp [hx]
  have hloss2 : ∀ x₀ y₀, leafLoss2 P d₂ (pointMass x₀) (pointMass y₀) (fun _ => y₀) = 0 := by
    intro x₀ y₀; unfold leafLoss2 likelihoodTable pointMass
    apply sum_eq_zero; intro x _; apply sum_eq_zero; intro y _
    by_cases hy : y = y₀
    · subst hy; simp [hd₂_diag]
    · simp [hy]
  cases turn with
  | true =>
    let π : AltTree X Y 2 true :=
      .nodeA mx Kx fun i => .nodeB my Ky fun j => .leaf true (fun _ => ex.symm i) (fun _ => ey.symm j)
    refine ⟨π, ?_⟩
    simp only [treeRate, treeDist1, treeDist2, π, treeResidualEntropy, treeDist1Unnorm, treeDist2Unnorm,
      hpostX, hpostY, residualEntropy_pointMass, hloss1, hloss2, mul_zero, sum_const_zero, sub_zero]
  | false =>
    let π : AltTree X Y 2 false :=
      .nodeB my Ky fun j => .nodeA mx Kx fun i => .leaf false (fun _ => ex.symm i) (fun _ => ey.symm j)
    refine ⟨π, ?_⟩
    simp only [treeRate, treeDist1, treeDist2, π, treeResidualEntropy, treeDist1Unnorm, treeDist2Unnorm,
      hpostX, hpostY, residualEntropy_pointMass, hloss1, hloss2, mul_zero, sum_const_zero, sub_zero]

/-- **Proposition 1 (Exact Convex Duality)**:
For every `q ≥ 2`, `turn ∈ {true, false}` (starting terminal `i ∈ {1, 2}`), and `D ∈ ℝ≥0²`:
1. `R_{sum, i}^{(q)}(D) = sup_{λ ≥ 0} (Φ_i^{(q)}(λ) - λ · D)`,
2. `R_{sum}^*(D) = sup_{λ ≥ 0} (Φ^*(λ) - λ · D)`,
3. `R_{sum}^{(q)}(D) ≥ sup_{λ ≥ 0} (min(Φ_1^{(q)}(λ), Φ_2^{(q)}(λ)) - λ · D)`. -/
theorem proposition1_exact_convex_duality [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hd₁ : ∀ x x', 0 ≤ d₁ x x') (hd₂ : ∀ y y', 0 ≤ d₂ y y')
    (hd₁_diag : ∀ x, d₁ x x = 0) (hd₂_diag : ∀ y, d₂ y y = 0)
    {D : ℝ × ℝ} (hD : 0 ≤ D) :
    (∀ (q : ℕ) (hq : 2 ≤ q) (turn : Bool),
      rSumAlt P d₁ d₂ q turn D =
        sSup ((fun lam : ℝ × ℝ => phiAlt P d₁ d₂ q turn lam - (lam.1 * D.1 + lam.2 * D.2)) '' Ici 0)) ∧
    (rSumStar P d₁ d₂ D =
      sSup ((fun lam : ℝ × ℝ => phiStar P d₁ d₂ lam - (lam.1 * D.1 + lam.2 * D.2)) '' Ici 0)) ∧
    (∀ (q : ℕ) (hq : 2 ≤ q),
      sSup ((fun lam : ℝ × ℝ => min (phiAlt P d₁ d₂ q true lam) (phiAlt P d₁ d₂ q false lam) -
        (lam.1 * D.1 + lam.2 * D.2)) '' Ici 0) ≤ rSumTimeSharing P d₁ d₂ q D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq turn
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    exact rateSection_eq_protocol_dual (protocolCosts_convex P d₁ d₂ q' turn)
      (protocolCosts_nonneg P d₁ d₂ hd₁ hd₂ (q' + 1) turn)
      (fullReveal_mem_protocolCosts P d₁ d₂ hd₁_diag hd₂_diag hq turn) hD
  · -- Unrestricted region `⋃_{q ≥ 1} protocolCosts (q + 1) true` is convex, nonnegative, contains `(C_P, 0, 0)`
    let U := ⋃ q : ℕ, protocolCosts P d₁ d₂ (q + 1) true
    have hUconv : Convex ℝ U := by
      intro p hp q hq a b ha hb hab
      obtain ⟨q₁, hp₁⟩ := mem_iUnion.mp hp
      obtain ⟨q₂, hq₂⟩ := mem_iUnion.mp hq
      let qm := max q₁ q₂
      have hp' := protocolCosts_mono P d₁ d₂ (by omega : q₁ + 1 ≤ qm + 1) true hp₁
      have hq' := protocolCosts_mono P d₁ d₂ (by omega : q₂ + 1 ≤ qm + 1) true hq₂
      exact mem_iUnion.mpr ⟨qm, protocolCosts_convex P d₁ d₂ qm true hp' hq' ha hb hab⟩
    have hUnonneg : ∀ p ∈ U, 0 ≤ p := by
      intro p hp
      obtain ⟨q, hq⟩ := mem_iUnion.mp hp
      exact protocolCosts_nonneg P d₁ d₂ hd₁ hd₂ (q + 1) true p hq
    have hUfull : (cutSetConstant P, 0, 0) ∈ U :=
      mem_iUnion.mpr ⟨1, fullReveal_mem_protocolCosts P d₁ d₂ hd₁_diag hd₂_diag (by norm_num) true⟩
    have hdual := rateSection_eq_protocol_dual hUconv hUnonneg hUfull hD
    rw [show rSumStar P d₁ d₂ D = rateSection (protocolRegion U) D from rfl, hdual]
    congr 1
    unfold rateDualValues
    apply Set.image_congr
    intro lam hlam
    congr 1
    -- `penaltyValue U lam = ⨅ q, penaltyValue (protocolCosts (q + 1) true) lam`
    unfold phiStar phiAlt penaltyValue
    let F (p : RateDistortionPoint) := p.1 + lam.1 * p.2.1 + lam.2 * p.2.2
    have hlam0 : 0 ≤ lam := mem_Ici.mp hlam
    have hlb : ∀ q : ℕ, BddBelow (F '' protocolCosts P d₁ d₂ (q + 1) true) := fun q => by
      refine ⟨0, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      have hn := protocolCosts_nonneg P d₁ d₂ hd₁ hd₂ (q + 1) true p hp
      exact add_nonneg (add_nonneg hn.1 (mul_nonneg hlam0.1 hn.2.1)) (mul_nonneg hlam0.2 hn.2.2)
    have hlbU : BddBelow (F '' U) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      have hn := hUnonneg p hp
      exact add_nonneg (add_nonneg hn.1 (mul_nonneg hlam0.1 hn.2.1)) (mul_nonneg hlam0.2 hn.2.2)
    have hne_q : ∀ q : ℕ, (protocolCosts P d₁ d₂ (q + 1) true).Nonempty := fun q =>
      ⟨_, trivialAltTree (q + 1) true, rfl⟩
    have hlbInf : BddBelow (Set.range fun q : ℕ => sInf (F '' protocolCosts P d₁ d₂ (q + 1) true)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact le_csInf ((hne_q q).image F)
        (by rintro _ ⟨p, hp, rfl⟩
            have hn := protocolCosts_nonneg P d₁ d₂ hd₁ hd₂ (q + 1) true p hp
            exact add_nonneg (add_nonneg hn.1 (mul_nonneg hlam0.1 hn.2.1)) (mul_nonneg hlam0.2 hn.2.2))
    apply le_antisymm
    · apply le_ciInf fun q => ?_
      apply le_csInf ((hne_q q).image F)
      rintro _ ⟨p, hp, rfl⟩
      exact csInf_le hlbU ⟨p, mem_iUnion.mpr ⟨q, hp⟩, rfl⟩
    · apply le_csInf (Set.Nonempty.image F ⟨_, hUfull⟩)
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, hq⟩ := mem_iUnion.mp hp
      exact (ciInf_le hlbInf q).trans (csInf_le (hlb q) ⟨p, hq, rfl⟩)
  · intro q hq
    exact timeSharing_rate_lower
      (protocolCosts_nonneg P d₁ d₂ hd₁ hd₂ q true)
      (protocolCosts_nonneg P d₁ d₂ hd₁ hd₂ q false)
      (fullReveal_mem_protocolCosts P d₁ d₂ hd₁_diag hd₂_diag hq true) hD

end ProtocolTrees

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
