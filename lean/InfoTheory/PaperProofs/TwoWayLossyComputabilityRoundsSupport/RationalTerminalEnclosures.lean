import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.ProtocolAndEnvelopes
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalEntropyEnclosures

/-! # Rational enclosures for unnormalized terminal rewards -/

open scoped BigOperators
open Finset InfoTheory

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

variable {X Y : Type*} [Fintype X] [Fintype Y]

def rationalJoint (w : X → Y → ℚ) (z : X × Y) : ℚ :=
  w z.1 z.2

def rationalRow (w : X → Y → ℚ) (x : X) : ℚ :=
  ∑ y, w x y

def rationalCol (w : X → Y → ℚ) (y : Y) : ℚ :=
  ∑ x, w x y

/-- Lower endpoint for the difference of the joint and marginal entropies. -/
def residualEntropyLower (bits : ℕ) (w : X → Y → ℚ) : ℚ :=
  2 * finiteEntropyLower bits (rationalJoint w) -
    finiteEntropyUpper bits (rationalCol w) - finiteEntropyUpper bits (rationalRow w)

/-- Upper endpoint for the difference of the joint and marginal entropies. -/
def residualEntropyUpper (bits : ℕ) (w : X → Y → ℚ) : ℚ :=
  2 * finiteEntropyUpper bits (rationalJoint w) -
    finiteEntropyLower bits (rationalCol w) - finiteEntropyLower bits (rationalRow w)

theorem residualEntropyEnclosure_bounds (bits : ℕ) {w : X → Y → ℚ}
    {P : ProbDist (X × Y)} {a : ProbDist X} {b : ProbDist Y}
    (hw : ∀ x y, (w x y : ℝ) = likelihoodTable P a b x y) :
    (residualEntropyLower bits w : ℝ) ≤ residualEntropy P a b ∧
      residualEntropy P a b ≤ (residualEntropyUpper bits w : ℝ) := by
  have hj := finiteEntropyEnclosure_bounds bits (rationalJoint w)
  have hr := finiteEntropyEnclosure_bounds bits (rationalRow w)
  have hc := finiteEntropyEnclosure_bounds bits (rationalCol w)
  have hrw (x : X) : (rationalRow w x : ℝ) = rowMass P a b x := by
    unfold rationalRow rowMass
    push_cast
    simp_rw [hw]
  have hcw (y : Y) : (rationalCol w y : ℝ) = colMass P a b y := by
    unfold rationalCol colMass
    push_cast
    simp_rw [hw]
  simp only [Fintype.sum_prod_type, rationalJoint, hw] at hj
  simp only [hrw] at hr
  simp only [hcw] at hc
  unfold residualEntropyLower residualEntropyUpper residualEntropy
  push_cast
  constructor
  · linarith [hj.1, hr.2, hc.2]
  · linarith [hj.2, hr.1, hc.1]

theorem residualEntropyEnclosure_width (bits : ℕ) {w : X → Y → ℚ}
    (hw : ∀ x y, 0 ≤ w x y) :
    residualEntropyUpper bits w - residualEntropyLower bits w ≤
      4 * (∑ x, ∑ y, w x y) * (1 / 2 : ℚ) ^ bits := by
  have hj := finiteEntropyEnclosure_width bits (q := rationalJoint w) (fun z => hw z.1 z.2)
  have hr := finiteEntropyEnclosure_width bits (q := rationalRow w)
    (fun x => Finset.sum_nonneg fun y _ => hw x y)
  have hc := finiteEntropyEnclosure_width bits (q := rationalCol w)
    (fun y => Finset.sum_nonneg fun x _ => hw x y)
  simp only [Fintype.sum_prod_type, rationalJoint] at hj
  simp only [rationalRow] at hr
  simp only [rationalCol] at hc
  have hswap : (∑ y, ∑ x, w x y) = ∑ x, ∑ y, w x y := Finset.sum_comm
  rw [hswap] at hc
  unfold residualEntropyUpper residualEntropyLower
  linarith

def rationalBayesLoss1 [Nonempty X] (w : X → Y → ℚ) (d : X → X → ℚ) : ℚ :=
  ∑ y, univ.inf' univ_nonempty (fun xhat => ∑ x, w x y * d x xhat)

def rationalBayesLoss2 [Nonempty Y] (w : X → Y → ℚ) (d : Y → Y → ℚ) : ℚ :=
  ∑ x, univ.inf' univ_nonempty (fun yhat => ∑ y, w x y * d y yhat)

/-- Lower endpoint for the reward including exact rational distortion penalties. -/
def terminalRewardLower [Nonempty X] [Nonempty Y] (bits : ℕ) (w : X → Y → ℚ)
    (d₁ : X → X → ℚ) (d₂ : Y → Y → ℚ) (lam : ℚ × ℚ) : ℚ :=
  residualEntropyLower bits w - lam.1 * rationalBayesLoss1 w d₁ - lam.2 * rationalBayesLoss2 w d₂

/-- The rational upper endpoint used as the LP right-hand side. -/
def terminalRewardUpper [Nonempty X] [Nonempty Y] (bits : ℕ) (w : X → Y → ℚ)
    (d₁ : X → X → ℚ) (d₂ : Y → Y → ℚ) (lam : ℚ × ℚ) : ℚ :=
  residualEntropyUpper bits w - lam.1 * rationalBayesLoss1 w d₁ - lam.2 * rationalBayesLoss2 w d₂

private theorem cast_rat_finset_inf {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℚ) :
    ((s.inf' hs f : ℚ) : ℝ) = s.inf' hs fun i => (f i : ℝ) :=
  map_finset_inf' (Rat.castOrderEmbedding (K := ℝ)).toOrderHom hs f

theorem terminalRewardEnclosure_bounds [Nonempty X] [Nonempty Y] (bits : ℕ) {w : X → Y → ℚ}
    {P : ProbDist (X × Y)} {a : ProbDist X} {b : ProbDist Y}
    (hw : ∀ x y, (w x y : ℝ) = likelihoodTable P a b x y)
    (d₁ : X → X → ℚ) (d₂ : Y → Y → ℚ) (lam : ℚ × ℚ) :
    (terminalRewardLower bits w d₁ d₂ lam : ℝ) ≤
      terminalReward P (fun x x' => (d₁ x x' : ℝ)) (fun y y' => (d₂ y y' : ℝ))
        (lam.1, lam.2) a b ∧
      terminalReward P (fun x x' => (d₁ x x' : ℝ)) (fun y y' => (d₂ y y' : ℝ))
        (lam.1, lam.2) a b ≤ (terminalRewardUpper bits w d₁ d₂ lam : ℝ) := by
  have hb := residualEntropyEnclosure_bounds bits hw
  have hL₁ : (rationalBayesLoss1 w d₁ : ℝ) =
      bayesLoss1 P (fun x x' => (d₁ x x' : ℝ)) a b := by
    unfold rationalBayesLoss1 bayesLoss1
    simp only [cast_rat_finset_inf, Rat.cast_sum, Rat.cast_mul, hw]
  have hL₂ : (rationalBayesLoss2 w d₂ : ℝ) =
      bayesLoss2 P (fun y y' => (d₂ y y' : ℝ)) a b := by
    unfold rationalBayesLoss2 bayesLoss2
    simp only [cast_rat_finset_inf, Rat.cast_sum, Rat.cast_mul, hw]
  unfold terminalRewardLower terminalRewardUpper terminalReward
  push_cast
  simp only [hL₁, hL₂]
  constructor <;> linarith [hb.1, hb.2]

theorem terminalRewardEnclosure_width [Nonempty X] [Nonempty Y] (bits : ℕ) {w : X → Y → ℚ}
    (hw : ∀ x y, 0 ≤ w x y) (d₁ : X → X → ℚ) (d₂ : Y → Y → ℚ) (lam : ℚ × ℚ) :
    terminalRewardUpper bits w d₁ d₂ lam - terminalRewardLower bits w d₁ d₂ lam ≤
      4 * (∑ x, ∑ y, w x y) * (1 / 2 : ℚ) ^ bits := by
  unfold terminalRewardUpper terminalRewardLower
  linarith [residualEntropyEnclosure_width bits hw]


def uniformRationalJoint (p : X × Y → ℚ) (x : X) (y : Y) : ℚ :=
  p (x, y) / (Fintype.card X * Fintype.card Y : ℚ)

/-- Lower rational endpoint for the cut-set constant. -/
def cutSetConstantLower (bits : ℕ) (p : X × Y → ℚ) : ℚ :=
  (Fintype.card X * Fintype.card Y : ℚ) * residualEntropyLower bits (uniformRationalJoint p)

/-- Upper rational endpoint usable as the computed cut-set approximation. -/
def cutSetConstantUpper (bits : ℕ) (p : X × Y → ℚ) : ℚ :=
  (Fintype.card X * Fintype.card Y : ℚ) * residualEntropyUpper bits (uniformRationalJoint p)

theorem cutSetConstantEnclosure_bounds [Nonempty X] [Nonempty Y] (bits : ℕ) {p : X × Y → ℚ}
    {P : ProbDist (X × Y)} (hp : ∀ z, (p z : ℝ) = P.pmf z) :
    (cutSetConstantLower bits p : ℝ) ≤ cutSetConstant P ∧
      cutSetConstant P ≤ (cutSetConstantUpper bits p : ℝ) := by
  have hmatch (x : X) (y : Y) : (uniformRationalJoint p x y : ℝ) =
      likelihoodTable P ProbDist.uniform ProbDist.uniform x y := by
    unfold uniformRationalJoint likelihoodTable ProbDist.uniform
    push_cast
    rw [hp]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hb := residualEntropyEnclosure_bounds bits hmatch
  have hK : (0 : ℝ) ≤ Fintype.card X * Fintype.card Y := by positivity
  unfold cutSetConstantLower cutSetConstantUpper
  push_cast
  rw [← residualEntropy_uniform]
  exact ⟨mul_le_mul_of_nonneg_left hb.1 hK, mul_le_mul_of_nonneg_left hb.2 hK⟩

theorem cutSetConstantEnclosure_width [Nonempty X] [Nonempty Y] (bits : ℕ) {p : X × Y → ℚ}
    (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1) :
    cutSetConstantUpper bits p - cutSetConstantLower bits p ≤ 4 * (1 / 2 : ℚ) ^ bits := by
  let K : ℚ := Fintype.card X * Fintype.card Y
  have hK : 0 < K := by
    unfold K
    exact mul_pos (by exact_mod_cast Fintype.card_pos (α := X)) (by exact_mod_cast Fintype.card_pos (α := Y))
  have hw (x : X) (y : Y) : 0 ≤ uniformRationalJoint p x y :=
    div_nonneg (hp (x, y)) hK.le
  have hmass : ∑ x, ∑ y, uniformRationalJoint p x y = 1 / K := by
    change (∑ x, ∑ y, p (x, y) / K) = 1 / K
    simp_rw [← Finset.sum_div]
    rw [← Fintype.sum_prod_type, hsum]
  have hb := residualEntropyEnclosure_width bits hw
  rw [hmass] at hb
  unfold cutSetConstantUpper cutSetConstantLower
  change K * residualEntropyUpper bits (uniformRationalJoint p) -
    K * residualEntropyLower bits (uniformRationalJoint p) ≤ 4 * (1 / 2 : ℚ) ^ bits
  rw [← mul_sub]
  calc
    _ ≤ K * (4 * (1 / K) * (1 / 2 : ℚ) ^ bits) := mul_le_mul_of_nonneg_left hb hK.le
    _ = _ := by field_simp

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
