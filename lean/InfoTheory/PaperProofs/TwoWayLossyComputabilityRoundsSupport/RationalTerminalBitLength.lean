import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinRatEncoding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalLogBitLength
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalTerminalTolerance

/-! # Polynomial size of encoded reward enclosures -/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

private theorem entropyTerm_height (bits : ℕ) {q : ℚ} {B : ℕ}
    (hq : BernsteinRatHeight q B) :
    BernsteinRatHeight (entropyTermLower bits q) (bits + 2 * B + 4) ∧
      BernsteinRatHeight (entropyTermUpper bits q) (bits + 2 * B + 4) := by
  by_cases hq₀ : q ≤ 0
  · simp only [entropyTermLower, entropyTermUpper, hq₀, if_true]
    exact ⟨BernsteinRatHeight.zero.mono (by omega), BernsteinRatHeight.zero.mono (by omega)⟩
  · have he := log2Enclosure_encoding bits B (lt_of_not_ge hq₀) hq.1 hq.2
    simp only [entropyTermLower, entropyTermUpper, hq₀, if_false]
    have hlo : BernsteinRatHeight (log2Lower bits q) (bits + B + 4) := ⟨he.1, he.2.1⟩
    have hhi : BernsteinRatHeight (log2Upper bits q) (bits + B + 4) := he.2.2
    exact ⟨(hq.neg.mul hhi).mono (by omega), (hq.neg.mul hlo).mono (by omega)⟩

/-- A uniform bit-height budget for the unnormalized entropy reward. -/
def residualEntropyHeight (k l bits B : ℕ) : ℕ :=
  (k * l + k + l) * (bits + 2 * ((k + l + 1) * (B + 1)) + 5) + 3

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem residualEntropyUpper_height (bits : ℕ) {w : X → Y → ℚ} {B : ℕ}
    (hw : ∀ x y, BernsteinRatHeight (w x y) B) :
    BernsteinRatHeight (residualEntropyUpper bits w)
      (residualEntropyHeight (Fintype.card X) (Fintype.card Y) bits B) := by
  let k := Fintype.card X
  let l := Fintype.card Y
  let C := (k + l + 1) * (B + 1)
  have hB : B ≤ C := by
    calc
      B ≤ B + 1 := Nat.le_succ _
      _ = 1 * (B + 1) := by omega
      _ ≤ (k + l + 1) * (B + 1) := Nat.mul_le_mul_right _ (by omega)
  have hj (z : X × Y) : BernsteinRatHeight (rationalJoint w z) C := (hw z.1 z.2).mono hB
  have hr (x : X) : BernsteinRatHeight (rationalRow w x) C := by
    have h := BernsteinRatHeight.sum univ (fun y => w x y) (fun y _ => hw x y)
    refine h.mono ?_
    simp only [card_univ]
    dsimp [C, l]
    exact Nat.mul_le_mul_right _ (by omega)
  have hc (y : Y) : BernsteinRatHeight (rationalCol w y) C := by
    have h := BernsteinRatHeight.sum univ (fun x => w x y) (fun x _ => hw x y)
    refine h.mono ?_
    simp only [card_univ]
    dsimp [C, k]
    exact Nat.mul_le_mul_right _ (by omega)
  have hJ := BernsteinRatHeight.sum univ (fun z => entropyTermUpper bits (rationalJoint w z))
    (fun z _ => (entropyTerm_height bits (hj z)).2)
  have hR := BernsteinRatHeight.sum univ (fun x => entropyTermLower bits (rationalRow w x))
    (fun x _ => (entropyTerm_height bits (hr x)).1)
  have hC := BernsteinRatHeight.sum univ (fun y => entropyTermLower bits (rationalCol w y))
    (fun y _ => (entropyTerm_height bits (hc y)).1)
  have htwo : BernsteinRatHeight (2 : ℚ) 1 := by
    simpa using BernsteinRatHeight.natCast (n := 2) (B := 1) (by decide)
  have h := ((htwo.mul hJ).sub hC).sub hR
  apply h.mono
  simp only [card_univ, Fintype.card_prod, residualEntropyHeight]
  dsimp [C, k, l]
  ring_nf <;> omega

private theorem inf_height {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℚ} {B : ℕ} (h : ∀ i ∈ s, BernsteinRatHeight (f i) B) :
    BernsteinRatHeight (s.inf' hs f) B := by
  obtain ⟨i, hi, heq⟩ := exists_mem_eq_inf' hs f
  rw [heq]
  exact h i hi

private theorem rationalBayesLoss1_height [Nonempty X] {w : X → Y → ℚ} {d : X → X → ℚ}
    {B : ℕ} (hw : ∀ x y, BernsteinRatHeight (w x y) B)
    (hd : ∀ x x', BernsteinRatHeight (d x x') B) :
    BernsteinRatHeight (rationalBayesLoss1 w d)
      (Fintype.card Y * (Fintype.card X * (2 * B + 1) + 1)) := by
  unfold rationalBayesLoss1
  rw [← card_univ (α := X), ← card_univ (α := Y)]
  refine BernsteinRatHeight.sum univ _ (fun y _ => ?_)
  refine inf_height univ_nonempty (fun xhat _ => ?_)
  exact BernsteinRatHeight.sum univ _ (fun x _ => by
    simpa only [two_mul] using (hw x y).mul (hd x xhat))

private theorem rationalBayesLoss2_height [Nonempty Y] {w : X → Y → ℚ} {d : Y → Y → ℚ}
    {B : ℕ} (hw : ∀ x y, BernsteinRatHeight (w x y) B)
    (hd : ∀ y y', BernsteinRatHeight (d y y') B) :
    BernsteinRatHeight (rationalBayesLoss2 w d)
      (Fintype.card X * (Fintype.card Y * (2 * B + 1) + 1)) := by
  unfold rationalBayesLoss2
  rw [← card_univ (α := X), ← card_univ (α := Y)]
  refine BernsteinRatHeight.sum univ _ (fun x _ => ?_)
  refine inf_height univ_nonempty (fun yhat _ => ?_)
  exact BernsteinRatHeight.sum univ _ (fun y _ => by
    simpa only [two_mul] using (hw x y).mul (hd y yhat))

/-- Height bound for the rational inequality used at a Bernstein grid point. -/
def terminalRewardHeight (k l bits B : ℕ) : ℕ :=
  residualEntropyHeight k l bits B + (B + l * (k * (2 * B + 1) + 1)) + 1 +
    (B + k * (l * (2 * B + 1) + 1)) + 1

theorem terminalRewardUpper_height [Nonempty X] [Nonempty Y] (bits : ℕ)
    {w : X → Y → ℚ} {d₁ : X → X → ℚ} {d₂ : Y → Y → ℚ} {lam : ℚ × ℚ} {B : ℕ}
    (hw : ∀ x y, BernsteinRatHeight (w x y) B)
    (hd₁ : ∀ x x', BernsteinRatHeight (d₁ x x') B)
    (hd₂ : ∀ y y', BernsteinRatHeight (d₂ y y') B)
    (hl₁ : BernsteinRatHeight lam.1 B) (hl₂ : BernsteinRatHeight lam.2 B) :
    BernsteinRatHeight (terminalRewardUpper bits w d₁ d₂ lam)
      (terminalRewardHeight (Fintype.card X) (Fintype.card Y) bits B) := by
  exact ((residualEntropyUpper_height bits hw).sub
    (hl₁.mul (rationalBayesLoss1_height hw hd₁))).sub (hl₂.mul (rationalBayesLoss2_height hw hd₂))

theorem terminalRewardUpperFor_height [Nonempty X] [Nonempty Y] {ε : ℚ} (hε : 0 < ε)
    {w : X → Y → ℚ} {d₁ : X → X → ℚ} {d₂ : Y → Y → ℚ} {lam : ℚ × ℚ} {B : ℕ}
    (hw : ∀ x y, BernsteinRatHeight (w x y) B)
    (hd₁ : ∀ x x', BernsteinRatHeight (d₁ x x') B)
    (hd₂ : ∀ y y', BernsteinRatHeight (d₂ y y') B)
    (hl₁ : BernsteinRatHeight lam.1 B) (hl₂ : BernsteinRatHeight lam.2 B)
    (hεB : BernsteinRatHeight ε B) :
    BernsteinRatHeight (terminalRewardUpperFor ε w d₁ d₂ lam)
      (terminalRewardHeight (Fintype.card X) (Fintype.card Y) (B + 6) B) := by
  have h64 : BernsteinRatHeight (64 : ℚ) 6 := by
    simpa using BernsteinRatHeight.natCast (n := 64) (B := 6) (by decide)
  have hp := binaryPrecision_bound (by positivity : 0 < ε / 64) (hεB.div h64).2
  unfold terminalRewardUpperFor
  refine (terminalRewardUpper_height _ hw hd₁ hd₂ hl₁ hl₂).mono ?_
  unfold terminalRewardHeight residualEntropyHeight
  gcongr


/-- Polynomial height of the rational cut-set estimate supplied to the dual grid. -/
theorem cutSetApproximation_height {γ : ℚ} (hγ : 0 < γ) {p : X × Y → ℚ} {B : ℕ}
    (hp : ∀ z, BernsteinRatHeight (p z) B) (hγB : BernsteinRatHeight γ B) :
    let k := Fintype.card X
    let l := Fintype.card Y
    BernsteinRatHeight (cutSetApproximation γ p)
      (k * l + residualEntropyHeight k l (B + 5) (B + k * l)) := by
  let k := Fintype.card X
  let l := Fintype.card Y
  have hK : BernsteinRatHeight (k * l : ℚ) (k * l) := by
    simpa only [Nat.cast_mul] using BernsteinRatHeight.natCast (Nat.lt_two_pow_self (n := k * l)).le
  have hw (x : X) (y : Y) : BernsteinRatHeight (uniformRationalJoint p x y) (B + k * l) :=
    (hp (x, y)).div hK
  have h32 : BernsteinRatHeight (32 : ℚ) 5 := by
    simpa using BernsteinRatHeight.natCast (n := 32) (B := 5) (by decide)
  have hbits := binaryPrecision_bound (by positivity : 0 < γ / 32) (hγB.div h32).2
  unfold cutSetApproximation cutSetConstantUpper
  refine (hK.mul (residualEntropyUpper_height _ hw)).mono ?_
  unfold residualEntropyHeight
  gcongr

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
