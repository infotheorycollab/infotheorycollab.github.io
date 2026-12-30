import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPIntermediateHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinMeshesWork

/-! # Register widths in the fixed Bernstein mesh preamble -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

private theorem ceil_height {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) :
    BernsteinRatHeight (⌈q⌉₊ : ℚ) B := by
  apply BernsteinRatHeight.natCast
  refine (Nat.ceil_le.mpr ?_).trans h.1
  have hnum : (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := by
    have hc : (q.num : ℚ) ≤ ((q.num.natAbs : ℤ) : ℚ) := Int.cast_le.mpr Int.le_natAbs
    simpa only [Int.cast_natCast] using hc
  have hden : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hp : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  calc
    q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
    _ ≤ (q.num.natAbs : ℚ) := (div_le_iff₀ hp).mpr
      (hnum.trans (le_mul_of_one_le_right (by positivity) hden))

/-- The bounded mesh preamble uses only these rational register instructions. -/
private inductive MeshInstruction where
  | add | mul | div | minimum | maximum

private def MeshInstruction.apply : MeshInstruction → ℚ → ℚ → ℚ
  | .add => (· + ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .minimum => min
  | .maximum => max

private theorem MeshInstruction.height (f : MeshInstruction) {x y : ℚ} {B C : ℕ}
    (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y C) :
    BernsteinRatHeight (f.apply x y) (B + C + 1) := by
  cases f with
  | add => exact hx.add hy
  | mul => exact (hx.mul hy).mono (Nat.le_succ _)
  | div => exact (hx.div hy).mono (Nat.le_succ _)
  | minimum =>
    change BernsteinRatHeight (min x y) _
    rw [min_def]
    split
    · exact hx.mono (by omega)
    · exact hy.mono (by omega)
  | maximum =>
    change BernsteinRatHeight (max x y) _
    rw [max_def]
    split
    · exact hy.mono (by omega)
    · exact hx.mono (by omega)

private inductive MeshExpression where
  | literal (q : ℚ)
  | binary (f : MeshInstruction) (x y : MeshExpression)
  | inverse (x : MeshExpression)
  | ceil (x : MeshExpression)

namespace MeshExpression

private def literals : MeshExpression → Set ℚ
  | .literal q => {q}
  | .binary _ x y => x.literals ∪ y.literals
  | .inverse x | .ceil x => x.literals

private def width (B : ℕ) : MeshExpression → ℕ
  | .literal _ => B
  | .binary _ x y => x.width B + y.width B + 1
  | .inverse x | .ceil x => x.width B

private def trace : MeshExpression → ArithmeticHeightTrace ℚ
  | .literal q => ArithmeticHeightTrace.rational q
  | .binary f x y => ArithmeticHeightTrace.binary id f.apply x.trace y.trace
  | .inverse x => ArithmeticHeightTrace.unary id Inv.inv x.trace
  | .ceil x => ArithmeticHeightTrace.unary id (fun q => (⌈q⌉₊ : ℚ)) x.trace

private theorem result_literal (q : ℚ) : (MeshExpression.literal q).trace.result = q := rfl

private theorem result_binary (f : MeshInstruction) (x y : MeshExpression) :
    (MeshExpression.binary f x y).trace.result = f.apply x.trace.result y.trace.result := rfl

private theorem result_inverse (x : MeshExpression) :
    (MeshExpression.inverse x).trace.result = x.trace.result⁻¹ := rfl

private theorem result_ceil (x : MeshExpression) :
    (MeshExpression.ceil x).trace.result = (⌈x.trace.result⌉₊ : ℚ) := rfl

private theorem result_mem (e : MeshExpression) : e.trace.result ∈ e.trace.registers := by
  cases e
  · exact ArithmeticHeightTrace.rational_mem _
  · exact Set.mem_insert _ _
  · exact Set.mem_insert _ _
  · exact Set.mem_insert _ _

private theorem bounded {B : ℕ} (e : MeshExpression)
    (h : ∀ q ∈ e.literals, BernsteinRatHeight q B) : e.trace.bounded (e.width B) := by
  induction e with
  | literal q => exact ArithmeticHeightTrace.rational_bounded (h _ rfl)
  | binary f x y ihx ihy =>
    have hx := ihx (fun q hq => h q (Or.inl hq))
    have hy := ihy (fun q hq => h q (Or.inr hq))
    exact ArithmeticHeightTrace.binary_bounded (hx.mono (by dsimp [width]; omega))
      (hy.mono (by dsimp [width]; omega))
      (f.height (hx _ (result_mem x)) (hy _ (result_mem y)))
  | inverse x ih =>
    have hx := ih h
    exact ArithmeticHeightTrace.unary_bounded hx (hx _ (result_mem x)).inv
  | ceil x ih =>
    have hx := ih h
    exact ArithmeticHeightTrace.unary_bounded hx (ceil_height (hx _ (result_mem x)))

private def square (x : MeshExpression) : MeshExpression := .binary .mul x x
private def cube (x : MeshExpression) : MeshExpression := .binary .mul (square x) x

end MeshExpression

open MeshExpression

private def meshExpressions (k l : ℕ) (A M ε : ℚ) :
    MeshExpression × MeshExpression × MeshExpression × MeshExpression :=
  let d : ℚ := ((k - 1) + (l - 1) : ℕ)
  let eps := MeshExpression.literal ε
  let eta := MeshExpression.binary .minimum (.literal (1 / 4)) (.binary .div eps.square
    (.binary .mul (.literal (1024 * ((k + l : ℕ) : ℚ)))
      ((.binary .add (.literal A) (.literal 8) : MeshExpression).square)))
  let α := MeshExpression.binary .div eps (.literal (16 * (d + 1)))
  let ρ := MeshExpression.binary .div eta (.literal (4 * (d + 1) ^ 2))
  let B0 := MeshExpression.binary .mul (.binary .mul (.literal M) (.literal ((46 : ℚ) ^ 3)))
    (.inverse ρ.cube)
  let τ := MeshExpression.binary .minimum (.binary .div eps (.literal 16))
    (.binary .div α (.literal (2 * d)))
  let nBase := MeshExpression.binary .div (.binary .mul (.binary .mul (.literal 3) B0)
    (.literal (d + 1))) τ
  let n := MeshExpression.binary .maximum (.literal 2) (.ceil nBase.square)
  let U := MeshExpression.binary .add (.literal M) (.literal 1)
  let common := MeshExpression.binary .mul (.literal 32) U
  let N1 := MeshExpression.ceil (.binary .div
    (.binary .mul (.binary .mul common n) (.literal d)) eps)
  let N2 := MeshExpression.ceil (.binary .div (.literal 1) (.binary .mul (.literal 2) eta))
  let N3 := MeshExpression.ceil (.binary .div
    (.binary .mul (.binary .mul common n.cube) (.literal (d ^ 3))) α)
  let J := MeshExpression.binary .maximum (.literal 1) (.ceil (.binary .div
    (.binary .mul (.binary .mul common n.square) (.literal (d ^ 2))) α))
  (eta, n, .binary .maximum (.literal 1) (.binary .maximum N1 (.binary .maximum N2 N3)), J)

/-- All rational registers in choosing the four mesh quantities. -/
def bernsteinMeshRegisters (k l : ℕ) (A M ε : ℚ) : Set ℚ :=
  let e := meshExpressions k l A M ε
  e.1.trace.registers ∪ e.2.1.trace.registers ∪ e.2.2.1.trace.registers ∪ e.2.2.2.trace.registers

private theorem meshExpressions_result (k l : ℕ) (A M ε : ℚ) :
    let e := meshExpressions k l A M ε
    let p := (ArithmeticWork.chooseMeshes k l A M ε).result
    e.1.trace.result = p.eta ∧ e.2.1.trace.result = (p.n : ℚ) ∧
      e.2.2.1.trace.result = (p.N : ℚ) ∧ e.2.2.2.trace.result = (p.J : ℚ) := by
  simp only [meshExpressions, square, cube, result_literal, result_binary, result_inverse,
    result_ceil, MeshInstruction.apply, ArithmeticWork.chooseMeshes_result, rationalBernsteinMeshes,
    pow_succ, pow_zero, one_mul, inv_pow, Nat.cast_max, zpow_neg, zpow_ofNat, Nat.cast_ofNat,
    Nat.cast_one, and_self, true_and]


theorem bernsteinMeshRegisters_result (k l : ℕ) (A M ε : ℚ) :
    let p := (ArithmeticWork.chooseMeshes k l A M ε).result
    let r := bernsteinMeshRegisters k l A M ε
    p.eta ∈ r ∧ (p.n : ℚ) ∈ r ∧ (p.N : ℚ) ∈ r ∧ (p.J : ℚ) ∈ r := by
  let e := meshExpressions k l A M ε
  obtain ⟨hη, hn, hN, hJ⟩ := meshExpressions_result k l A M ε
  change _ ∈ e.1.trace.registers ∪ e.2.1.trace.registers ∪ e.2.2.1.trace.registers ∪
      e.2.2.2.trace.registers ∧ _ ∧ _ ∧ _
  exact ⟨Or.inl (Or.inl (Or.inl (hη ▸ result_mem e.1))),
    Or.inl (Or.inl (Or.inr (hn ▸ result_mem e.2.1))),
    Or.inl (Or.inr (hN ▸ result_mem e.2.2.1)), Or.inr (hJ ▸ result_mem e.2.2.2)⟩

def bernsteinMeshRegisterHeight (k l B : ℕ) : ℕ := 1024 * (4 * (k + l + B + 20) + 1)

theorem bernsteinMeshRegisters_bounded (k l : ℕ) {A M ε : ℚ} {B : ℕ}
    (hA : BernsteinRatHeight A B) (hM : BernsteinRatHeight M B)
    (hε : BernsteinRatHeight ε B) :
    ∀ q ∈ bernsteinMeshRegisters k l A M ε, BernsteinRatHeight q (bernsteinMeshRegisterHeight k l B) := by
  let d : ℚ := ((k - 1) + (l - 1) : ℕ)
  let h := k + l
  let H := 4 * (h + B + 20)
  let e := meshExpressions k l A M ε
  let C : Set ℚ := {q | BernsteinRatHeight q H}
  have stretch {q : ℚ} {D : ℕ} (hq : BernsteinRatHeight q D) (hD : D ≤ H) : q ∈ C :=
    hq.mono hD
  have hd : BernsteinRatHeight d h :=
    BernsteinRatHeight.natCast ((by dsimp [h]; omega : (k - 1) + (l - 1) ≤ h).trans
      Nat.lt_two_pow_self.le)
  have hkl : BernsteinRatHeight ((k + l : ℕ) : ℚ) h :=
    BernsteinRatHeight.natCast Nat.lt_two_pow_self.le
  have hd' := hd.add BernsteinRatHeight.one
  have hsmall {q : ℚ} (hq : BernsteinRatHeight q 20) : q ∈ C :=
    stretch hq (by dsimp [H]; omega)
  have hC :
      e.1.literals ∪ e.2.1.literals ∪ e.2.2.1.literals ∪ e.2.2.2.literals ⊆ C := by
    have hA' : A ∈ C := stretch hA (by dsimp [H]; omega)
    have hM' : M ∈ C := stretch hM (by dsimp [H]; omega)
    have hε' : ε ∈ C := stretch hε (by dsimp [H]; omega)
    have hf : BernsteinRatHeight (4 : ℚ) 2 := BernsteinRatHeight.natCast (by decide)
    have h0 : (1 / 4 : ℚ) ∈ C := hsmall ((BernsteinRatHeight.one.div hf).mono (by decide))
    have h1 : (1 : ℚ) ∈ C := hsmall (by unfold BernsteinRatHeight; decide)
    have h2 : (2 : ℚ) ∈ C := hsmall (by unfold BernsteinRatHeight; decide)
    have h3 : (3 : ℚ) ∈ C := hsmall (by unfold BernsteinRatHeight; decide)
    have h8 : (8 : ℚ) ∈ C := hsmall (by unfold BernsteinRatHeight; decide)
    have h16 : (16 : ℚ) ∈ C := hsmall (by unfold BernsteinRatHeight; decide)
    have h32 : (32 : ℚ) ∈ C := hsmall (by unfold BernsteinRatHeight; decide)
    have h46' : BernsteinRatHeight (46 : ℚ) 6 := BernsteinRatHeight.natCast (by decide)
    have h46 : (46 : ℚ) ^ (3 : ℕ) ∈ C := hsmall ((h46'.pow 3).mono (by decide))
    have hd0 : d ∈ C := stretch hd (by dsimp [H]; omega)
    have hd1 : d + 1 ∈ C := stretch hd' (by dsimp [H]; omega)
    have hd2 : d ^ (2 : ℕ) ∈ C := stretch (hd.pow 2) (by dsimp [H]; omega)
    have hd3 : d ^ (3 : ℕ) ∈ C := stretch (hd.pow 3) (by dsimp [H]; omega)
    have hd2' : 2 * d ∈ C :=
      stretch ((show BernsteinRatHeight (2 : ℚ) 1 by unfold BernsteinRatHeight; decide).mul hd) (by dsimp [H]; omega)
    have hα : 16 * (d + 1) ∈ C :=
      stretch ((show BernsteinRatHeight (16 : ℚ) 4 by unfold BernsteinRatHeight; decide).mul hd') (by dsimp [H]; omega)
    have hρ : 4 * (d + 1) ^ (2 : ℕ) ∈ C :=
      stretch ((show BernsteinRatHeight (4 : ℚ) 2 by unfold BernsteinRatHeight; decide).mul (hd'.pow 2)) (by dsimp [H]; omega)
    have hK : 1024 * ((k + l : ℕ) : ℚ) ∈ C :=
      stretch ((show BernsteinRatHeight (1024 : ℚ) 10 by unfold BernsteinRatHeight; decide).mul hkl) (by dsimp [H]; omega)
    simp only [e, meshExpressions, literals, square, cube, Set.union_subset_iff,
      Set.singleton_subset_iff, show ((k - 1 + (l - 1) : ℕ) : ℚ) = d from rfl,
      hA', hM', hε', h0, h1, h2, h3, h8, h16, h32, h46, hd0, hd1, hd2, hd3, hd2', hα, hρ, hK,
      and_self]
  have width_cap : e.1.width H ≤ bernsteinMeshRegisterHeight k l B ∧
      e.2.1.width H ≤ bernsteinMeshRegisterHeight k l B ∧
      e.2.2.1.width H ≤ bernsteinMeshRegisterHeight k l B ∧
      e.2.2.2.width H ≤ bernsteinMeshRegisterHeight k l B := by
    simp only [e, meshExpressions, width, square, cube]
    change _ ≤ 1024 * (H + 1) ∧ _ ≤ 1024 * (H + 1) ∧
      _ ≤ 1024 * (H + 1) ∧ _ ≤ 1024 * (H + 1)
    omega
  obtain ⟨hEta, hn, hN, hJ⟩ := width_cap
  intro q hq
  change q ∈ e.1.trace.registers ∪ e.2.1.trace.registers ∪ e.2.2.1.trace.registers ∪
    e.2.2.2.trace.registers at hq
  rcases hq with ((ha | hb) | hc) | hj
  · exact ((bounded e.1 (fun a ha => hC (Or.inl (Or.inl (Or.inl ha))))) _ ha).mono hEta
  · exact ((bounded e.2.1 (fun a ha => hC (Or.inl (Or.inl (Or.inr ha))))) _ hb).mono hn
  · exact ((bounded e.2.2.1 (fun a ha => hC (Or.inl (Or.inr ha)))) _ hc).mono hN
  · exact ((bounded e.2.2.2 (fun a ha => hC (Or.inr ha))) _ hj).mono hJ

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
