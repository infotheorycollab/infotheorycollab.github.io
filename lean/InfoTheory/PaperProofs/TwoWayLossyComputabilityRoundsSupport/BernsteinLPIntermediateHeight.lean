import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinRatEncoding

/-! # Intermediate heights in exact arithmetic

Integers in an arithmetic trace are included as rationals of denominator one.
For an unordered finite fold we include the accumulator for every subset, which
covers any initial segment of a concrete enumeration.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open scoped BigOperators

structure ArithmeticHeightTrace (α : Type) where
  result : α
  registers : Set ℚ

namespace ArithmeticHeightTrace

def bounded {α : Type} (e : ArithmeticHeightTrace α) (B : ℕ) : Prop :=
  ∀ q ∈ e.registers, BernsteinRatHeight q B

theorem bounded.mono {α : Type} {e : ArithmeticHeightTrace α} {B C : ℕ}
    (h : e.bounded B) (hBC : B ≤ C) : e.bounded C :=
  fun q hq => (h q hq).mono hBC

def exact {α : Type} (encode : α → ℚ) (a : α) : ArithmeticHeightTrace α :=
  ⟨a, {encode a}⟩

def unary {α β : Type} (encode : β → ℚ) (f : α → β) (a : ArithmeticHeightTrace α) :
    ArithmeticHeightTrace β :=
  ⟨f a.result, insert (encode (f a.result)) a.registers⟩

def binary {α β σ : Type} (encode : σ → ℚ) (f : α → β → σ)
    (a : ArithmeticHeightTrace α) (b : ArithmeticHeightTrace β) : ArithmeticHeightTrace σ :=
  ⟨f a.result b.result, insert (encode (f a.result b.result)) (a.registers ∪ b.registers)⟩

theorem exact_bounded {α : Type} {encode : α → ℚ} {a : α} {B : ℕ}
    (h : BernsteinRatHeight (encode a) B) : (exact encode a).bounded B := by
  intro q hq
  have heq : q = encode a := hq
  rwa [heq]

theorem unary_bounded {α β : Type} {encode : β → ℚ} {f : α → β} {a : ArithmeticHeightTrace α}
    {B : ℕ} (ha : a.bounded B) (hr : BernsteinRatHeight (encode (f a.result)) B) :
    (unary encode f a).bounded B := by
  intro q hq
  rcases (Set.mem_insert_iff.mp hq) with h | h
  · rwa [h]
  · exact ha q h

theorem binary_bounded {α β σ : Type} {encode : σ → ℚ} {f : α → β → σ}
    {a : ArithmeticHeightTrace α} {b : ArithmeticHeightTrace β} {B : ℕ}
    (ha : a.bounded B) (hb : b.bounded B)
    (hr : BernsteinRatHeight (encode (f a.result b.result)) B) :
    (binary encode f a b).bounded B := by
  intro q hq
  rcases (Set.mem_insert_iff.mp hq) with h | h
  · rwa [h]
  · exact h.elim (ha q) (hb q)

def rational (a : ℚ) : ArithmeticHeightTrace ℚ := exact id a
def natural (a : ℕ) : ArithmeticHeightTrace ℕ := exact (fun n => (n : ℚ)) a

theorem rational_bounded {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) :
    (rational q).bounded B := exact_bounded h

theorem natural_bounded {n B : ℕ} (h : n ≤ 2 ^ B) :
    (natural n).bounded B := exact_bounded (BernsteinRatHeight.natCast h)

def sub (a b : ArithmeticHeightTrace ℚ) : ArithmeticHeightTrace ℚ := binary id (· - ·) a b
def mul (a b : ArithmeticHeightTrace ℚ) : ArithmeticHeightTrace ℚ := binary id (· * ·) a b
def neg (a : ArithmeticHeightTrace ℚ) : ArithmeticHeightTrace ℚ := unary id Neg.neg a

theorem rational_mem (x : ℚ) : (rational x).result ∈ (rational x).registers := rfl

theorem mul_mem (a b : ArithmeticHeightTrace ℚ) : (mul a b).result ∈ (mul a b).registers :=
  Set.mem_insert _ _

theorem sub_mem (a b : ArithmeticHeightTrace ℚ) : (sub a b).result ∈ (sub a b).registers :=
  Set.mem_insert _ _

theorem mul_bounded {a b : ArithmeticHeightTrace ℚ} {B C : ℕ} (ha : a.bounded B)
    (hb : b.bounded C) (hra : a.result ∈ a.registers) (hrb : b.result ∈ b.registers) :
    (mul a b).bounded (B + C) :=
  binary_bounded (ha.mono (Nat.le_add_right _ _)) (hb.mono (Nat.le_add_left _ _))
    ((ha _ hra).mul (hb _ hrb))

theorem sub_bounded {a b : ArithmeticHeightTrace ℚ} {B C : ℕ} (ha : a.bounded B)
    (hb : b.bounded C) (hra : a.result ∈ a.registers) (hrb : b.result ∈ b.registers) :
    (sub a b).bounded (B + C + 1) :=
  binary_bounded (ha.mono (by omega)) (hb.mono (by omega)) ((ha _ hra).sub (hb _ hrb))

theorem neg_bounded {a : ArithmeticHeightTrace ℚ} {B : ℕ} (ha : a.bounded B)
    (hr : a.result ∈ a.registers) : (neg a).bounded B :=
  unary_bounded ha (ha _ hr).neg

def sum {ι : Type} [Fintype ι] (f : ι → ArithmeticHeightTrace ℚ) :
    ArithmeticHeightTrace ℚ :=
  ⟨∑ i, (f i).result, {q | (∃ i, q ∈ (f i).registers) ∨
    ∃ s : Finset ι, q = ∑ i ∈ s, (f i).result}⟩

def prod {ι : Type} [Fintype ι] (f : ι → ArithmeticHeightTrace ℚ) :
    ArithmeticHeightTrace ℚ :=
  ⟨∏ i, (f i).result, {q | (∃ i, q ∈ (f i).registers) ∨
    ∃ s : Finset ι, q = ∏ i ∈ s, (f i).result}⟩

theorem sum_mem {ι : Type} [Fintype ι] (f : ι → ArithmeticHeightTrace ℚ) :
    (sum f).result ∈ (sum f).registers := Or.inr ⟨Finset.univ, rfl⟩

theorem prod_mem {ι : Type} [Fintype ι] (f : ι → ArithmeticHeightTrace ℚ) :
    (prod f).result ∈ (prod f).registers := Or.inr ⟨Finset.univ, rfl⟩

theorem sum_bounded {ι : Type} [Fintype ι] {f : ι → ArithmeticHeightTrace ℚ} {B : ℕ}
    (hf : ∀ i, (f i).bounded B) (hm : ∀ i, (f i).result ∈ (f i).registers) :
    (sum f).bounded (Fintype.card ι * (B + 1)) := by
  intro q hq
  change (∃ i, q ∈ (f i).registers) ∨ ∃ s : Finset ι, q = ∑ i ∈ s, (f i).result at hq
  rcases hq with ⟨i, hi⟩ | ⟨s, hs⟩
  · exact (hf i _ hi).mono (by
      have hcard := Fintype.card_pos_iff.mpr ⟨i⟩
      exact (Nat.le_succ B).trans (Nat.le_mul_of_pos_left _ hcard))
  · rw [hs]
    exact (BernsteinRatHeight.sum s _ (fun i _ => hf i _ (hm i))).mono
      (Nat.mul_le_mul_right _ (Finset.card_le_univ s))

theorem prod_bounded {ι : Type} [Fintype ι] {f : ι → ArithmeticHeightTrace ℚ} {B : ℕ}
    (hf : ∀ i, (f i).bounded B) (hm : ∀ i, (f i).result ∈ (f i).registers) :
    (prod f).bounded (Fintype.card ι * B) := by
  intro q hq
  change (∃ i, q ∈ (f i).registers) ∨ ∃ s : Finset ι, q = ∏ i ∈ s, (f i).result at hq
  rcases hq with ⟨i, hi⟩ | ⟨s, hs⟩
  · exact (hf i _ hi).mono (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.mpr ⟨i⟩))
  · rw [hs]
    exact (BernsteinRatHeight.prod s _ (fun i _ => hf i _ (hm i))).mono
      (Nat.mul_le_mul_right _ (Finset.card_le_univ s))

end ArithmeticHeightTrace

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
