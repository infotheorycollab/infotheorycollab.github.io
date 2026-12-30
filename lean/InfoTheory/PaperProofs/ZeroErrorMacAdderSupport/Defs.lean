import InfoTheory.Core.ZeroError
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic

/-!
# Shared Definitions for Zero-Error Binary Adder MAC Paper Proofs

Provides bitwise complement, basic invariances of `IsAdderMACCode`, block-flattening
equivalences, and Definition 1 (`PathAllowanceCode`) together with its restriction to
an ordinary uniquely decodable pair (`ud_of_pathAllowanceCode`).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ZeroErrorMacAdder

open InfoTheory

/-- Bitwise complement on binary vectors `Fin d → Fin 2`. -/
def bitCompl {d : ℕ} (x : Fin d → Fin 2) : Fin d → Fin 2 :=
  fun i => ⟨1 - (x i).1, by omega⟩

@[simp]
theorem bitCompl_val {d : ℕ} (x : Fin d → Fin 2) (i : Fin d) :
    (bitCompl x i).1 = 1 - (x i).1 := rfl

@[simp]
theorem bitCompl_bitCompl {d : ℕ} (x : Fin d → Fin 2) :
    bitCompl (bitCompl x) = x := by
  funext i
  apply Fin.ext
  have h := (x i).2
  simp [bitCompl]
  omega

theorem bitCompl_involutive (d : ℕ) : Function.Involutive (@bitCompl d) :=
  bitCompl_bitCompl

theorem bitCompl_injective (d : ℕ) : Function.Injective (@bitCompl d) :=
  (bitCompl_involutive d).injective

/-- Complement of a binary codebook `A ⊆ {0,1}^d`. -/
def codeCompl {d : ℕ} (A : Finset (Fin d → Fin 2)) : Finset (Fin d → Fin 2) :=
  A.image bitCompl

@[simp]
theorem mem_codeCompl {d : ℕ} {A : Finset (Fin d → Fin 2)} {x : Fin d → Fin 2} :
    x ∈ codeCompl A ↔ bitCompl x ∈ A := by
  simp only [codeCompl, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨bitCompl x, h, bitCompl_bitCompl x⟩

@[simp]
theorem codeCompl_card {d : ℕ} (A : Finset (Fin d → Fin 2)) :
    (codeCompl A).card = A.card :=
  Finset.card_image_of_injective A (bitCompl_injective d)

@[simp]
theorem codeCompl_codeCompl {d : ℕ} (A : Finset (Fin d → Fin 2)) :
    codeCompl (codeCompl A) = A := by
  ext x
  simp

theorem isAdderMACCode_symm {d : ℕ} {A B : Finset (Fin d → Fin 2)}
    (h : IsAdderMACCode d A B) : IsAdderMACCode d B A := by
  intro b₁ hb₁ b₂ hb₂ a₁ ha₁ a₂ ha₂ heq
  have h' := h a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ (fun i => by have := heq i; omega)
  exact ⟨h'.2, h'.1⟩

theorem isAdderMACCode_mono {d : ℕ} {A B A' B' : Finset (Fin d → Fin 2)}
    (h : IsAdderMACCode d A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    IsAdderMACCode d A' B' :=
  fun a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq =>
    h a₁ (hA ha₁) a₂ (hA ha₂) b₁ (hB hb₁) b₂ (hB hb₂) heq

/-- Complementing the first codebook preserves unique decodability. -/
theorem isAdderMACCode_compl_left {d : ℕ} {A B : Finset (Fin d → Fin 2)}
    (h : IsAdderMACCode d A B) : IsAdderMACCode d (codeCompl A) B := by
  intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
  rw [mem_codeCompl] at ha₁ ha₂
  have hsum : ∀ i : Fin d, (bitCompl a₂ i).1 + (b₁ i).1 = (bitCompl a₁ i).1 + (b₂ i).1 := by
    intro i
    have h1 := (a₁ i).2
    have h2 := (a₂ i).2
    have hi := heq i
    simp only [bitCompl_val]
    omega
  obtain ⟨ha, hb⟩ := h (bitCompl a₂) ha₂ (bitCompl a₁) ha₁ b₁ hb₁ b₂ hb₂ hsum
  exact ⟨(bitCompl_injective d ha).symm, hb⟩

/-- Simultaneous bit-flip by `v` preserves unique decodability. -/
def bitXor {d : ℕ} (v x : Fin d → Fin 2) : Fin d → Fin 2 :=
  fun i => ⟨((v i).1 + (x i).1) % 2, Nat.mod_lt _ (by decide)⟩

theorem bitXor_involutive {d : ℕ} (v : Fin d → Fin 2) : Function.Involutive (bitXor v) := by
  intro x
  funext i
  apply Fin.ext
  have hv := (v i).2
  have hx := (x i).2
  simp only [bitXor]
  omega

theorem bitXor_injective {d : ℕ} (v : Fin d → Fin 2) : Function.Injective (bitXor v) :=
  (bitXor_involutive v).injective

theorem isAdderMACCode_bitXor {d : ℕ} (v : Fin d → Fin 2) {A B : Finset (Fin d → Fin 2)}
    (h : IsAdderMACCode d A B) :
    IsAdderMACCode d (A.image (bitXor v)) (B.image (bitXor v)) := by
  intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
  obtain ⟨a₁', ha₁', rfl⟩ := Finset.mem_image.mp ha₁
  obtain ⟨a₂', ha₂', rfl⟩ := Finset.mem_image.mp ha₂
  obtain ⟨b₁', hb₁', rfl⟩ := Finset.mem_image.mp hb₁
  obtain ⟨b₂', hb₂', rfl⟩ := Finset.mem_image.mp hb₂
  have hsum : ∀ i : Fin d, (a₁' i).1 + (b₁' i).1 = (a₂' i).1 + (b₂' i).1 := by
    intro i
    have hv := (v i).2
    have h1 := (a₁' i).2; have h2 := (a₂' i).2
    have h3 := (b₁' i).2; have h4 := (b₂' i).2
    have hi := heq i
    simp only [bitXor] at hi
    interval_cases (v i).1 <;> omega
  obtain ⟨rfl, rfl⟩ := h a₁' ha₁' a₂' ha₂' b₁' hb₁' b₂' hb₂' hsum
  exact ⟨rfl, rfl⟩

/-- Flatten `m` blocks of length `d` into a single vector of length `m * d`. -/
def flattenWord {m d : ℕ} (w : Fin m → Fin d → Fin 2) : Fin (m * d) → Fin 2 :=
  fun idx => w (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Unflatten a vector of length `m * d` into `m` blocks of length `d`. -/
def unflattenWord {m d : ℕ} (w : Fin (m * d) → Fin 2) : Fin m → Fin d → Fin 2 :=
  fun r i => w (finProdFinEquiv (r, i))

theorem flattenWord_leftInverse (m d : ℕ) :
    Function.LeftInverse (@unflattenWord m d) (@flattenWord m d) := by
  intro w
  funext r i
  simp [unflattenWord, flattenWord]

theorem flattenWord_injective (m d : ℕ) : Function.Injective (@flattenWord m d) :=
  (flattenWord_leftInverse m d).injective

theorem flattenWord_sum_iff {m d : ℕ} (u₁ u₂ v₁ v₂ : Fin m → Fin d → Fin 2) :
    (∀ idx : Fin (m * d),
      (flattenWord u₁ idx).1 + (flattenWord v₁ idx).1 =
      (flattenWord u₂ idx).1 + (flattenWord v₂ idx).1) ↔
    (∀ r : Fin m, ∀ i : Fin d,
      (u₁ r i).1 + (v₁ r i).1 = (u₂ r i).1 + (v₂ r i).1) := by
  constructor
  · intro h r i
    have := h (finProdFinEquiv (r, i))
    simpa [flattenWord] using this
  · intro h idx
    exact h (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Definition 1 (Path-Allowance Code System):
    A tuple `(P, α, φ, B, q)` of blocklength `N ≥ 1` and score range `T ≥ 1` satisfying
    the three-clause path-allowance collision invariant. -/
structure PathAllowanceCode (N T : ℕ) where
  P : Type*
  [fintypeP : Fintype P]
  [decEqP : DecidableEq P]
  P_nonempty : Nonempty P
  hN : 0 < N
  hT : 0 < T
  α : P → ℕ
  φ : P → ℕ → (Fin N → Fin 2)
  B : Finset (Fin N → Fin 2)
  B_nonempty : B.Nonempty
  q : (Fin N → Fin 2) → ℕ
  q_lt : ∀ y ∈ B, q y < T
  inv : ∀ p p' : P, ∀ u u' : ℕ, u ≤ α p → u' ≤ α p' →
    ∀ y ∈ B, ∀ y' ∈ B,
    (∀ i : Fin N, (φ p u i).1 + (y i).1 = (φ p' u' i).1 + (y' i).1) →
    α p = α p' ∧
    ((q y : ℤ) - (q y' : ℤ) = (u' : ℤ) - (u : ℤ)) ∧
    (u = u' → p = p' ∧ y = y')

attribute [instance] PathAllowanceCode.fintypeP PathAllowanceCode.decEqP

/-- Restricting a `PathAllowanceCode` to switch level `u = 0` yields an ordinary
    uniquely decodable code pair `(A, B)` of sizes `|P|` and `|B|`. -/
theorem ud_of_pathAllowanceCode {N T : ℕ} (C : PathAllowanceCode N T) :
    let A : Finset (Fin N → Fin 2) := Finset.univ.image (fun p => C.φ p 0)
    IsAdderMACCode N A C.B ∧ A.card = Fintype.card C.P ∧ A.Nonempty := by
  intro A
  have hInj : Function.Injective (fun p : C.P => C.φ p 0) := by
    intro p p' heq
    obtain ⟨y₀, hy₀⟩ := C.B_nonempty
    have hsum : ∀ i : Fin N, (C.φ p 0 i).1 + (y₀ i).1 = (C.φ p' 0 i).1 + (y₀ i).1 := by
      intro i; dsimp only at heq; rw [heq]
    exact ((C.inv p p' 0 0 (Nat.zero_le _) (Nat.zero_le _) y₀ hy₀ y₀ hy₀ hsum).2.2 rfl).1
  refine ⟨?_, ?_, ?_⟩
  · intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
    obtain ⟨p₁, -, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨p₂, -, rfl⟩ := Finset.mem_image.mp ha₂
    have hres := (C.inv p₁ p₂ 0 0 (Nat.zero_le _) (Nat.zero_le _) b₁ hb₁ b₂ hb₂ heq).2.2 rfl
    exact ⟨congrArg (fun p => C.φ p 0) hres.1, hres.2⟩
  · exact Finset.card_image_of_injective Finset.univ hInj
  · obtain ⟨p₀⟩ := C.P_nonempty
    exact ⟨C.φ p₀ 0, Finset.mem_image_of_mem _ (Finset.mem_univ p₀)⟩

end InfoTheory.PaperProofs.ZeroErrorMacAdder
