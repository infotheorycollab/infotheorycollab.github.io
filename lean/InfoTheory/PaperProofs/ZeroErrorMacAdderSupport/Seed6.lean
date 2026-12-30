import InfoTheory.PaperProofs.ZeroErrorMacAdderSupport.Defs

/-!
# Six-Bit `15 × 16` Seed Certificate

Formally certifies via `decide +kernel` that the six-bit `15 × 16` seed `(A₀, B₀)`
(Appendix A) is uniquely decodable (`IsAdderMACCode 6`), satisfies `|A₀| = 15`, `|B₀| = 16`,
`|C₀| = 12`, `|E₀| = 3`, `B̄₀ = B₀`, and satisfies the exact constant-drop identity
`S₀(b) - S₀(b') = 2` on every cross-collision `e + b = ē' + b'` with `e, e' ∈ E₀`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ZeroErrorMacAdder

open InfoTheory

/-- Decode a natural number into a 6-bit word (coordinate 0 least significant). -/
def bits6 (a : ℕ) (i : Fin 6) : Fin 2 :=
  Fin.ofNat 2 (a / 2 ^ i.val)

/-- Encode a 6-bit word as a natural number in `{0, …, 63}`. -/
def ofBits6 (x : Fin 6 → Fin 2) : ℕ :=
  ∑ i : Fin 6, (x i).1 * 2 ^ i.val

/-- The 15-word first codebook `A₀` of the six-bit seed. -/
def seedA0 : Finset (Fin 6 → Fin 2) :=
  ({3, 4, 7, 10, 14, 17, 21, 27, 32, 36, 42, 49, 56, 59, 60} : Finset ℕ).image bits6

/-- The 16-word second codebook `B₀` of the six-bit seed. -/
def seedB0 : Finset (Fin 6 → Fin 2) :=
  ({8, 9, 16, 18, 24, 29, 30, 31, 32, 33, 34, 39, 45, 47, 54, 55} : Finset ℕ).image bits6

/-- Integer score `S₀(b) = wt(b >> 2) - 1 ∈ {0, 1, 2}` on 6-bit words. -/
def seedS0 (b : Fin 6 → Fin 2) : ℤ :=
  ((b 2).1 + (b 3).1 + (b 4).1 + (b 5).1 : ℤ) - 1

/-- Complement-closed core `C₀ = A₀ ∩ Ā₀`. -/
def seedC0 : Finset (Fin 6 → Fin 2) :=
  seedA0 ∩ codeCompl seedA0

/-- Exceptional set `E₀ = A₀ \ C₀`. -/
def seedE0 : Finset (Fin 6 → Fin 2) :=
  seedA0 \ seedC0

theorem seedA0_card : seedA0.card = 15 := by decide +kernel

theorem seedB0_card : seedB0.card = 16 := by decide +kernel

theorem seedC0_card : seedC0.card = 12 := by decide +kernel

theorem seedE0_card : seedE0.card = 3 := by decide +kernel

theorem seedB0_compl_closed : codeCompl seedB0 = seedB0 := by decide +kernel

/-- Base-three signature of the coordinate sum of two 6-bit words. -/
def sig6 (p : (Fin 6 → Fin 2) × (Fin 6 → Fin 2)) : ℕ :=
  ∑ i : Fin 6, ((p.1 i).1 + (p.2 i).1) * 3 ^ i.val

set_option maxRecDepth 10000 in
theorem seed_sig6_card : ((seedA0 ×ˢ seedB0).image sig6).card = 240 := by
  decide +kernel

/-- The six-bit `15 × 16` seed is uniquely decodable. -/
theorem seed_isAdderMACCode : IsAdderMACCode 6 seedA0 seedB0 := by
  have hEq : ((seedA0 ×ˢ seedB0).image sig6).card = (seedA0 ×ˢ seedB0).card := by
    rw [seed_sig6_card, Finset.card_product, seedA0_card, seedB0_card]
  intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
  have hInj := Finset.injOn_of_card_image_eq hEq
  have hSig : sig6 (a₁, b₁) = sig6 (a₂, b₂) := by
    unfold sig6
    exact Finset.sum_congr rfl fun i _ => by simp only; rw [heq i]
  have hPair := hInj (Finset.mem_product.2 ⟨ha₁, hb₁⟩) (Finset.mem_product.2 ⟨ha₂, hb₂⟩) hSig
  exact ⟨congrArg Prod.fst hPair, congrArg Prod.snd hPair⟩

/-- Exact constant-drop identity `S₀(b) - S₀(b') = 2` on all cross-collisions `e + b = ē' + b'`. -/
theorem seed_const_drop :
    ∀ e ∈ seedE0, ∀ e' ∈ seedE0, ∀ b ∈ seedB0, ∀ b' ∈ seedB0,
      (∀ i : Fin 6, (e i).1 + (b i).1 = (bitCompl e' i).1 + (b' i).1) →
      seedS0 b - seedS0 b' = 2 := by
  decide +kernel

end InfoTheory.PaperProofs.ZeroErrorMacAdder
