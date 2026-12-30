import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.CertCheck

/-!
# Certificates for Unrestricted Two-Input Circuits

Rational copositive certificates at `d₁ = 1/20`, `d₂ = 247/2500` for the five gate/coordinate types
(constant, unary in the fresh coordinate, unary in the other coordinate, parity, conjunction),
checked by kernel evaluation, and their transport to all `16` gates and both coordinates.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-- Gate with truth table `t` (bit `i` is the value at the input with code `i`). -/
def ttGate (K t : ℕ) : (Fin K → Bool) → Bool :=
  fun u => t.testBit (∑ j : Fin K, if u j then 2 ^ j.1 else 0)

lemma k2_split_ok : (0 : ℚ) ≤ 1 / 20 ∧ (1 / 20 : ℚ) ≤ 1 / 2 ∧ (0 : ℚ) ≤ 247 / 2500 ∧
    (247 / 2500 : ℚ) ≤ 1 / 2 := by norm_num

/-- The split `d₁ = 1/20`, `d₂ = 247/2500`, with total noise `3473/25000`. -/
noncomputable def k2Split : NoiseSplit := ratSplit (1 / 20) (247 / 2500) k2_split_ok

/-- Truth tables of the five representatives. -/
def k2Rep : Fin 5 → ℕ := ![0, 10, 12, 6, 8]

/-- Output probabilities of the five representatives, coordinate `0` fresh. -/
def k2P : Fin 5 → List ℚ := ![[1/20, 1/20, 1/20, 1/20],
  [3473/25000, 21527/25000, 3473/25000, 21527/25000],
  [1/20, 1/20, 19/20, 19/20],
  [3473/25000, 21527/25000, 21527/25000, 3473/25000],
  [1/20, 1/20, 3473/25000, 21527/25000]]

/-- Certificates of the five representatives. -/
def k2Cert : Fin 5 → CopCert := ![⟨[0, 0, 0, 0], -1/20,
  [[],
   [],
   [],
   []],
  [[0, 0, 0, 0],
   [0, 0, 0, 0],
   [0, 0, 0, 0],
   [0, 0, 0, 0]]⟩,
  ⟨[0, 325947541/625000000, 0, 0], -3473/25000,
  [[],
   [0, 9027/12500, 0, 0],
   [],
   []],
  [[17293151/50000000, 0, 0, 0],
   [-17293151/50000000, 0, 0, 0],
   [17293151/50000000, 0, 0, 0],
   [-17293151/50000000, 0, 0, 0]]⟩,
  ⟨[0, 0, 810001/1000000, 0], -1/20,
  [[],
   [],
   [0, 0, 9/10, 0],
   []],
  [[10897247/50000000, 0, 0, 0],
   [10897247/50000000, 0, 0, 0],
   [-10897247/50000000, 0, 0, 0],
   [-10897247/50000000, 0, 0, 0]]⟩,
  ⟨[0, 0, 0, 325947541/625000000], -3473/25000,
  [[],
   [],
   [],
   [0, 9027/12500, 9027/12500, 0]],
  [[17293151/50000000, 0, 0, 0],
   [-17293151/50000000, 0, 0, 0],
   [-17293151/50000000, 0, 0, 0],
   [17293151/50000000, 0, 0, 0]]⟩,
  ⟨[0, 1/10000, 1613/10000, 5449/10000], -1/20,
  [[],
   [0, 1/10000, 0, 0],
   [0, 0, 643/5000, 0],
   [0, -1/10000, -124/3125, 34119/50000]],
  [[10868523/50000000, 0, 0, 0],
   [10730527/50000000, 3452873/100000000, 0, 0],
   [16011669/100000000, 1156087/100000000, 1529707/5000000, 0],
   [-30409799/100000000, -1324297/50000000, -802169/5000000, 533297/25000000]]⟩]

lemma k2Cert_ok : ∀ r : Fin 5,
    (k2Cert r).gateOk (ttGate 2 (k2Rep r)) {0} (1 / 20) (247 / 2500) (k2P r) 1 := by
  decide +kernel

/-- Slot permutation: identity or the transposition. -/
def k2Perm (b : Bool) : Equiv.Perm (Fin 2) := if b then Equiv.swap 0 1 else 1

lemma k2_classify : ∀ b₀ b₁ b₂ b₃ : Bool, ∀ j : Fin 2, ∃ (r : Fin 5) (sw a₀ a₁ b : Bool),
    k2Perm sw 0 = j ∧ ∀ u₀ u₁ : Bool,
      (if u₁ then (if u₀ then b₃ else b₂) else (if u₀ then b₁ else b₀)) =
        npnGate (ttGate 2 (k2Rep r)) (k2Perm sw) ![a₀, a₁] b ![u₀, u₁] := by
  decide +kernel

theorem k2_localCert (φ : (Fin 2 → Bool) → Bool) (j : Fin 2) : LocalCert k2Split φ {j} 1 := by
  obtain ⟨r, sw, a₀, a₁, b, hj, h⟩ := k2_classify (φ ![false, false]) (φ ![true, false])
    (φ ![false, true]) (φ ![true, true]) j
  have hφ : φ = npnGate (ttGate 2 (k2Rep r)) (k2Perm sw) ![a₀, a₁] b := by
    funext u
    have hu : u = ![u 0, u 1] := by funext i; fin_cases i <;> rfl
    have h1 := h (u 0) (u 1)
    rw [← hu] at h1
    rw [← h1]
    conv_lhs => rw [hu]
    cases u 0 <;> cases u 1 <;> rfl
  have hc := (CopCert.localCert k2_split_ok (k2Cert_ok r)).npn (k2Perm sw) ![a₀, a₁] b
  rw [← hφ] at hc
  have hF : ({0} : Finset (Fin 2)).map (k2Perm sw).toEmbedding = {j} := by
    rw [Finset.map_singleton]; exact congrArg _ hj
  rw [hF] at hc
  simpa [k2Split] using hc

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
