import InfoTheory.PaperProofs.NofDisjointnessCollisionBarriersSupport.ProtocolModel
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Cited External Literature Input (Lemma 2)

Encodes **Lemma 2** (Sherstov and Storozhenko, *IEEE FOCS 2024*, pp. 433–462; full version
`arXiv:2410.20094`, Theorem 3.15) as an explicit Lean hypothesis structure (never a Lean `axiom`),
together with a non-vacuity check showing that the rank-testing protocol predicate is inhabited.
-/

namespace InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers

open Finset
open scoped BigOperators

/-- Worst-case error of a two-party randomized protocol `P` on `RANK_{F, m, m}^{r₀, m}`:
    `P` outputs `true` for full rank `m` and `false` for rank `r₀`, with error at most `ε`
    on every input pair `(A, B)` with `rank(A + B) ∈ {r₀, m}`. -/
def SolvesRankPromise {F : Type} [Field F] [Fintype F] {m c : ℕ} (r₀ : ℕ) (ε : ℝ)
    (P : TwoPartyRandProtocol (Matrix (Fin m) (Fin m) F) (Matrix (Fin m) (Fin m) F) Bool c) : Prop :=
  ∀ A B : Matrix (Fin m) (Fin m) F,
    ((A + B).rank = m →
      ∑ r : P.R, P.probR.pmf r *
        (if P.output r ((P.tree r).transcript A B) = true then (0 : ℝ) else 1) ≤ ε) ∧
    ((A + B).rank = r₀ →
      ∑ r : P.R, P.probR.pmf r *
        (if P.output r ((P.tree r).transcript A B) = false then (0 : ℝ) else 1) ≤ ε)

/-- **Lemma 2 (Sherstov–Storozhenko, FOCS 2024 / arXiv:2410.20094, Theorem 3.15).**
    There exists an absolute constant `c₀ > 0` such that for every finite field `F` and all
    integers `m > r₀ ≥ 0`, every public-coin randomized two-party protocol distinguishing
    `rank_F(A + B) = r₀` from `rank_F(A + B) = m` with worst-case error at most
    `1/2 - (1/4) |F|^{-r₀/3}` requires at least `c₀ (1 + r₀² log₂ |F|)` bits of communication. -/
structure SherstovStorozhenkoRankLB where
  c₀ : ℝ
  hc₀ : 0 < c₀
  lower_bound :
    ∀ (F : Type) [Field F] [Fintype F] (m r₀ c : ℕ), r₀ < m →
      ∀ (P : TwoPartyRandProtocol (Matrix (Fin m) (Fin m) F) (Matrix (Fin m) (Fin m) F) Bool c),
        SolvesRankPromise r₀
          ((1 / 2 : ℝ) - (1 / 4 : ℝ) * ((Fintype.card F : ℝ) ^ (-(r₀ : ℝ) / 3))) P →
        c₀ * (1 + (r₀ : ℝ) ^ 2 * log2 (Fintype.card F : ℝ)) ≤ (c : ℝ)

/-- Non-vacuity witness: for any finite field `F` and `m`, the rank-promise predicate is inhabited
    by a zero-error protocol (Alice sends `A` and Bob sends `B` in `2 * c_mat` bits, or simply
    via a bijection `Matrix (Fin m) (Fin m) F ↪ (Fin k → Bool)`). Here we exhibit a concrete
    zero-error protocol for `F = ZMod 2`, `m = 1`, `r₀ = 0`, `c = 2`. -/
theorem solvesRankPromise_nonvacuous :
    ∃ P : TwoPartyRandProtocol (Matrix (Fin 1) (Fin 1) (ZMod 2))
        (Matrix (Fin 1) (Fin 1) (ZMod 2)) Bool 2,
      SolvesRankPromise 0 0 P := by
  let fA : Matrix (Fin 1) (Fin 1) (ZMod 2) → Fin 1 → Bool := fun A _ => decide (A 0 0 = 1)
  let fB : Matrix (Fin 1) (Fin 1) (ZMod 2) → Fin 1 → Bool := fun B _ => decide (B 0 0 = 1)
  let T : TwoPartyDetTree (Matrix (Fin 1) (Fin 1) (ZMod 2))
      (Matrix (Fin 1) (Fin 1) (ZMod 2)) 2 := TwoPartyDetTree.ofSimultaneous fA fB
  let P : TwoPartyRandProtocol (Matrix (Fin 1) (Fin 1) (ZMod 2))
      (Matrix (Fin 1) (Fin 1) (ZMod 2)) Bool 2 :=
    { R := Unit
      probR := ProbDist.uniform
      tree := fun _ => T
      output := fun _ τ => xor (τ 0) (τ 1) }
  refine ⟨P, fun A B => ?_⟩
  have hT : T.transcript A B = Fin.append (fA A) (fB B) :=
    TwoPartyDetTree.ofSimultaneous_transcript fA fB A B
  have h0 : T.transcript A B 0 = decide (A 0 0 = 1) := by
    rw [hT]; rfl
  have h1 : T.transcript A B 1 = decide (B 0 0 = 1) := by
    rw [hT]; rfl
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hxor : xor (T.transcript A B 0) (T.transcript A B 1) = decide ((A + B) 0 0 = 1) := by
    rw [h0, h1]
    rcases hz2 (A 0 0) with ha | ha <;> rcases hz2 (B 0 0) with hb | hb <;>
      simp [Matrix.add_apply, ha, hb] <;> decide
  have hrank : (A + B).rank = if (A + B) 0 0 = 1 then 1 else 0 := by
    rcases hz2 ((A + B) 0 0) with h | h
    · have hzero : A + B = 0 := by ext i j; fin_cases i; fin_cases j; exact h
      rw [hzero, if_neg (by decide)]; exact Matrix.rank_zero
    · rw [if_pos h]
      have hne : A + B ≠ 0 := by
        intro hz
        have := congrFun (congrFun hz 0) 0
        rw [h] at this; exact one_ne_zero this
      have hle : (A + B).rank ≤ 1 := Matrix.rank_le_height (A + B)
      have hpos : 0 < (A + B).rank := by
        by_contra h0'
        have hr0 : (A + B).rank = 0 := Nat.eq_zero_of_not_pos h0'
        have hbot : LinearMap.range (A + B).mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp hr0
        apply hne
        ext i j
        have hmem : (A + B).mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) := by
          rw [← hbot]; exact ⟨Pi.single j 1, rfl⟩
        have hz : (A + B).mulVecLin (Pi.single j 1) = 0 := by simpa using hmem
        have hzi := congrFun hz i
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hzi
      omega
  constructor
  · intro hm
    have h1' : (A + B) 0 0 = 1 := by
      by_contra hne
      rw [if_neg hne] at hrank; omega
    simp [P, hxor, h1']
  · intro hr0
    have h0' : (A + B) 0 0 ≠ 1 := by
      intro h1'
      rw [if_pos h1'] at hrank; omega
    simp only [P, ProbDist.uniform, Fintype.sum_unique, Fintype.card_unique, Nat.cast_one,
      div_one, one_mul, hxor, h0', decide_false, ↓reduceIte, le_rfl]

end InfoTheory.PaperProofs.NofDisjointnessCollisionBarriers
