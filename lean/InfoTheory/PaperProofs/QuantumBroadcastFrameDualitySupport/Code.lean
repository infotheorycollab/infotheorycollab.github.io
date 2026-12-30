import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Flag

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace CQ
open scoped ComplexOrder
open Filter
variable {L M X Y : Type} {d : ℕ} [Fintype L] [Fintype M] [Fintype Y]

def recover (p : ProbDist L) (m : L → M) (a : Wire L) (ε : ℝ) : Prop :=
  ∃ D : M → Matrix (Fin a.dim) (Fin a.dim) ℂ,
    (∀ j, (D j).PosSemidef) ∧ ∑ j, D j = 1 ∧
      1 - ε ≤ ∑ l, p.pmf l * ((D (m l) * (a.atLabel l).mat).trace).re

def count (n : ℕ) (r : ℝ) : ℕ := max 1 ⌊(2:ℝ) ^ ((n:ℝ)*r)⌋₊
abbrev Msg (n : ℕ) (r : Rate) := Fin (count n r.1) × Fin (count n r.2)

instance count_nonempty (n : ℕ) (r : ℝ) : Nonempty (Fin (count n r)) :=
  ⟨⟨0,lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩⟩

def prior (n : ℕ) (r : Rate) : ProbDist (Msg n r) := ProbDist.uniform

variable (N : Channel X Y d)

def code (n : ℕ) (r : Rate) (ε : ℝ) (xs : List (Input (Msg n r) X)) : Prop :=
  xs.length = n ∧
  recover (prior n r) Prod.fst (block (first N) xs) ε ∧
  recover (prior n r) Prod.snd (block (second N) xs) ε

def achievable : Set Rate := {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∃ xs, code N n r ε xs}

def capacity : Set Rate := closure (achievable N)

def lower (n : ℕ) (r ε : ℝ) := max 0 ((1-ε)*log2 (count n r) - 1)

/-- The two finite-code inputs are Fano with message 2 revealed
and the ordinary Fano-Holevo bound. -/
structure CodingLaws : Prop where
  entropy : ∀ (A : Type) [Fintype A] (p : ProbDist A), EntropyLaws p
  flag : ∀ (I A : Type) [Fintype I] [Nonempty I] [Fintype A] (p : ProbDist A), FlagLaws I p
  fano : ∀ (n : ℕ) (r : Rate) (ε : ℝ) (xs : List (Input (Msg n r) X)),
    0 < ε → ε ≤ 1 → code N n r ε xs →
      lower n r.1 ε ≤ cond (prior n r) (block (first N) xs) (label Prod.snd) ∧
      lower n r.2 ε ≤ info (prior n r) (label Prod.snd) (block (second N) xs)

lemma log_count (n : ℕ) (r : ℝ) : (n:ℝ)*r - 1 ≤ log2 (count n r) := by
  have h₁ : (1:ℝ) ≤ count n r := by exact_mod_cast le_max_left 1 _
  have h₂ : (⌊(2:ℝ)^((n:ℝ)*r)⌋₊ : ℝ) ≤ count n r := Nat.cast_le.mpr (le_max_right _ _)
  have h₃ := Nat.lt_floor_add_one ((2:ℝ)^((n:ℝ)*r))
  have he : (2:ℝ)^((n:ℝ)*r-1) ≤ count n r := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one]
    linarith
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_rpow (by norm_num)] at hl
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hl

def cut (ε r : ℝ) := max 0 ((1-ε)*r - ε)

lemma cut_lower {n : ℕ} {ε : ℝ} (h : 0 < ε) (he : ε ≤ 1) (hn : 2 ≤ (n:ℝ)*ε) (r : ℝ) :
    n * cut ε r ≤ lower n r ε := by
  unfold cut lower
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg n),mul_zero]
  exact max_le_max le_rfl (by
    linarith only [h,hn,mul_le_mul_of_nonneg_left (log_count n r) (sub_nonneg.mpr he)])

end CQ

open Lean in
run_cmd do
  for n in #[``CQ.cut_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
