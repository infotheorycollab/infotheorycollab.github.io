import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.RationalMinimax
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalInformation
import Lean.Util.CollectAxioms

/-! Theorem 1(f) for a rational joint source table, using certified rational entropy evaluation. -/

open scoped BigOperators
open InfoTheory
open InfoTheory.PaperProofs.PartiallyAsynchronousMac
  (rationalEntropyApprox rationalEntropyApprox_error rationalMarginal rationalMarginal_cast)

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-- Approximate a rational mass table’s entropy with the requested tolerance. -/
def rationalEntropyAt {A : Type*} [Fintype A] (p : A → ℚ) (t : ℚ) : ℚ :=
  rationalEntropyApprox (⌈(1 / t : ℚ)⌉₊ + 1) p

/-- The entropy evaluator meets every positive rational tolerance. -/
theorem rationalEntropyAt_error {A : Type*} [Fintype A] {p : A → ℚ} (P : ProbDist A)
    (hp : ∀ x, (p x : ℝ) = P.pmf x) {t : ℚ} (ht : 0 < t) :
    |(rationalEntropyAt p t : ℝ) - shannonEntropy P| ≤ (t : ℝ) := by
  let n := ⌈(1 / t : ℚ)⌉₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have hlarge : (1 : ℚ) / t ≤ (n : ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hlargeR : (1 : ℝ) / (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlarge
  have hratio : 1 / (n : ℝ) ≤ (t : ℝ) := by
    rw [div_le_iff₀ hnR]
    simpa only [mul_comm] using (div_le_iff₀ htR).mp hlargeR
  exact (rationalEntropyApprox_error P hp hn).trans hratio

private theorem rationalMappedEntropyAt_error {Ω A : Type*} [Fintype Ω] [Fintype A]
    [DecidableEq A] (P : ProbDist Ω) {p : Ω → ℚ} (hp : ∀ x, (p x : ℝ) = P.pmf x)
    (g : Ω → A) {t : ℚ} (ht : 0 < t) :
    |(rationalEntropyAt (rationalMarginal p g) t : ℝ) - shannonEntropy (P.map g)| ≤ (t : ℝ) :=
  rationalEntropyAt_error (p := rationalMarginal p g) (P.map g) (rationalMarginal_cast P hp g) ht

/-- Approximate the conditional entropy of a pair obtained by mapping a rational table. -/
def rationalMappedCondEntropyAt {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (p : Ω → ℚ) (g : Ω → A × B) (t : ℚ) : ℚ :=
  rationalEntropyAt (rationalMarginal p g) (t / 2) - rationalEntropyAt (rationalMarginal p (Prod.snd ∘ g)) (t / 2)

theorem rationalMappedCondEntropyAt_error {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : ProbDist Ω) {p : Ω → ℚ}
    (hp : ∀ x, (p x : ℝ) = P.pmf x) (g : Ω → A × B) {t : ℚ} (ht : 0 < t) :
    |(rationalMappedCondEntropyAt p g t : ℝ) - condEntropy (P.map g)| ≤ (t : ℝ) := by
  have ht2 : 0 < t / 2 := by positivity
  have hJ := rationalEntropyAt_error (P.map g) (rationalMarginal_cast P hp g) ht2
  have hS := rationalEntropyAt_error (P.map (Prod.snd ∘ g))
    (rationalMarginal_cast P hp (Prod.snd ∘ g)) ht2
  simp only [rationalMappedCondEntropyAt, Rat.cast_sub, condEntropy, snd_eq_map, InfoTheory.Bridge.map_comp_eq]
  rw [sub_sub_sub_comm, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  push_cast at hJ hS
  linarith

private def sourceInputEntropyAt {X : Type} {Y : Fin 3 → Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (Y j)] (p : X × (∀ j : Fin 3, Y j) → ℚ) (t : ℚ) : ℚ :=
  rationalEntropyAt (rationalMarginal p Prod.fst) t

private def sourceOutputEntropyAt {X : Type} {Y : Fin 3 → Type} [Fintype X]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (p : X × (∀ j : Fin 3, Y j) → ℚ) (j : Fin 3) (t : ℚ) : ℚ :=
  rationalEntropyAt (rationalMarginal p (fun x => x.2 j)) t

private def sourceConditionalEntropyAt {X : Type} {Y : Fin 3 → Type} [Fintype X]
    [DecidableEq X] [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (p : X × (∀ j : Fin 3, Y j) → ℚ) (j : Fin 3) (t : ℚ) : ℚ :=
  rationalMappedCondEntropyAt p (fun x => (x.2 j, x.1)) t

/-- Rational evaluation of the nonpositive-input support directions from the joint probability
    table and an oracle for strict mixed-sign directions on the output plane. -/
def rationalFourSourceSupportAt {X : Type} {Y : Fin 3 → Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (p : X × (∀ j : Fin 3, Y j) → ℚ) (a ε : ℚ) (w : Fin 3 → ℚ)
    (query : (Fin 3 → ℚ) → ℚ → ℚ) : ℚ :=
  rationalNonpositiveInputAt (fun j => Fintype.card (Y j)) a ε w
    (sourceInputEntropyAt p) (sourceOutputEntropyAt p) (sourceConditionalEntropyAt p) query

set_option maxHeartbeats 400000 in
/-- **Theorem 1(f)**: for every rational probability table and signed rational weight with
    nonpositive input coordinate, the algorithm achieves the requested accuracy from oracle
    queries in the two strict mixed-sign output patterns, allowing permutations. -/
theorem rationalFourSourceSupportAt_error {X : Type} {Y : Fin 3 → Type} [Fintype X]
    [DecidableEq X] [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) {p : X × (∀ j : Fin 3, Y j) → ℚ}
    (hp : ∀ x, (p x : ℝ) = P.pmf x) {a ε : ℚ} (ha : 0 ≤ a) (hε : 0 < ε) (w : Fin 3 → ℚ)
    (query : (Fin 3 → ℚ) → ℚ → ℚ)
    (hquery : ∀ u t, 0 < t → (∀ j, u j ≠ 0) → (∃ j, 0 < u j) → (∃ j, u j < 0) →
        |(query u t : ℝ) - kSourceSupport P (Fin.cases 0 fun j => (u j : ℝ))| ≤ (t : ℝ)) :
    |(rationalFourSourceSupportAt p a ε w query : ℝ) -
      kSourceSupport P (Fin.cases (-(a : ℝ)) fun j => (w j : ℝ))| ≤ (ε : ℝ) := by
  have hX (t : ℚ) (ht : 0 < t) : |(sourceInputEntropyAt p t : ℝ) - sourceHX P| ≤ (t : ℝ) := by
    unfold sourceInputEntropyAt sourceHX
    rw [fst_eq_map]
    exact rationalMappedEntropyAt_error P hp Prod.fst ht
  have hY (j : Fin 3) (t : ℚ) (ht : 0 < t) : |(sourceOutputEntropyAt p j t : ℝ) - sourceHY P j| ≤ (t : ℝ) := by
    unfold sourceOutputEntropyAt sourceHY
    exact rationalMappedEntropyAt_error P hp (fun x => x.2 j) ht
  have hYX (j : Fin 3) (t : ℚ) (ht : 0 < t) :
      |(sourceConditionalEntropyAt p j t : ℝ) - sourceHYGivenX P j| ≤ (t : ℝ) := by
    unfold sourceConditionalEntropyAt sourceHYGivenX
    exact rationalMappedCondEntropyAt_error P hp (fun x => (x.2 j, x.1)) ht
  unfold rationalFourSourceSupportAt
  exact rationalNonpositiveInputAt_error P (a := a) (ε := ε) ha hε w
    (sourceInputEntropyAt p) (sourceOutputEntropyAt p) (sourceConditionalEntropyAt p) query hX hY hYX hquery

open Lean in
run_cmd do
  for decl in [``rationalEntropyAt_error, ``rationalMappedCondEntropyAt_error, ``rationalFourSourceSupportAt_error] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
