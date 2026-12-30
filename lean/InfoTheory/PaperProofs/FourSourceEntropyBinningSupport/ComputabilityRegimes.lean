import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.NestedSupportComputable
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DegradedPart2d
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart3b

/-! Instantiate the rational support algorithm on the regimes in Theorem 6(c). -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

section
variable {X : Type} {Y : Fin 3 → Type}
variable [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

local notation "cap" => (Fintype.card X + 1) ^ 2

private lemma cap_pos : 1 ≤ cap := by
  have h := Nat.succ_pos (Fintype.card X)
  exact Nat.succ_le_of_lt (pow_pos h _)

/-- Uniform rational computability on the fully degraded chain. -/
theorem rationalFullyDegradedSupport (P : ProbDist (X × (∀ j : Fin 3, Y j))) {p : X × (∀ j : Fin 3, Y j) → ℚ}
    (hp : ∀ xy, (p xy : ℝ) = P.pmf xy) (w : Fin 4 → ℚ)
    (D12 : Channel (Y 0) (Y 1)) (D23 : Channel (Y 1) (Y 2))
    (h12 : sourceChannel P 1 = compChannel (sourceChannel P 0) D12)
    (h23 : sourceChannel P 2 = compChannel (sourceChannel P 1) D23) :
    BoundedNestedSupportComputable (m := 2) (B := cap) P p w :=
  boundedNestedSupportAt_error P hp w cap_pos ((fully_degraded_exact P D12 D23 h12 h23).2.1 _)

/-- Uniform rational computability in every solved sign class of the partially degraded source. -/
theorem rationalPartiallyDegradedSupport (P : ProbDist (X × (∀ j : Fin 3, Y j))) {p : X × (∀ j : Fin 3, Y j) → ℚ}
    (hp : ∀ xy, (p xy : ℝ) = P.pmf xy) (w : Fin 4 → ℚ)
    (D23 : Channel (Y 1) (Y 2))
    (h23 : sourceChannel P 2 = compChannel (sourceChannel P 1) D23)
    (hSol : let a : Fin 4 → ℝ := fun i => (w i : ℝ)
      (0 ≤ a 1 ∧ a 2 ≤ 0 ∧ a 3 ≤ 0) ∨
      (a 1 ≤ 0 ∧ 0 ≤ a 2 ∧ a 3 ≤ 0) ∨
      (a 1 ≤ 0 ∧ 0 ≤ a 2 ∧ 0 ≤ a 3 ∧ (-a 2 ≤ a 0 ∨ a 0 ≤ -(a 2 + a 3))) ∨
      ((∀ j : Fin 3, 0 ≤ a j.succ) ∨ (∀ j : Fin 3, a j.succ ≤ 0))) :
    BoundedNestedSupportComputable (m := 2) (B := cap) P p w := by
  refine boundedNestedSupportAt_error P hp w cap_pos ?_
  let a : Fin 4 → ℝ := fun i => (w i : ℝ)
  rcases hSol with hI | hI' | hII' | hSigns
  · exact partially_degraded_classI P D23 h23 a hI.1 hI.2.1 hI.2.2
  · exact partially_degraded_classI_prime P (degraded_eq_implies_lessNoisy _ _ D23 h23)
      a hI'.1 hI'.2.1 hI'.2.2
  · obtain ⟨v, hv, hvScore⟩ :=
      partially_degraded_classII_prime P D23 h23 a hII'.1 hII'.2.1 hII'.2.2.1 hII'.2.2.2
    have hcap : Fintype.card X + 1 ≤ cap := by nlinarith
    exact ⟨v, RmBounded_mono_stages P (by omega) cap_pos (RmBounded_mono_cap P hcap hv), hvScore⟩
  · exact commonSignOutput_attains P a hSigns

/-- Class I' only needs the less-noisy comparison. -/
theorem rationalLessNoisyClassIPrimeSupport (P : ProbDist (X × (∀ j : Fin 3, Y j))) {p : X × (∀ j : Fin 3, Y j) → ℚ}
    (hp : ∀ xy, (p xy : ℝ) = P.pmf xy) (w : Fin 4 → ℚ)
    (hln : LessNoisy (sourceChannel P 1) (sourceChannel P 2))
    (h1 : w 1 ≤ 0) (h2 : 0 ≤ w 2) (h3 : w 3 ≤ 0) :
    BoundedNestedSupportComputable (m := 2) (B := cap) P p w :=
  boundedNestedSupportAt_error P hp w cap_pos
    (partially_degraded_classI_prime P hln _ (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3))

/-- The additional less-noisy Class I slice attains the same support with one stage. -/
theorem rationalLessNoisyClassISliceSupport (P : ProbDist (X × (∀ j : Fin 3, Y j))) {p : X × (∀ j : Fin 3, Y j) → ℚ}
    (hp : ∀ xy, (p xy : ℝ) = P.pmf xy) (w : Fin 4 → ℚ)
    (hln : LessNoisy (sourceChannel P 1) (sourceChannel P 2))
    (h0 : w 0 ≤ 0) (h1 : 0 ≤ w 1) (h12 : w 1 ≤ -w 2) (h3 : w 3 ≤ 0) :
    BoundedNestedSupportComputable (m := 2) (B := cap) P p w := by
  refine boundedNestedSupportAt_error P hp w cap_pos ?_
  obtain ⟨⟨v, hv, hvScore⟩, _⟩ := partially_degraded_classI_R1 P hln (fun i => (w i : ℝ))
    (by exact_mod_cast h0) (by exact_mod_cast h1) (by exact_mod_cast h12) (by exact_mod_cast h3)
  have hcap : Fintype.card X + 1 ≤ cap := by nlinarith
  exact ⟨v, RmBounded_mono_stages P (by omega) cap_pos (RmBounded_mono_cap P hcap hv), hvScore⟩

end

section

variable {Y : Type} [Fintype Y] [DecidableEq Y]
local notation "Obs" => Fin3Out (Option Bool) (Option Bool) Y

local instance obsDecidableEq : ∀ j : Fin 3, DecidableEq (Obs j)
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Option Bool))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (Option Bool))
  | ⟨2, _⟩ => inferInstanceAs (DecidableEq Y)

/-- Uniform rational computability for binary inputs with two erasures and a finite third output. -/
theorem rationalTwoErasureSupport
    (PX : ProbDist Bool) (W : Channel Bool Y) (a b : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (P : ProbDist (Bool × (∀ j : Fin 3, Obs j)))
    (hPX : P.fst = PX)
    (hP0 : P.map (fun t => (t.1, (t.2 0 : Option Bool))) = jointOfChannel PX (erasureChannelGen a ha0 ha1))
    (hP1 : P.map (fun t => (t.1, (t.2 1 : Option Bool))) = jointOfChannel PX (erasureChannelGen b hb0 hb1))
    (hP2 : P.map (fun t => (t.1, (t.2 2 : Y))) = jointOfChannel PX W)
    {p : Bool × (∀ j : Fin 3, Obs j) → ℚ} (hp : ∀ xy, (p xy : ℝ) = P.pmf xy) (w : Fin 4 → ℚ) :
    BoundedNestedSupportComputable (m := 3) (B := 6) P p w :=
  boundedNestedSupportAt_error P hp w (by norm_num)
    (boundedNested_attains_of_region_eq P _ (by norm_num)
      (two_erasure_binary_exact PX W a b ha0 ha1 hb0 hb1 P hPX hP0 hP1 hP2))

end

open Lean in
run_cmd do
  for result in #[``rationalFullyDegradedSupport, ``rationalPartiallyDegradedSupport,
      ``rationalLessNoisyClassIPrimeSupport, ``rationalLessNoisyClassISliceSupport, ``rationalTwoErasureSupport] do
    let axioms ← collectAxioms result
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {result}: {axioms}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
