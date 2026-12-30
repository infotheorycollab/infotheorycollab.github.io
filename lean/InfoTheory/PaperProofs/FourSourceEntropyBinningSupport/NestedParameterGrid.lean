import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.CompactBracket
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.NestedParameterRelaxation
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.NestedParameterScore

/-! The finite rational grid for a bounded number of stages and auxiliary letters. -/

open scoped BigOperators
open Filter Topology
open InfoTheory InfoTheory.Problems.FourSourceEntropyCharacterization

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

section

variable {k m B : ℕ} {X : Type} {Y : Fin k → Type}
variable [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

local notation "Ω" => NestedParameterJoint (X := X) (Y := Y) m B
local notation "Param" => NestedParameter (X := X) (Y := Y) m B

abbrev NestedRationalParameter (X : Type) {k : ℕ} (Y : Fin k → Type) (m B : ℕ) :=
  (NestedParameterJoint (X := X) (Y := Y) m B → ℚ) × (Fin (m + 2) → ℚ)

local notation "RatParam" => NestedRationalParameter X Y m B

def liftNestedRationalParameter (qc : RatParam) : Param :=
  (fun u => (qc.1 u : ℝ), fun s => (qc.2 s : ℝ))

/-- Linear score modulus for the rounded joint table and cumulative costs. -/
def nestedScoreSlope (w : Fin (k + 1) → ℚ) : ℚ :=
  ∑ i : Fin (k + 1), |w i| *
    Fin.cases 1 (fun j => 4 * ((Fintype.card (Y j × (Unit ⊕ Fin B ⊕ X)) : ℚ) +
      Fintype.card (Unit ⊕ Fin B ⊕ X)) + 1) i

theorem nestedScoreSlope_nonneg (w : Fin (k + 1) → ℚ) :
    0 ≤ nestedScoreSlope (X := X) (Y := Y) (B := B) w :=
  Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.cases_succ]
      positivity)

theorem nestedScore_grid_modulus (P Q : ProbDist Ω) (a b : Fin (m + 2) → ℝ)
    (w : Fin (k + 1) → ℚ) {t : ℝ} (ht : 0 < t) (hPQ : 2 * tvDistance P Q ≤ t * t)
    (hCost : ∀ s, |a s - b s| ≤ t) :
    |dot (fun i => (w i : ℝ)) (nestedParameterTuple m B (P.pmf, a)) -
      dot (fun i => (w i : ℝ)) (nestedParameterTuple m B (Q.pmf, b))| ≤
      (nestedScoreSlope (X := X) (Y := Y) (B := B) w : ℝ) * t := by
  simp only [dot, ← Finset.sum_sub_distrib, ← mul_sub, nestedScoreSlope, Rat.cast_sum,
    Rat.cast_mul, Finset.sum_mul, Rat.cast_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((nestedTuple_grid_modulus P Q a b ht hPQ hCost i).trans_eq ?_)
    (abs_nonneg _)
  congr 1
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Rat.cast_natCast]

def nestedGridPoints (upper n : ℕ) : Finset RatParam :=
  let M := jointCostGridWidth (Fintype.card Ω) upper n
  (Finset.univ : Finset (Ω × ((Ω → Fin (M + 1)) × (Fin (m + 2) → Fin (M + 1))))).image
    fun point =>
      letI : Inhabited Ω := ⟨point.1⟩
      (Dmbc.decode point.2.1, fun s => costGridValue (upper : ℚ) (point.2.2 s))

def nestedGridRadius (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)

private theorem nestedGridRadius_pos (n : ℕ) : 0 < nestedGridRadius n := by
  unfold nestedGridRadius
  positivity

/-- The rational outer grid stores decoded tables, so the same lift works at every precision. -/
def nestedOuterGrid (p : X × (∀ j : Fin k, Y j) → ℚ) (w : Fin (k + 1) → ℚ) :
    RationalOuterGrid RatParam where
  points := nestedGridPoints (nestedCostCap X m)
  score n qc := rationalNestedScore qc.1 qc.2 w (nestedGridRadius n)
  violation n qc := rationalNestedViolation p qc.1 qc.2 (nestedGridRadius n / (4 * ((m : ℚ) + 1)))
  error n := (1 + nestedScoreSlope (X := X) (Y := Y) (B := B) w +
    (nestedViolationSlope (X := X) (Y := Y) (m := m) (B := B) : ℚ)) * nestedGridRadius n

theorem nestedGridPoints_valid {upper n : ℕ} {qc : RatParam}
    (hqc : qc ∈ nestedGridPoints upper n) :
    liftNestedRationalParameter qc ∈ nestedParameterDomain (upper : ℝ) := by
  unfold nestedGridPoints at hqc
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hqc
  letI : Inhabited Ω := ⟨r.1⟩
  have hM : 0 < jointCostGridWidth (Fintype.card Ω) upper n := by
    unfold jointCostGridWidth
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.succ_pos _) _)
  refine ⟨Dmbc.decode_simplex r.2.1, ?_, ?_⟩
  · exact fun s => (costGridValue_mem hM _ (by positivity) (r.2.2 s)).1
  · intro s
    change (costGridValue (upper : ℚ) (r.2.2 s) : ℝ) ≤ (upper : ℝ)
    simpa only [Rat.cast_natCast] using (costGridValue_mem hM (upper : ℚ) (by positivity) (r.2.2 s)).2

theorem nestedOuterGrid_error_ge (p : X × (∀ j : Fin k, Y j) → ℚ)
    (w : Fin (k + 1) → ℚ) (n : ℕ) :
    nestedGridRadius n ≤ (nestedOuterGrid (m := m) (B := B) p w).error n := by
  calc
    nestedGridRadius n = 1 * nestedGridRadius n := (one_mul _).symm
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (nestedGridRadius_pos n).le
      linarith [nestedScoreSlope_nonneg (X := X) (Y := Y) (B := B) w,
        show (0 : ℚ) ≤ (nestedViolationSlope (X := X) (Y := Y) (m := m) (B := B) : ℚ) by positivity]

theorem nestedOuterGrid_eval (P : ProbDist (X × (∀ j : Fin k, Y j)))
    {p : X × (∀ j : Fin k, Y j) → ℚ} (hp : ∀ xy, (p xy : ℝ) = P.pmf xy)
    (w : Fin (k + 1) → ℚ) (n : ℕ) {qc : RatParam}
    (hqc : qc ∈ (nestedOuterGrid (m := m) (B := B) p w).points n) :
    |((nestedOuterGrid (m := m) (B := B) p w).score n qc : ℝ) -
      dot (fun i => (w i : ℝ)) (nestedParameterTuple m B (liftNestedRationalParameter qc))| ≤
        ((nestedOuterGrid (m := m) (B := B) p w).error n : ℝ) ∧
    |((nestedOuterGrid (m := m) (B := B) p w).violation n qc : ℝ) -
      nestedParameterViolation P (liftNestedRationalParameter qc)| ≤
        ((nestedOuterGrid (m := m) (B := B) p w).error n : ℝ) := by
  have hvalid := nestedGridPoints_valid hqc
  let Q : ProbDist Ω := ⟨(liftNestedRationalParameter qc).1, hvalid.1.1, hvalid.1.2⟩
  have hq (u : Ω) : (qc.1 u : ℝ) = Q.pmf u := rfl
  have hError : (nestedGridRadius n : ℝ) ≤ ((nestedOuterGrid (m := m) (B := B) p w).error n : ℝ) := by
    exact_mod_cast nestedOuterGrid_error_ge (m := m) (B := B) p w n
  refine ⟨(rationalNestedScore_error Q hq qc.2 w (nestedGridRadius_pos n)).trans hError, ?_⟩
  have hp' : 0 < nestedGridRadius n / (4 * ((m : ℚ) + 1)) :=
    div_pos (nestedGridRadius_pos n) (by positivity)
  refine (rationalNestedViolation_error P Q hp hq qc.2 hp').trans ?_
  push_cast
  calc _ = (nestedGridRadius n : ℝ) := by field_simp
    _ ≤ _ := hError

theorem nestedOuterGrid_cover (P : ProbDist (X × (∀ j : Fin k, Y j)))
    (p : X × (∀ j : Fin k, Y j) → ℚ) (w : Fin (k + 1) → ℚ) (n : ℕ) {x : Param}
    (hx : x ∈ nestedParameterDomain (nestedCostCap X m : ℝ)) :
    ∃ y ∈ (nestedOuterGrid (m := m) (B := B) p w).points n,
      |dot (fun i => (w i : ℝ)) (nestedParameterTuple m B (liftNestedRationalParameter y)) -
       dot (fun i => (w i : ℝ)) (nestedParameterTuple m B x)| ≤ ((nestedOuterGrid (m := m) (B := B) p w).error n : ℝ) ∧
      |nestedParameterViolation P (liftNestedRationalParameter y) - nestedParameterViolation P x| ≤
        ((nestedOuterGrid (m := m) (B := B) p w).error n : ℝ) := by
  let Q : ProbDist Ω := ⟨x.1, hx.1.1, hx.1.2⟩
  let u₀ := Classical.choice (probDist_nonempty Q)
  letI : Inhabited Ω := ⟨u₀⟩
  let upper := nestedCostCap X m
  let t : ℝ := 1 / ((n : ℝ) + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨r, a, hJoint, hCost⟩ := jointCostGrid_covers Q upper (nestedCostCap_pos X m) n x.2 hx.2
  refine ⟨(Dmbc.decode r, fun s => costGridValue (upper : ℚ) (a s)), ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨(u₀, r, a), Finset.mem_univ _, rfl⟩
  · refine (nestedScore_grid_modulus (jointCostGridLaw r) Q _ x.2 w ht hJoint hCost).trans ?_
    simp only [nestedOuterGrid, nestedGridRadius, Rat.cast_mul, Rat.cast_add, Rat.cast_div,
      Rat.cast_one, Rat.cast_natCast]
    refine mul_le_mul_of_nonneg_right ?_ ht.le
    linarith [show (0 : ℝ) ≤ (nestedViolationSlope (m := m) (B := B) (X := X) (Y := Y) : ℝ) by positivity]
  · refine (nestedParameterViolation_grid_modulus P (jointCostGridLaw r) Q _ x.2 ht ht1 hJoint hCost).trans ?_
    simp only [nestedOuterGrid, nestedGridRadius, Rat.cast_mul, Rat.cast_add, Rat.cast_div,
      Rat.cast_one, Rat.cast_natCast]
    have hSlope : 0 ≤ (nestedScoreSlope (X := X) (Y := Y) (B := B) w : ℝ) := by
      exact_mod_cast nestedScoreSlope_nonneg (X := X) (Y := Y) (B := B) w
    exact mul_le_mul_of_nonneg_right (by linarith) ht.le

theorem nestedOuterGrid_error_tendsto (p : X × (∀ j : Fin k, Y j) → ℚ)
    (w : Fin (k + 1) → ℚ) :
    Tendsto (fun n => ((nestedOuterGrid (m := m) (B := B) p w).error n : ℝ)) atTop (𝓝 0) := by
  let C : ℝ := 1 + (nestedScoreSlope (X := X) (Y := Y) (B := B) w : ℝ) +
    (nestedViolationSlope (X := X) (Y := Y) (m := m) (B := B) : ℝ)
  have h : Tendsto (fun n : ℕ => C * (1 / ((n : ℝ) + 1))) atTop (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [nestedOuterGrid, nestedGridRadius, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_one,
    Rat.cast_natCast, mul_zero, C] using h


end

open Lean in
run_cmd do
  for result in #[``nestedGridPoints_valid, ``nestedOuterGrid_eval, ``nestedOuterGrid_cover,
      ``nestedOuterGrid_error_tendsto] do
    let axioms ← collectAxioms result
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {result}: {axioms}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
