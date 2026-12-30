import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputeLog
import InfoTheory.Bridge.ContinuityAndShearer
import Lean.Util.CollectAxioms

/-! Rational cost rounding and an explicit entropy modulus for bounded nested-chain grids. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-- Decode a grid coordinate in the cost interval. -/
def costGridValue {M : ℕ} (upper : ℚ) (r : Fin (M + 1)) : ℚ :=
  upper * (r.val : ℚ) / (M : ℚ)

theorem costGridValue_mem {M : ℕ} (hM : 0 < M) (upper : ℚ) (hupper : 0 ≤ upper)
    (r : Fin (M + 1)) : (costGridValue upper r : ℝ) ∈ Set.Icc 0 (upper : ℝ) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hR : (0 : ℝ) ≤ upper := by exact_mod_cast hupper
  have hr : (r.val : ℝ) ≤ M := by exact_mod_cast (Nat.le_of_lt_succ r.isLt)
  simp only [costGridValue, Set.mem_Icc, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
  exact ⟨by positivity, (div_le_iff₀ hMR).mpr (mul_le_mul_of_nonneg_left hr hR)⟩

/-- Coordinatewise rational rounding from below, with the same denominator at every stage. -/
theorem costGrid_covers {I : Type*} {M : ℕ} (hM : 0 < M) {upper : ℚ} (hupper : 0 < upper)
    (c : I → ℝ) (hc : c ∈ Set.Icc (fun _ => 0) (fun _ => (upper : ℝ))) :
    ∃ r : I → Fin (M + 1), ∀ i, |(costGridValue upper (r i) : ℝ) - c i| ≤ (upper : ℝ) / M := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hR : (0 : ℝ) < upper := by exact_mod_cast hupper
  have hscale0 (i : I) : 0 ≤ c i / (upper : ℝ) := div_nonneg (hc.1 i) hR.le
  have hscale1 (i : I) : c i / (upper : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hR).2
    simpa using hc.2 i
  let r (i : I) : Fin (M + 1) := ⟨⌊(c i / (upper : ℝ)) * M⌋₊, Nat.lt_succ_of_le
    (Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right (hscale1 i) hMR.le))⟩
  refine ⟨r, fun i => ?_⟩
  have hlo := Nat.floor_le (mul_nonneg (hscale0 i) hMR.le)
  have hhi := Nat.lt_floor_add_one ((c i / (upper : ℝ)) * M)
  change ((r i).val : ℝ) ≤ c i / (upper : ℝ) * M at hlo
  change c i / (upper : ℝ) * M < ((r i).val : ℝ) + 1 at hhi
  have hl := mul_le_mul_of_nonneg_left hlo hR.le
  have hh := mul_lt_mul_of_pos_left hhi hR
  have hs : (upper : ℝ) * (c i / (upper : ℝ) * M) = c i * M := by
    field_simp [hR.ne']
  rw [hs] at hl hh
  simp only [costGridValue, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
  have hle := (div_le_iff₀ hMR).2 hl
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, sub_le_iff_le_add, ← add_div]
  exact (le_div_iff₀ hMR).2 (by linarith)

private theorem entropy_grid_modulus {A : Type*} [Fintype A] (P Q : ProbDist A)
    {t : ℝ} (ht : 0 < t) (hPQ : 2 * tvDistance P Q ≤ t * t) :
    |shannonEntropy P - shannonEntropy Q| ≤ 4 * (Fintype.card A : ℝ) * t := by
  classical
  have hpmf (a : A) : |P.pmf a - Q.pmf a| ≤ t * t := by
    have hle := Finset.single_le_sum (s := Finset.univ) (f := fun b => |P.pmf b - Q.pmf b|)
      (fun b _ => abs_nonneg _) (Finset.mem_univ a)
    unfold tvDistance at hPQ
    linarith
  have hent (a : A) : |negPLogP (P.pmf a) - negPLogP (Q.pmf a)| ≤ 4 * t :=
    Dmbc.entropy_modulus ⟨P.nonneg a, pmf_le_one P a⟩ ⟨Q.nonneg a, pmf_le_one Q a⟩ ht (hpmf a)
  simp only [shannonEntropy, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a, |negPLogP (P.pmf a) - negPLogP (Q.pmf a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : A, 4 * t := Finset.sum_le_sum fun a _ => hent a
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- Uniform conditional entropy continuity on a finite probability simplex. -/
theorem condEntropy_grid_modulus {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (g : Ω → A × B) (P Q : ProbDist Ω) {t : ℝ} (ht : 0 < t)
    (hPQ : 2 * tvDistance P Q ≤ t * t) :
    |condEntropy (P.map g) - condEntropy (Q.map g)| ≤
      4 * ((Fintype.card (A × B) : ℝ) + Fintype.card B) * t := by
  have hj : 2 * tvDistance (P.map g) (Q.map g) ≤ t * t :=
    (mul_le_mul_of_nonneg_left (tvDistance_map_le g P Q) (by norm_num)).trans hPQ
  have hs : 2 * tvDistance (P.map g).snd (Q.map g).snd ≤ t * t :=
    (mul_le_mul_of_nonneg_left (tvDistance_snd_le (P.map g) (Q.map g)) (by norm_num)).trans hj
  have hJ := entropy_grid_modulus (P.map g) (Q.map g) ht hj
  have hS := entropy_grid_modulus (P.map g).snd (Q.map g).snd ht hs
  rw [condEntropy, condEntropy, sub_sub_sub_comm, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add hJ hS).trans_eq (by ring)

/-- Common denominator for simplex and cost rounding at entropy radius `1 / (n + 1)`. -/
def jointCostGridWidth (cardJoint upper n : ℕ) : ℕ :=
  (cardJoint * (cardJoint + 1) + upper + 1) * (n + 1) ^ 2

/-- Each rational simplex grid table is a probability law. -/
noncomputable def jointCostGridLaw {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Inhabited Ω]
    {M : ℕ} (r : Ω → Fin (M + 1)) : ProbDist Ω where
  pmf := fun u => (Dmbc.decode r u : ℝ)
  nonneg := (Dmbc.decode_simplex r).1
  sum_one := (Dmbc.decode_simplex r).2

/-- A single rational grid covers the simplex in squared radius and the cost box in radius. -/
theorem jointCostGrid_covers {Ω : Type} {I : Type*} [Fintype Ω] [DecidableEq Ω] [Inhabited Ω]
    (P : ProbDist Ω) (upper : ℕ) (hupper : 0 < upper) (n : ℕ) (c : I → ℝ)
    (hc : c ∈ Set.Icc (fun _ => 0) (fun _ => (upper : ℝ))) :
    let M := jointCostGridWidth (Fintype.card Ω) upper n
    let t : ℝ := 1 / ((n : ℝ) + 1)
    ∃ r : Ω → Fin (M + 1), ∃ a : I → Fin (M + 1),
      2 * tvDistance (jointCostGridLaw r) P ≤ t * t ∧
      ∀ i, |(costGridValue (upper : ℚ) (a i) : ℝ) - c i| ≤ t := by
  let D := Fintype.card Ω
  let M := jointCostGridWidth D upper n
  let t : ℝ := 1 / ((n : ℝ) + 1)
  have hM : 0 < M := Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.succ_pos _) _)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hP : P.pmf ∈ stdSimplex ℝ Ω := ⟨P.nonneg, P.sum_one⟩
  obtain ⟨r, hr⟩ := Dmbc.grid_row hM P.pmf hP
  have hc_cast : c ∈ Set.Icc (fun _ => 0) (fun _ => ((upper : ℚ) : ℝ)) := by
    simpa only [Rat.cast_natCast] using hc
  obtain ⟨a, ha⟩ := costGrid_covers hM
    (show (0 : ℚ) < upper by exact_mod_cast hupper) c hc_cast
  have eM : t * t * (M : ℝ) = (D : ℝ) * ((D : ℝ) + 1) + (upper : ℝ) + 1 := by
    simp only [M, jointCostGridWidth, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, t]
    field_simp <;> ring
  refine ⟨r, a, ?_, fun i => ?_⟩
  · have hTV : 2 * tvDistance (jointCostGridLaw r) P ≤ (D : ℝ) * (((D : ℝ) + 1) / M) := by
      unfold tvDistance
      calc
        _ = ∑ u : Ω, |(Dmbc.decode r u : ℝ) - P.pmf u| := by
          rw [← mul_assoc]
          norm_num [jointCostGridLaw]
        _ ≤ _ := by
          simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D] using
            Finset.sum_le_sum (s := Finset.univ) (fun u _ => hr u)
    refine hTV.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (show (0 : ℝ) < M by exact_mod_cast hM), eM]
    linarith [Nat.cast_nonneg (α := ℝ) upper]
  · refine (ha i).trans ?_
    simp only [Rat.cast_natCast]
    have hh : ((upper : ℝ) / M) ≤ t * t := by
      rw [div_le_iff₀ (show (0 : ℝ) < M by exact_mod_cast hM), eM]
      linarith [show 0 ≤ (D : ℝ) * ((D : ℝ) + 1) by positivity]
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left ht1 ht.le])

open Lean in
run_cmd do
  for result in #[``costGridValue_mem, ``costGrid_covers, ``condEntropy_grid_modulus, ``jointCostGrid_covers] do
    let axioms ← collectAxioms result
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {result}: {axioms}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
