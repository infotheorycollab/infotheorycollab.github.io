import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ForneyAchievabilityModel
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ConstantWeight

/-! Product codebook moments for erasure decoding. -/

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

open InfoTheory.Bridge Problems.ZeroUndetectedErrorCapacity
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A transmitted output is erased only if a competing codeword can
produce it. This is the union bound before averaging over the codebook. -/
private theorem erasure_indicator_le_competitor_count (W : DMC X Y) {n M : ℕ}
    (enc : Fin M → Fin n → X) (m : Fin M) (y : Fin n → Y)
    (hm : 0 < (W.power n).trans (enc m) y) :
    (if uniqueSupportDecoder W enc y ≠ some m then (1 : ℝ) else 0) ≤
      ∑ j ∈ Finset.univ.erase m, if 0 < (W.power n).trans (enc j) y then (1 : ℝ) else 0 := by
  have hnonneg (j : Fin M) :
      0 ≤ (if 0 < (W.power n).trans (enc j) y then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  by_cases herr : uniqueSupportDecoder W enc y ≠ some m
  · have hex : ∃ j, j ≠ m ∧ 0 < (W.power n).trans (enc j) y := by
      by_contra h
      apply herr
      refine (uniqueSupportDecoder_spec W enc y m).mpr ⟨hm, fun j hj => ?_⟩
      by_contra hjm
      exact h ⟨j, hjm, hj⟩
    obtain ⟨j, hjm, hj⟩ := hex
    simpa only [if_pos herr, if_pos hj] using
      (Finset.single_le_sum (s := Finset.univ.erase m)
        (f := fun j => if 0 < (W.power n).trans (enc j) y then (1 : ℝ) else 0)
        (fun k _ => hnonneg k) (Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ j⟩))
  · simpa only [if_neg herr] using Finset.sum_nonneg (fun j _ => hnonneg j)

/-- The mean erasure contribution of an output is bounded by its
probability times the truncated union bound for competing codewords. -/
theorem expected_erasure_output_le (W : DMC X Y) (P : ProbDist X) (n M : ℕ)
    (m : Fin M) (y : Fin n → Y) :
    let Q := ((W.power n).joint (iidDist P n)).snd
    (∑ enc : Fin M → Fin n → X, codebookProb P n M enc *
      (if uniqueSupportDecoder W enc y ≠ some m then (W.power n).trans (enc m) y else 0)) ≤
      Q.pmf y * min 1 ((M : ℝ) * compatibilityMass (W.power n) (iidDist P n) y) := by
  let Q := ((W.power n).joint (iidDist P n)).snd
  let p (x : Fin n → X) := (W.power n).trans x y
  let q (x : Fin n → X) := if 0 < p x then (1 : ℝ) else 0
  let prob := codebookProb P n M
  let e (enc : Fin M → Fin n → X) :=
    if uniqueSupportDecoder W enc y ≠ some m then p (enc m) else 0
  let mass := compatibilityMass (W.power n) (iidDist P n) y
  change (∑ enc, prob enc * e enc) ≤ Q.pmf y * min 1 ((M : ℝ) * mass)
  rw [mul_min_of_nonneg _ _ (Q.nonneg y), mul_one]
  have hp (x : Fin n → X) : 0 ≤ p x := (W.power n).nonneg x y
  have hmass : (∑ x, (iidDist P n).pmf x * q x) = mass := by
    simp only [q, mass, p, compatibilityMass, mul_ite, mul_one, mul_zero]
  refine le_min ?_ ?_
  · calc
      _ ≤ ∑ enc, prob enc * p (enc m) := Finset.sum_le_sum fun enc _ =>
        mul_le_mul_of_nonneg_left (by dsimp [e]; split_ifs <;> first | exact le_rfl | apply hp)
          (codebookProb_nonneg P n M enc)
      _ = Q.pmf y := iidDist_sum_coord (iidDist P n) p m
  · have hpoint (enc : Fin M → Fin n → X) : e enc ≤ p (enc m) *
        (∑ j ∈ Finset.univ.erase m, q (enc j)) := by
      by_cases hpos : 0 < p (enc m)
      · simpa only [e, q, p, mul_ite, mul_one, mul_zero] using
          mul_le_mul_of_nonneg_left (erasure_indicator_le_competitor_count W enc m y hpos)
            (hp (enc m))
      · have hz := le_antisymm (le_of_not_gt hpos) (hp (enc m))
        simp [e, hz]
    calc
      _ ≤ ∑ enc, prob enc * (p (enc m) * ∑ j ∈ Finset.univ.erase m, q (enc j)) :=
        Finset.sum_le_sum fun enc _ =>
          mul_le_mul_of_nonneg_left (hpoint enc) (codebookProb_nonneg P n M enc)
      _ = ∑ j ∈ Finset.univ.erase m, ∑ enc, prob enc * (p (enc m) * q (enc j)) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ j ∈ Finset.univ.erase m, Q.pmf y * mass := by
        refine Finset.sum_congr rfl fun j hj => ?_
        exact (iidDist_sum_two_coords (iidDist P n) p q (Ne.symm (Finset.mem_erase.mp hj).1)).trans
          (congrArg ((Q.pmf y) * ·) hmass)
      _ ≤ ∑ _ : Fin M, Q.pmf y * mass :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun _ _ _ => mul_nonneg (Q.nonneg y) (compatibilityMass_nonneg _ _ _))
      _ = Q.pmf y * ((M : ℝ) * mass) := by simp; ring

private theorem truncated_le_rpow {z ρ : ℝ} (hz : 0 ≤ z) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    min 1 z ≤ z ^ ρ := by
  by_cases h : z ≤ 1
  · calc
      min 1 z = z := min_eq_right h
      _ = z ^ (1 : ℝ) := (Real.rpow_one z).symm
      _ ≤ z ^ ρ := Real.rpow_le_rpow_of_exponent_ge' hz h hρ hρ₁
  · rw [min_eq_left (le_of_lt (lt_of_not_ge h))]
    exact Real.one_le_rpow (le_of_lt (lt_of_not_ge h)) hρ

private theorem prod_fractional_moment {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (ha : ∀ j, 0 ≤ a j) (ρ : ℝ) :
    (∏ j ∈ s, a j) ^ ρ = ∏ j ∈ s, a j ^ ρ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj,
        Real.mul_rpow (ha j) (Finset.prod_nonneg fun k _ => ha k), ih]

/-- At most twice the target code size can be used before expurgation.
The factor of two costs only a constant in the mean erasure bound. -/
theorem expected_msg_erasure_le (W : DMC X Y) (P : ProbDist X)
    (n M : ℕ) (m : Fin M) {R ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hM : (M : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R)) :
    (∑ enc : Fin M → Fin n → X, codebookProb P n M enc *
      zueMsgError W n M enc (uniqueSupportDecoder W enc) m) ≤
      (2 : ℝ) ^ ρ * ((2 : ℝ) ^ (R * ρ) *
        (∑ y, (W.joint P).snd.pmf y * compatibilityMass W P y ^ ρ)) ^ n := by
  let Q := (W.joint P).snd
  let mass := compatibilityMass W P
  let A := ∑ y, Q.pmf y * mass y ^ ρ
  have hbound (y : Fin n → Y) :
      min 1 ((M : ℝ) * ∏ j, mass (y j)) ≤
        (2 : ℝ) ^ ρ * ((2 : ℝ) ^ (R * ρ)) ^ n * ∏ j, mass (y j) ^ ρ := by
    let u := ∏ j, mass (y j)
    have hu : 0 ≤ u := Finset.prod_nonneg fun j _ => compatibilityMass_nonneg W P (y j)
    calc
      _ ≤ ((M : ℝ) * u) ^ ρ :=
        truncated_le_rpow (mul_nonneg (Nat.cast_nonneg M) hu) hρ.le hρ₁.le
      _ ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * R) * u) ^ ρ :=
        Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg M) hu)
          (mul_le_mul_of_nonneg_right hM hu) hρ.le
      _ = _ := by
        rw [Real.mul_rpow (by positivity) hu,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity), ← Real.rpow_mul (by norm_num),
          show ((n : ℝ) * R) * ρ = (R * ρ) * n by ring, Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
        rw [show u ^ ρ = ∏ j, mass (y j) ^ ρ from
          prod_fractional_moment Finset.univ _ (fun j => compatibilityMass_nonneg W P (y j)) ρ]
  conv_lhs => simp only [zueMsgError, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ y : Fin n → Y, (∏ j, Q.pmf (y j)) * min 1 ((M : ℝ) * ∏ j, mass (y j)) :=
      Finset.sum_le_sum fun y _ => by
        simpa only [forney_output_power, compatibilityMass_power] using
          expected_erasure_output_le W P n M m y
    _ ≤ ∑ y : Fin n → Y, (∏ j, Q.pmf (y j)) *
        ((2 : ℝ) ^ ρ * ((2 : ℝ) ^ (R * ρ)) ^ n * ∏ j, mass (y j) ^ ρ) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hbound y)
        (Finset.prod_nonneg fun j _ => Q.nonneg (y j))
    _ = _ := by
      have he (y : Fin n → Y) :
          (∏ j, Q.pmf (y j)) * ((2 : ℝ) ^ ρ * ((2 : ℝ) ^ (R * ρ)) ^ n * ∏ j, mass (y j) ^ ρ) =
            (2 : ℝ) ^ ρ * ((2 : ℝ) ^ (R * ρ)) ^ n *
              ∏ j, Q.pmf (y j) * mass (y j) ^ ρ := by
        rw [Finset.prod_mul_distrib]
        ring
      simp_rw [he]
      rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin n) y => Q.pmf y * mass y ^ ρ)]
      change (2 : ℝ) ^ ρ * ((2 : ℝ) ^ (R * ρ)) ^ n * (∏ _ : Fin n, A) = _
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow] <;> ring

run_cmd do
  for name in [``expected_erasure_output_le, ``expected_msg_erasure_le] do
    let axioms ← Lean.collectAxioms name
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
