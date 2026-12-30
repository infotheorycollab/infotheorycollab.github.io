import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedThreshold
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.HarrisDecoupling

/-! A sign-type bound including the empty set and both pure types. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

private theorem tilt_pow {m : ℕ} {q z : ℝ} (hq : 0 < q) (hz : 0 ≤ z)
    (hm : m ≠ 0 → z ≠ 0) :
    Real.exp (m * Real.log (z/q)) * q^m = z^m := by
  by_cases h : m = 0
  · simp [h]
  rw [Real.exp_nat_mul, Real.exp_log (div_pos (lt_of_le_of_ne hz (hm h).symm) hq),
    ← mul_pow, div_mul_cancel₀ _ hq.ne']

private theorem tilt_pair {Y Z : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (h : Z ≤ Y) :
    Real.exp (Y * binaryKL ((Z:ℝ)/Y) q) * (q^Z * (1-q)^(Y-Z)) =
      ((Z:ℝ)/Y)^Z * (1-(Z:ℝ)/Y)^(Y-Z) := by
  by_cases hY : Y = 0
  · have hZ : Z = 0 := by omega
    simp [hZ, hY]
  have hy : (0:ℝ) < Y := by positivity
  have hz : (Z:ℝ)/Y ≤ 1 := (div_le_one hy).mpr (by exact_mod_cast h)
  have he : (Y:ℝ) * ((Z:ℝ)/Y) = Z := mul_div_cancel₀ _ hy.ne'
  have hf : (Y:ℝ) * (1-(Z:ℝ)/Y) = ((Y-Z:ℕ):ℝ) := by
    rw [mul_sub, mul_one, he, Nat.cast_sub h]
  have hu (hn : Y-Z ≠ 0) : 1-(Z:ℝ)/Y ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at hf
    exact hn (by exact_mod_cast hf.symm)
  rw [binaryKL, mul_add, ← mul_assoc (Y:ℝ), ← mul_assoc (Y:ℝ), he, hf, Real.exp_add,
    mul_mul_mul_comm, tilt_pow hq.1 (by positivity) (by intro hn; positivity),
    tilt_pow (sub_pos.mpr hq.2) (sub_nonneg.mpr hz) hu]

variable {T : ℕ}

private theorem tilt_mass (C : Finset (Fin T)) (b : Fin T → Bool)
    (u : Fin T → ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hc : ∀ j ∈ C, u j = q) {Z : ℕ} (he : (C.filter fun j => b j).card = Z) :
    Real.exp (C.card * binaryKL ((Z:ℝ)/C.card) q) * bernoulliCubeMass u b =
      bernoulliCubeMass (fun j => if j ∈ C then (Z:ℝ)/C.card else u j) b := by
  have hZ : Z ≤ C.card := he ▸ card_filter_le _ _
  have hf : (C.filter fun j => ¬ b j).card = C.card - Z := by
    have ht := card_filter_add_card_filter_not (s := C) (fun j => b j)
    omega
  have hprod (v : Fin T → ℝ) (r : ℝ) (hv : ∀ j ∈ C, v j = r) :
      bernoulliCubeMass v b = r^Z * (1-r)^(C.card-Z) *
        ∏ j ∈ Cᶜ, if b j then v j else 1-v j := by
    unfold bernoulliCubeMass
    rw [← prod_mul_prod_compl C]
    congr 1
    calc
      _ = ∏ j ∈ C, if b j then r else 1-r := by
        apply prod_congr rfl
        intro j hj
        rw [hv j hj]
      _ = _ := by rw [prod_ite, prod_const, prod_const, he, hf]
  rw [hprod u q hc, hprod _ ((Z:ℝ)/C.card) (by intro j hj; simp [hj]),
    ← mul_assoc, tilt_pair hq hZ]
  congr 1
  exact prod_congr rfl fun j hj => by simp [mem_compl.mp hj]

/-- A specified positive count Z on a subset C of independent bits.
No distributional assumption is needed elsewhere beyond the product law. -/
theorem sign_type_le (C : Finset (Fin T)) (u : Fin T → ℝ)
    (hu : ∀ j, u j ∈ Set.Icc (0:ℝ) 1) {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (hc : ∀ j ∈ C, u j = q) (Z : ℕ) (hZ : Z ≤ C.card) :
    (∑ b : Fin T → Bool, if (C.filter fun j => b j).card = Z then
      bernoulliCubeMass u b else 0) ≤ Real.exp (-(C.card * binaryKL ((Z:ℝ)/C.card) q)) := by
  let v j := if j ∈ C then (Z:ℝ)/C.card else u j
  have hv (j) : v j ∈ Set.Icc (0:ℝ) 1 := by
    unfold v
    split
    · rename_i hj
      exact ⟨by positivity, (div_le_one (by exact_mod_cast card_pos.mpr ⟨j,hj⟩)).mpr
        (by exact_mod_cast hZ)⟩
    · exact hu j
  rw [Real.exp_neg, ← one_div, le_div_iff₀' (Real.exp_pos _), mul_sum]
  conv_rhs => rw [← bernoulliCubeMass_sum v]
  apply sum_le_sum
  intro b _
  split
  · rename_i he
    exact (tilt_mass C b u hq hc he).le
  · rw [mul_zero]
    exact bernoulliCubeMass_nonneg v (fun j => (hv j).1) (fun j => (hv j).2) b

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``sign_type_le
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
