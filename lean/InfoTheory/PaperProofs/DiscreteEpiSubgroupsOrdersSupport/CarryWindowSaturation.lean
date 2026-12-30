import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarryWindow

/-!
# Saturation of sliding-window entropy

For a normalized carry law supported in `[0,m]`, every window long enough to
cover the entire range of the carry has two edge regions. Entropy contributions
from one edge are those of the cumulative masses and those from the other edge
are their complements. Full and empty windows contribute zero.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

/-- Cumulative mass at the cut `z` of a law supported in `[0,m]`. -/
noncomputable def carryWindowCDF (p : ℤ → ℝ) (m z : ℤ) : ℝ :=
  ∑ j ∈ Finset.Icc (0 : ℤ) m, if j ≤ z then p j else 0

private theorem carryWindowCDF_of_neg (p : ℤ → ℝ) (m : ℤ) {z : ℤ} (hz : z < 0) :
    carryWindowCDF p m z = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have hj₀ := (Finset.mem_Icc.mp hj).1
  exact ite_eq_right (by omega)

private theorem carryWindowCDF_of_ge (p : ℤ → ℝ) {m z : ℤ} (hz : m ≤ z) :
    carryWindowCDF p m z = ∑ j ∈ Finset.Icc (0 : ℤ) m, p j := by
  apply Finset.sum_congr rfl
  intro j hj
  exact ite_eq_left (le_trans (Finset.mem_Icc.mp hj).2 hz)

private theorem carryWindowMass_of_lt (p : ℤ → ℝ) {m : ℤ}
    (hsupport : ∀ z, z < 0 ∨ m < z → p z = 0) {L : ℕ} {z : ℤ}
    (hL : m ≤ (L : ℤ)) (hz : z < m) :
    carryWindowMass p L z = carryWindowCDF p m z := by
  rw [carryWindowMass_eq_sum_support p m hsupport]
  apply Finset.sum_congr rfl
  intro j hj
  have hj₀ := (Finset.mem_Icc.mp hj).1
  have hjz : z - (L : ℤ) < j := by omega
  simp only [hjz, true_and]

private theorem carryWindowMass_of_middle (p : ℤ → ℝ) {m : ℤ}
    (hsupport : ∀ z, z < 0 ∨ m < z → p z = 0) {L : ℕ} {z : ℤ}
    (hzm : m ≤ z) (hzL : z < (L : ℤ)) :
    carryWindowMass p L z = ∑ j ∈ Finset.Icc (0 : ℤ) m, p j := by
  rw [carryWindowMass_eq_sum_support p m hsupport]
  apply Finset.sum_congr rfl
  intro j hj
  have ⟨hj₀, hjm⟩ := Finset.mem_Icc.mp hj
  exact ite_eq_left ⟨by omega, hjm.trans hzm⟩

private theorem carryWindowMass_of_ge (p : ℤ → ℝ) {m : ℤ}
    (hsupport : ∀ z, z < 0 ∨ m < z → p z = 0) (L : ℕ) {z : ℤ} (hz : m ≤ z) :
    carryWindowMass p L z = (∑ j ∈ Finset.Icc (0 : ℤ) m, p j) -
      carryWindowCDF p m (z - (L : ℤ)) := by
  rw [carryWindowMass_eq_sum_support p m hsupport]
  unfold carryWindowCDF
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hjz : j ≤ z := le_trans (Finset.mem_Icc.mp hj).2 hz
  by_cases h : j ≤ z - (L : ℤ)
  · simp only [not_lt.mpr h, false_and, ite_false, h, ite_true, sub_self]
  · simp only [lt_of_not_ge h, hjz, and_self, ite_true, h, ite_false, sub_zero]

private theorem carryWindow_entropy_edges (p : ℤ → ℝ) {m : ℤ}
    (hsupport : ∀ z, z < 0 ∨ m < z → p z = 0)
    (htotal : ∑ j ∈ Finset.Icc (0 : ℤ) m, p j = 1) {L : ℕ} (hL : m ≤ (L : ℤ)) (z : ℤ) :
    Real.negMulLog (carryWindowMass p L z) =
      Real.negMulLog (carryWindowCDF p m z) + Real.negMulLog (1 - carryWindowCDF p m (z - ↑L)) := by
  by_cases hzm : z < m
  · have hz₀ : z - (L : ℤ) < 0 := by omega
    rw [carryWindowMass_of_lt p hsupport hL hzm, carryWindowCDF_of_neg p m hz₀, sub_zero,
      Real.negMulLog_one, add_zero]
  have hzm' := le_of_not_gt hzm
  rw [carryWindowCDF_of_ge p hzm', htotal, Real.negMulLog_one, zero_add]
  by_cases hzL : z < (L : ℤ)
  · have hz₀ : z - (L : ℤ) < 0 := by omega
    rw [carryWindowMass_of_middle p hsupport hzm' hzL, htotal, carryWindowCDF_of_neg p m hz₀,
      sub_zero]
  · rw [carryWindowMass_of_ge p hsupport L hzm', htotal]

private theorem tsum_add_shift_eq_sum_add (a b : ℤ → ℝ) (s : Finset ℤ)
    (ha₀ : ∀ z ∉ s, a z = 0) (hb₀ : ∀ z ∉ s, b z = 0) (d : ℤ) :
    (∑' z : ℤ, (a z + b (z - d))) = ∑ z ∈ s, (a z + b z) := by
  let shift : ℤ ≃ ℤ := Equiv.subRight d
  have ha : Summable a := summable_of_ne_finset_zero ha₀
  have hb : Summable b := summable_of_ne_finset_zero hb₀
  have hb_shift : Summable (fun z : ℤ => b (z - d)) := shift.summable_iff.mpr hb
  have heq : (∑' z : ℤ, b (z - d)) = ∑' z : ℤ, b z := shift.tsum_eq b
  calc
    (∑' z : ℤ, (a z + b (z - d))) = (∑' z : ℤ, a z) + ∑' z : ℤ, b (z - d) :=
      ha.tsum_add hb_shift
    _ = (∑ z ∈ s, a z) + ∑ z ∈ s, b z := by rw [heq, tsum_eq_sum ha₀, tsum_eq_sum hb₀]
    _ = ∑ z ∈ s, (a z + b z) := by rw [Finset.sum_add_distrib]

/-- Once the window length reaches the carry range, only the two edges
contribute to the entropy sum. -/
theorem carryWindowEntropy_saturates (p : ℤ → ℝ) (m : ℤ)
    (hsupport : ∀ z, z < 0 ∨ m < z → p z = 0)
    (htotal : ∑ j ∈ Finset.Icc (0 : ℤ) m, p j = 1) (L : ℕ) (hL : m ≤ (L : ℤ)) :
    carryWindowEntropy p L =
      ∑ z ∈ Finset.Ico (0 : ℤ) m,
        (Real.negMulLog (carryWindowCDF p m z) + Real.negMulLog (1 - carryWindowCDF p m z)) := by
  let a (z : ℤ) := Real.negMulLog (carryWindowCDF p m z)
  let b (z : ℤ) := Real.negMulLog (1 - carryWindowCDF p m z)
  let s := Finset.Ico (0 : ℤ) m
  have hz_empty (z : ℤ) (hz : z ∉ s) : carryWindowCDF p m z = 0 ∨ carryWindowCDF p m z = 1 := by
    by_cases h : z < 0
    · exact Or.inl (carryWindowCDF_of_neg p m h)
    · have hz' : m ≤ z := by
        dsimp only [s] at hz
        simp only [Finset.mem_Ico] at hz
        omega
      exact Or.inr ((carryWindowCDF_of_ge p hz').trans htotal)
  have hsupport_a (z : ℤ) (hz : z ∉ s) : a z = 0 := by
    dsimp only [a]
    rcases hz_empty z hz with h | h <;> simp only [h, Real.negMulLog_zero, Real.negMulLog_one]
  have hsupport_b (z : ℤ) (hz : z ∉ s) : b z = 0 := by
    dsimp only [b]
    rcases hz_empty z hz with h | h <;>
      simp only [h, sub_self, sub_zero, Real.negMulLog_zero, Real.negMulLog_one]
  have hpoint (z : ℤ) : Real.negMulLog (carryWindowMass p L z) = a z + b (z - (L : ℤ)) :=
    carryWindow_entropy_edges p hsupport htotal hL z
  calc
    carryWindowEntropy p L = ∑' z : ℤ, (a z + b (z - (L : ℤ))) := tsum_congr hpoint
    _ = ∑ z ∈ s, (a z + b z) := tsum_add_shift_eq_sum_add a b s hsupport_a hsupport_b (L : ℤ)

run_cmd do
  for result in #[``carryWindowCDF, ``carryWindowEntropy_saturates] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
