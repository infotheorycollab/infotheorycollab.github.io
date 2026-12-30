import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Sliding-window entropy for the carry-jitter maximum

For a finitely supported carry distribution, the mass of an interval of length
`L` ending at `z` is the convolution with an unnormalized uniform window.
The sum of the entropy contributions of these masses is discretely concave in
`L`, as required by the carry-jitter maximization over interval lengths.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

/-- Mass in the `L` consecutive integers ending at `z`. -/
noncomputable def carryWindowMass (p : ℤ → ℝ) (L : ℕ) (z : ℤ) : ℝ :=
  ∑ j ∈ Finset.range L, p (z - (j : ℤ))

/-- Entropy sum of the unnormalized convolution windows. -/
noncomputable def carryWindowEntropy (p : ℤ → ℝ) (L : ℕ) : ℝ :=
  ∑' z : ℤ, Real.negMulLog (carryWindowMass p L z)

private theorem carryWindowMass_nonneg (p : ℤ → ℝ) (hp : ∀ z, 0 ≤ p z)
    (L : ℕ) (z : ℤ) :
    0 ≤ carryWindowMass p L z :=
  Finset.sum_nonneg fun j _ => hp (z - (j : ℤ))

private theorem carryWindowMass_succ_last (p : ℤ → ℝ) (L : ℕ) (z : ℤ) :
    carryWindowMass p (L + 1) z = carryWindowMass p L z + p (z - (L : ℤ)) :=
  Finset.sum_range_succ _ _

private theorem carryWindowMass_succ_first (p : ℤ → ℝ) (L : ℕ) (z : ℤ) :
    carryWindowMass p (L + 1) z = carryWindowMass p L (z - 1) + p z := by
  unfold carryWindowMass
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  omega

private theorem negMulLog_window_submodular {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.negMulLog (a + b + c) + Real.negMulLog b ≤
      Real.negMulLog (a + b) + Real.negMulLog (b + c) := by
  by_cases h : a + c = 0
  · have ha0 : a = 0 := by linarith
    have hc0 : c = 0 := by linarith
    simp [ha0, hc0]
  have hd : 0 < a + c := lt_of_le_of_ne (add_nonneg ha hc) (Ne.symm h)
  let u := a / (a + c)
  let v := c / (a + c)
  have hu : 0 ≤ u := div_nonneg ha hd.le
  have hv : 0 ≤ v := div_nonneg hc hd.le
  have huv : u + v = 1 := by
    dsimp [u, v]
    rw [← add_div, div_self h]
  have hleft : u * (a + b + c) + v * b = a + b := by
    dsimp [u, v]
    field_simp [h]
    ring
  have hright : v * (a + b + c) + u * b = b + c := by
    dsimp [u, v]
    field_simp [h]
    ring
  have hA : a + b + c ∈ Set.Ici (0 : ℝ) := add_nonneg (add_nonneg ha hb) hc
  have hB : b ∈ Set.Ici (0 : ℝ) := hb
  have h₁ := Real.concaveOn_negMulLog.2 hA hB hu hv huv
  have h₂ := Real.concaveOn_negMulLog.2 hA hB hv hu (by simpa [add_comm] using huv)
  simp only [smul_eq_mul] at h₁ h₂
  rw [hleft] at h₁
  rw [hright] at h₂
  have hfull : u * Real.negMulLog (a + b + c) + v * Real.negMulLog (a + b + c) =
      Real.negMulLog (a + b + c) := by rw [← add_mul, huv, one_mul]
  have hempty : u * Real.negMulLog b + v * Real.negMulLog b = Real.negMulLog b := by
    rw [← add_mul, huv, one_mul]
  linarith only [h₁, h₂, hfull, hempty]

private theorem carryWindowEntropy_summable (p : ℤ → ℝ) (m : ℤ)
    (hp : ∀ z, z < 0 ∨ m < z → p z = 0) (L : ℕ) :
    Summable (fun z : ℤ => Real.negMulLog (carryWindowMass p L z)) := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (0 : ℤ) (m + (L : ℤ))) ?_
  intro z hz
  have hmass : carryWindowMass p L z = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjL : j < L := Finset.mem_range.mp hj
    have hj' : (j : ℤ) < (L : ℤ) := by exact_mod_cast hjL
    have hj₀ : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
    apply hp
    simp only [Finset.mem_Icc] at hz
    omega
  rw [hmass, Real.negMulLog_zero]

/-- Unnormalized entropy of the sliding-window masses is concave as a sequence:
the slope from length `L + 1` to `L + 2` is at most the preceding slope. -/
theorem carryWindowEntropy_discreteConcave (p : ℤ → ℝ) (m : ℤ)
    (hnonneg : ∀ z, 0 ≤ p z) (hsupport : ∀ z, z < 0 ∨ m < z → p z = 0) (L : ℕ) :
    carryWindowEntropy p (L + 2) + carryWindowEntropy p L ≤
      2 * carryWindowEntropy p (L + 1) := by
  let f (n : ℕ) (z : ℤ) := Real.negMulLog (carryWindowMass p n z)
  have hs (n : ℕ) : Summable (f n) := carryWindowEntropy_summable p m hsupport n
  let shift : ℤ ≃ ℤ := Equiv.subRight 1
  have hs_shift (n : ℕ) : Summable (fun z : ℤ => f n (z - 1)) :=
    shift.summable_iff.mpr (hs n)
  have hsum_shift (n : ℕ) : (∑' z : ℤ, f n (z - 1)) = ∑' z : ℤ, f n z :=
    shift.tsum_eq (f n)
  have hpoint (z : ℤ) :
      f (L + 2) z + f L (z - 1) ≤ f (L + 1) (z - 1) + f (L + 1) z := by
    have hlast : z - 1 - (L : ℤ) = z - ((L + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    have hh := negMulLog_window_submodular
      (hnonneg (z - ((L + 1 : ℕ) : ℤ))) (carryWindowMass_nonneg p hnonneg L (z - 1))
      (hnonneg z)
    dsimp only [f]
    rw [carryWindowMass_succ_first p (L + 1) z,
      carryWindowMass_succ_last p L (z - 1), carryWindowMass_succ_first p L z,
      hlast]
    have hcomm : carryWindowMass p L (z - 1) + p (z - ((L + 1 : ℕ) : ℤ)) =
        p (z - ((L + 1 : ℕ) : ℤ)) + carryWindowMass p L (z - 1) := add_comm _ _
    rw [hcomm]
    exact hh
  have hi := ((hs (L + 2)).add (hs_shift L)).tsum_le_tsum hpoint
    ((hs_shift (L + 1)).add (hs (L + 1)))
  rw [(hs (L + 2)).tsum_add (hs_shift L), (hs_shift (L + 1)).tsum_add (hs (L + 1)),
    hsum_shift, hsum_shift, ← two_mul] at hi
  exact hi

/-- For a carry law supported in `[0,m]`, the window mass can also be evaluated
by filtering the carry support instead of summing over the noise positions. -/
theorem carryWindowMass_eq_sum_support (p : ℤ → ℝ) (m : ℤ)
    (hsupport : ∀ z, z < 0 ∨ m < z → p z = 0) (L : ℕ) (z : ℤ) :
    carryWindowMass p L z =
      ∑ j ∈ Finset.Icc (0 : ℤ) m, if z - (L : ℤ) < j ∧ j ≤ z then p j else 0 := by
  classical
  let s := (Finset.range L).filter (fun j : ℕ => z - (j : ℤ) ∈ Finset.Icc (0 : ℤ) m)
  let t := (Finset.Icc (0 : ℤ) m).filter (fun j => z - (L : ℤ) < j ∧ j ≤ z)
  have hs : carryWindowMass p L z = ∑ i ∈ s, p (z - (i : ℤ)) := by
    unfold carryWindowMass
    dsimp only [s]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · rfl
    · apply hsupport
      simp only [Finset.mem_Icc] at h
      omega
  rw [hs, ← Finset.sum_filter]
  change (∑ i ∈ s, p (z - (i : ℤ))) = ∑ j ∈ t, p j
  refine Finset.sum_bij (fun i _ => z - (i : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have ⟨hiL, him⟩ := Finset.mem_filter.mp hi
    have hiL' : (i : ℤ) < (L : ℤ) := by exact_mod_cast Finset.mem_range.mp hiL
    exact Finset.mem_filter.mpr ⟨him, by omega⟩
  · intro i _ j _ heq
    omega
  · intro j hj
    have ⟨hjm, hjz⟩ := Finset.mem_filter.mp hj
    have hz₀ : 0 ≤ z - j := by omega
    have hzlt : z - j < (L : ℤ) := by omega
    have hcast : ((z - j).toNat : ℤ) = z - j := Int.toNat_of_nonneg hz₀
    refine ⟨(z - j).toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
    · have hlt : ((z - j).toNat : ℤ) < (L : ℤ) := by rwa [hcast]
      exact_mod_cast hlt
    · rwa [hcast, sub_sub_cancel]
    · rw [hcast, sub_sub_cancel]

run_cmd do
  for result in #[``carryWindowMass, ``carryWindowEntropy,
      ``carryWindowEntropy_discreteConcave, ``carryWindowMass_eq_sum_support] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
