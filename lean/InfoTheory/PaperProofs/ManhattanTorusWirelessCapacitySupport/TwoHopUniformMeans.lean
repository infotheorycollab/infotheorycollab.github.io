import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopRouteLoads
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TorusDistanceMoments

/-! Bounds on the uniform long, short, and diagonal hop counts. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

variable {m : ℕ} [NeZero m]

noncomputable def meanWrappedLength (m : ℕ) [NeZero m] : ℝ :=
  offsetMean (m := m) uniformWrappedLength

private theorem offDiagonal_sum_one (hm : 5 ≤ m) :
    (∑ δ ∈ Finset.univ.erase (0 : ZMod m × ZMod m), (1 : ℝ)) = (m : ℝ) ^ 2 - 1 := by
  have hp : 0 < m := by omega
  have hmul : 1 ≤ m * m := Nat.mul_pos hp hp
  have hz : (0 : ZMod m × ZMod m) ∈ Finset.univ := Finset.mem_univ _
  simp [Finset.card_erase_of_mem hz, Fintype.card_prod, ZMod.card, Nat.cast_sub hmul, pow_two]

private theorem offsetMean_le_one (hm : 5 ≤ m) (f : ZMod m × ZMod m → ℕ)
    (hf₀ : f 0 = 0) (hf : ∀ δ, f δ ≤ 1) : offsetMean f ≤ 1 := by
  have hmr : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hdenom : 0 < (m : ℝ) ^ 2 - 1 := by nlinarith
  unfold offsetMean
  apply (div_le_one hdenom).mpr
  have hz : (0 : ZMod m × ZMod m) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.sum_erase_add _ _ hz, hf₀, Nat.cast_zero, add_zero]
  calc
    _ ≤ ∑ δ ∈ Finset.univ.erase (0 : ZMod m × ZMod m), (1 : ℝ) :=
      Finset.sum_le_sum fun _δ _ => by exact_mod_cast hf _δ
    _ = _ := offDiagonal_sum_one hm

private theorem offsetMean_nonneg (hm : 5 ≤ m) (f : ZMod m × ZMod m → ℕ) :
    0 ≤ offsetMean f := by
  have hmr : (5 : ℝ) ≤ m := by exact_mod_cast hm
  unfold offsetMean
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by nlinarith)

theorem meanParityCost_range (hm : 5 ≤ m) :
    0 ≤ offsetMean (m := m) uniformParityCost ∧ offsetMean (m := m) uniformParityCost ≤ 1 := by
  refine ⟨offsetMean_nonneg hm _, offsetMean_le_one hm _ ?_ ?_⟩
  · simp [uniformParityCost, uniformWrappedLength, wrappedAxisLength]
  · intro δ
    unfold uniformParityCost
    omega

theorem meanDiagonal_min_le_one (hm : 5 ≤ m) :
    offsetMean (m := m) (uniformRouteDiagonals false) ≤ 1 := by
  refine offsetMean_le_one hm _ ?_ uniformRouteDiagonals_min_le_one
  simp [uniformRouteDiagonals, uniformReducedLengths, twoHopReducedLengths, wrappedAxisLength]

theorem meanWrappedLength_range (hm : 5 ≤ m) :
    (m : ℝ) / 2 ≤ meanWrappedLength m ∧ meanWrappedLength m ≤ (m : ℝ) / 2 + 1 := by
  have hmr : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) := by linarith
  have hd : 0 < (m : ℝ) ^ 2 - 1 := by nlinarith
  have ha : 4 * (∑ x : ZMod m, (wrappedAxisLength x : ℝ)) =
      (m : ℝ) ^ 2 - ((m % 2 : ℕ) : ℝ) := by
    have hmp : m ≤ m ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul_left m (show 1 ≤ m by omega)
    have hn : m % 2 ≤ m ^ 2 := (Nat.mod_le _ _).trans hmp
    have he := congrArg (fun n : ℕ => (n : ℝ)) (wrappedAxisLength_sum_exact m)
    simpa [Nat.cast_sub hn, Nat.cast_sum] using he
  have hS :
      (∑ δ : ZMod m × ZMod m, (uniformWrappedLength δ : ℝ)) =
        2 * m * (∑ x : ZMod m, (wrappedAxisLength x : ℝ)) := by
    simp only [uniformWrappedLength, Nat.cast_add, Finset.sum_add_distrib, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ZMod.card]
    rw [← Finset.mul_sum]
    ring
  have hpar₀ : 0 ≤ ((m % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpar₁ : ((m % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : m % 2 ≤ 1)
  unfold meanWrappedLength offsetMean
  rw [hS]
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hpar₁), congrArg (fun x : ℝ => (m : ℝ) * x) ha]
  · apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg hp.le hpar₀, congrArg (fun x : ℝ => (m : ℝ) * x) ha]

theorem meanLongHops_identity (hm : 5 ≤ m) :
    2 * offsetMean (m := m) (fun δ => uniformWrappedLength δ / 2) +
      offsetMean (m := m) uniformParityCost = meanWrappedLength m := by
  have hmr : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  unfold meanWrappedLength offsetMean
  field_simp
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun δ _ => ?_
  unfold uniformParityCost
  exact_mod_cast (by omega : 2 * (uniformWrappedLength δ / 2) + uniformWrappedLength δ % 2 =
    uniformWrappedLength δ)

theorem meanDiagonal_max_lower (hm : 5 ≤ m) :
    (m : ℝ) / 6 - 1 ≤ offsetMean (m := m) (uniformRouteDiagonals true) := by
  let f : ZMod m × ZMod m → ℕ := fun δ => min (wrappedAxisLength δ.1) (wrappedAxisLength δ.2)
  let g : ZMod m × ZMod m → ℕ := uniformRouteDiagonals true
  have hmr : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 < (m : ℝ) ^ 2 - 1 := by nlinarith
  have hF : 6 * (∑ δ, (f δ : ℝ)) = m * ((m : ℝ) ^ 2 - 1) := by
    have hp : 0 < m := by omega
    have hn : 1 ≤ m ^ 2 := Nat.succ_le_of_lt (pow_pos hp _)
    have he := congrArg (fun n : ℕ => (n : ℝ)) (wrappedMinLength_sum_exact m)
    simpa [f, Nat.cast_sub hn, Nat.cast_sum] using he
  have hzeroF : f 0 = 0 := by simp [f, wrappedAxisLength]
  have hzeroG : g 0 = 0 := by simp [g, uniformRouteDiagonals, uniformReducedLengths,
    twoHopReducedLengths, wrappedAxisLength]
  have hz : (0 : ZMod m × ZMod m) ∈ Finset.univ := Finset.mem_univ _
  have hsum : (∑ δ, (f δ : ℝ)) ≤ (∑ δ, (g δ : ℝ)) + ((m : ℝ) ^ 2 - 1) := by
    rw [← Finset.sum_erase_add _ _ hz, hzeroF, Nat.cast_zero, add_zero,
      ← Finset.sum_erase_add _ (fun δ => (g δ : ℝ)) hz, hzeroG, Nat.cast_zero, add_zero]
    rw [← offDiagonal_sum_one hm, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun δ _ => by exact_mod_cast uniformRouteDiagonals_max_ge_min_minus_one δ
  unfold offsetMean
  apply (le_div_iff₀ hd).mpr
  nlinarith

theorem offsetMean_sub {f g : ZMod m × ZMod m → ℕ} (h : ∀ δ, g δ ≤ f δ) :
    offsetMean (fun δ => f δ - g δ) = offsetMean f - offsetMean g := by
  simp only [offsetMean, Nat.cast_sub (h _), Finset.sum_sub_distrib, sub_div]

open Lean Elab Command in
run_cmd do
  for name in [``meanParityCost_range, ``meanDiagonal_min_le_one, ``meanWrappedLength_range,
      ``meanLongHops_identity, ``meanDiagonal_max_lower, ``offsetMean_sub] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
