import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.DivisorEnsemble
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.JetDifferenceCounts

open Finset
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- The finite jet ensemble has the single-word probability and exact
pair ratio, together with the uniform zeta coefficient bound. The residual
coefficients count effective divisors with the prescribed zero coordinates. -/
theorem averagedJetCode_from_effectiveDivisors {Class K Place : Type*}
    [Fintype Class] [Nonempty Class] [Fintype K] [AddCommGroup K] [DecidableEq K]
    {n m : ℕ} (hn : 0 < n) (hQ : 1 < Fintype.card K)
    (F : Class → Type*) [∀ c, Fintype (F c)] [∀ c, AddCommGroup (F c)]
    (ev : ∀ c, F c →+ (Fin n → K × K)) (hev : ∀ c, Function.Injective (ev c))
    (M : ℕ) (hM : ∀ c, Fintype.card (F c) = M)
    (place : Fin n ↪ Place) (degree : (Place →₀ ℕ) →+ ℕ)
    (hplace : ∀ i a, degree (Finsupp.single (place i) a) = a)
    [∀ j, Finite {D : Place →₀ ℕ // degree D = j}]
    {θ Z : ℝ} (hθ : 0 < θ)
    (hZ : HasSum (fun D : Place →₀ ℕ =>
      (Real.exp (-θ) / Fintype.card K) ^ degree D) Z) :
    let Q : ℝ := Fintype.card K
    let J : ℝ := Fintype.card Class
    let A (v : Fin n → ℕ) (j : ℕ) : ℝ := residualDivisorCount place degree v j
    let C (c : Class) := (univ : Finset (F c)).image (ev c)
    let single (x : Fin n → K × K) := uniformEvent (fun w : Class × (Fin n → JetShuffle K) =>
      x ∈ (C w.1).image (shuffleWord w.2))
    let pair (x y : Fin n → K × K) := uniformEvent (fun w : Class × (Fin n → JetShuffle K) =>
      x ∈ (C w.1).image (shuffleWord w.2) ∧ y ∈ (C w.1).image (shuffleWord w.2))
    (∀ v : Fin n → ℕ, (∀ i, v i ≤ 2) →
      (∑ c, (Fintype.card {f : F c // f ≠ 0 ∧
        ∀ i, prefixLengthTwo (ev c f i) 0 = v i} : ℝ)) / J =
      ((Fintype.card K - 1 : ℕ) : ℝ) / J *
        (if (∑ i, v i) ≤ m then A v (m - ∑ i, v i) else 0)) →
    (∀ x, single x = (M : ℝ) * ((Q ^ 2) ^ n)⁻¹) ∧
    (∀ x y, x ≠ y →
      let v (i : Fin n) := prefixLengthTwo (x i) (y i)
      let s := ∑ i, v i
      let r := (univ.filter (fun i => v i = 2)).card
      pair x y / single x =
        ((Q - 1) / J * (if s ≤ m then A v (m - s) else 0)) *
          ((Q ^ s / Q ^ (2 * n)) / (1 - 1 / Q) ^ (n - r))) ∧
    (∀ x y, x ≠ y →
      pair x y / single x ≤
        pairRatioPrefactor Q θ Z J n m * ∏ i, pairTilt Q θ 2 (prefixLengthTwo (x i) (y i))) := by
  dsimp only
  intro hCounts
  let Q : ℝ := Fintype.card K
  let J : ℝ := Fintype.card Class
  let A (v : Fin n → ℕ) (j : ℕ) : ℝ := residualDivisorCount place degree v j
  let z := Real.exp (-θ) / Q
  have hQ₁ : 1 < Q := Nat.one_lt_cast.mpr hQ
  have hQ₀ : 0 < Q := zero_lt_one.trans hQ₁
  have hz : 0 ≤ z := (div_pos (Real.exp_pos _) hQ₀).le
  have hz₁ : z < 1 :=
    (div_lt_one hQ₀).mpr ((Real.exp_lt_one_iff.mpr (neg_neg_of_pos hθ)).trans hQ₁)
  have hZ₀ : 0 < Z := zero_lt_one.trans_le (effectiveDivisorZeta_one_le degree hz hZ)
  have hcast : ((Fintype.card K - 1 : ℕ) : ℝ) = Q - 1 := by
    rw [Nat.cast_sub (show 1 ≤ Fintype.card K by omega), Nat.cast_one]
  simp only [hcast] at hCounts
  have hSeries (v : Fin n → ℕ) (hv : ∀ i, v i ≤ 2) :
      Summable (fun j => A v j * z ^ j) ∧
        (∑' j, A v j * z ^ j) = Z * (1 - z) ^ (n - (univ.filter (fun i => v i = 2)).card) := by
    have h := hasSum_residualDivisorCount place degree hplace v hv hz hz₁ hZ
    exact ⟨h.summable, h.tsum_eq⟩
  obtain ⟨hSingle, hPair⟩ :=
    averagedJetCode_pairEstimate (m := m) hn hQ F ev hev M hM hθ hZ₀ A
      (fun _ _ => Nat.cast_nonneg _) hCounts hSeries
  have hM₀ : (0 : ℝ) < M := by
    let c := Classical.choice (inferInstance : Nonempty Class)
    rw [← hM c]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hπ : 0 < (M : ℝ) * ((Q ^ 2) ^ n)⁻¹ :=
    mul_pos hM₀ (inv_pos.mpr (pow_pos (pow_pos hQ₀ _) _))
  refine ⟨hSingle, ?_, ?_⟩
  · intro x y hxy
    have h := averagedJetCode_pairSingleRatio hQ F ev hev M hM x y hxy
    have hv (i : Fin n) : prefixLengthTwo (x i) (y i) ≤ 2 := by
      unfold prefixLengthTwo
      split_ifs <;> omega
    exact h.trans (congrArg (· * _) (hCounts (fun i => prefixLengthTwo (x i) (y i)) hv))
  · intro x y hxy
    rw [hSingle x, div_le_iff₀ hπ]
    exact (hPair x y hxy).trans_eq (by ring)

open Lean in
run_cmd do
  for ax in ← collectAxioms ``averagedJetCode_from_effectiveDivisors do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "averagedJetCode_from_effectiveDivisors depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
