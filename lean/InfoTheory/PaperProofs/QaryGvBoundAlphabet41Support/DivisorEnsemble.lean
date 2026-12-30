import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.DivisorAveraging

open Filter Finset
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

private theorem uniformEvent_congr {Ω : Type*} [Fintype Ω] (P P' : Ω → Prop)
    [DecidablePred P] [DecidablePred P'] (h : ∀ ω, P ω ↔ P' ω) :
    uniformEvent P = uniformEvent P' := by
  unfold uniformEvent
  rw [Fintype.card_congr (Equiv.subtypeEquivRight h)]

/-- Uniform event probabilities agree with the expectation written as a
sum of indicator weights. -/
theorem uniformEvent_eq_sum {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    uniformEvent P = ∑ ω, if P ω then (1 : ℝ) / Fintype.card Ω else 0 := by
  rw [uniformEvent, Fintype.card_subtype, ← sum_filter, sum_const, nsmul_eq_mul]
  ring

/-- Enumerating the field symbols in a randomized jet code preserves
single and pair inclusion events. -/
theorem uniformEvent_relabelJetCode {Ω K K' : Type*} [Fintype Ω]
    [DecidableEq K] [DecidableEq K'] {n : ℕ} (e : K ≃ K')
    (C : Ω → Finset (Fin n → K × K)) (x y : Fin n → K' × K') :
    let E := jetWordRelabel e
    uniformEvent (fun ω => x ∈ (C ω).map E.toEmbedding) =
      uniformEvent (fun ω => E.symm x ∈ C ω) ∧
    uniformEvent (fun ω => x ∈ (C ω).map E.toEmbedding ∧ y ∈ (C ω).map E.toEmbedding) =
      uniformEvent (fun ω => E.symm x ∈ C ω ∧ E.symm y ∈ C ω) := by
  dsimp only
  let E : (Fin n → K × K) ≃ (Fin n → K' × K') := jetWordRelabel e
  have h (ω : Ω) (z : Fin n → K' × K') : z ∈ (C ω).map E.toEmbedding ↔ E.symm z ∈ C ω := by
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ := mem_map.mp hz
      have heq : w = E.symm z := E.apply_eq_iff_eq.mp (hwz.trans (E.apply_symm_apply z).symm)
      exact heq ▸ hw
    · intro hz
      exact mem_map.mpr ⟨E.symm z, hz, E.apply_symm_apply z⟩
  exact ⟨uniformEvent_congr _ _ fun ω => h ω x,
    uniformEvent_congr _ _ fun ω => and_congr (h ω x) (h ω y)⟩

/-- Relabel the field alphabet and express the two membership estimates
with the normalized finite probability weights used by expurgation. -/
theorem relabelledJetCode_membership {Ω K K' : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq K] [DecidableEq K'] {n : ℕ} (e : K ≃ K')
    (C : Ω → Finset (Fin n → K × K)) (Q θ π prefactor : ℝ)
    (hSingle : ∀ x, uniformEvent (fun ω => x ∈ C ω) = π)
    (hPair : ∀ x y, x ≠ y →
      uniformEvent (fun ω => x ∈ C ω ∧ y ∈ C ω) ≤
        π * prefactor * ∏ i, pairTilt Q θ 2 (prefixLengthTwo (x i) (y i))) :
    let E := jetWordRelabel (n := n) e
    let μ (_ : Ω) : ℝ := 1 / Fintype.card Ω
    let D (ω : Ω) := (C ω).map E.toEmbedding
    (∀ ω, 0 ≤ μ ω) ∧ (∑ ω, μ ω) = 1 ∧
    (∀ x, (∑ ω, if x ∈ D ω then μ ω else 0) = π) ∧
    (∀ x y, x ≠ y → (∑ ω, if x ∈ D ω ∧ y ∈ D ω then μ ω else 0) ≤
      π * prefactor * ∏ i, pairTilt Q θ 2 (prefixLengthTwo (x i) (y i))) := by
  let E := jetWordRelabel (n := n) e
  let D (ω : Ω) := (C ω).map E.toEmbedding
  refine ⟨fun _ => one_div_nonneg.mpr (Nat.cast_nonneg _), ?_, ?_, ?_⟩
  · simp only [sum_const, nsmul_eq_mul, card_univ]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · intro x
    rw [← uniformEvent_eq_sum (fun ω => x ∈ D ω)]
    exact (uniformEvent_relabelJetCode e C x x).1.trans (hSingle (E.symm x))
  · intro x y hxy
    rw [← uniformEvent_eq_sum (fun ω => x ∈ D ω ∧ y ∈ D ω), (uniformEvent_relabelJetCode e C x y).2]
    have hProfile (i : Fin n) : prefixLengthTwo (E.symm x i) (E.symm y i) =
        prefixLengthTwo (x i) (y i) :=
      prefixLengthTwo_relabel e.symm (x i) (y i)
    simpa only [hProfile] using hPair (E.symm x) (E.symm y) (E.symm.injective.ne hxy)

/-- Single-word membership for a uniformly sampled divisor class and an
independent collection of rooted jet shuffles. -/
theorem averagedJetCode_singleMembership {Class K : Type*} [Fintype Class] [Nonempty Class]
    [Fintype K] [DecidableEq K] {n : ℕ}
    (F : Class → Type*) [∀ c, Fintype (F c)] (ev : ∀ c, F c → (Fin n → K × K))
    (hev : ∀ c, Function.Injective (ev c)) (M : ℕ) (hM : ∀ c, Fintype.card (F c) = M)
    (x : Fin n → K × K) :
    let C (c : Class) := (univ : Finset (F c)).image (ev c)
    uniformEvent (fun g : Class × (Fin n → JetShuffle K) =>
      x ∈ (C g.1).image (shuffleWord g.2)) = (M : ℝ) * (((Fintype.card K : ℝ) ^ 2)^n)⁻¹ := by
  dsimp only
  let C (c : Class) := (univ : Finset (F c)).image (ev c)
  let π := (M : ℝ) * (((Fintype.card K : ℝ) ^ 2)^n)⁻¹
  have h (c : Class) : uniformEvent (fun g : Fin n → JetShuffle K =>
      x ∈ (C c).image (shuffleWord g)) = π := by
    rw [randomizedCode_singleMembership]
    unfold C π
    rw [card_image_of_injective univ (hev c), card_univ, hM c]
  have hc : (Fintype.card Class : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [uniformProductEvent_average (fun (c : Class) (g : Fin n → JetShuffle K) =>
    x ∈ (C c).image (shuffleWord g))]
  simp only [h, sum_const, nsmul_eq_mul, card_univ]
  exact mul_div_cancel_left₀ π hc

/-- Once the divisor counts and their stripped generating functions are
given, the randomized divisor-class ensemble has the common single
membership probability and the prefix-sensitive pair bound. -/
theorem averagedJetCode_pairEstimate {Class K : Type*} [Fintype Class] [Nonempty Class]
    [Fintype K] [AddCommGroup K] [DecidableEq K] {n m : ℕ} (hn : 0 < n)
    (hQ : 1 < Fintype.card K) (F : Class → Type*) [∀ c, Fintype (F c)]
    [∀ c, AddCommGroup (F c)] (ev : ∀ c, F c →+ (Fin n → K × K))
    (hev : ∀ c, Function.Injective (ev c)) (M : ℕ) (hM : ∀ c, Fintype.card (F c) = M)
    {θ Z : ℝ} (hθ : 0 < θ) (hZ : 0 < Z) (A : (Fin n → ℕ) → ℕ → ℝ)
    (hA : ∀ v j, 0 ≤ A v j) :
    let Q : ℝ := Fintype.card K
    let J : ℝ := Fintype.card Class
    let z := Real.exp (-θ) / Q
    let C (c : Class) := (univ : Finset (F c)).image (ev c)
    let π := (M : ℝ) * ((Q ^ 2)^n)⁻¹
    (∀ v : Fin n → ℕ, (∀ i, v i ≤ 2) →
      (∑ c, (Fintype.card {f : F c // f ≠ 0 ∧ ∀ i, prefixLengthTwo (ev c f i) 0 = v i} : ℝ)) / J =
        (Q - 1) / J * if (∑ i, v i) ≤ m then A v (m - ∑ i, v i) else 0) →
    (∀ v : Fin n → ℕ, (∀ i, v i ≤ 2) → Summable (fun j => A v j * z ^ j) ∧
      (∑' j, A v j * z ^ j) = Z * (1 - z) ^ (n - (univ.filter (fun i => v i = 2)).card)) →
    (∀ x, uniformEvent (fun g : Class × (Fin n → JetShuffle K) =>
      x ∈ (C g.1).image (shuffleWord g.2)) = π) ∧
    (∀ x y, x ≠ y →
      uniformEvent (fun g : Class × (Fin n → JetShuffle K) =>
        x ∈ (C g.1).image (shuffleWord g.2) ∧ y ∈ (C g.1).image (shuffleWord g.2)) ≤
        π * pairRatioPrefactor Q θ Z J n m * ∏ i, pairTilt Q θ 2 (prefixLengthTwo (x i) (y i))) := by
  dsimp only
  intro hcounts hseries
  let Q : ℝ := Fintype.card K
  let J : ℝ := Fintype.card Class
  let z := Real.exp (-θ) / Q
  let C (c : Class) := (univ : Finset (F c)).image (ev c)
  let π := (M : ℝ) * ((Q ^ 2)^n)⁻¹
  have hJ : 0 < J := Nat.cast_pos.mpr Fintype.card_pos
  have hQ' : 1 < Q := by
    change 1 < (Fintype.card K : ℝ)
    exact_mod_cast hQ
  have hQ₀ := zero_lt_one.trans hQ'
  have hπ : 0 < π := by
    have hM₀ : (0 : ℝ) < M := by
      obtain ⟨c⟩ := (inferInstance : Nonempty Class)
      rw [← hM c]
      exact Nat.cast_pos.mpr Fintype.card_pos
    exact mul_pos hM₀ (inv_pos.mpr (pow_pos (pow_pos hQ₀ _) _))
  have hsingle (x : Fin n → K × K) : uniformEvent (fun g : Class × (Fin n → JetShuffle K) =>
      x ∈ (C g.1).image (shuffleWord g.2)) = π :=
    averagedJetCode_singleMembership F (fun c => ev c) hev M hM x
  refine ⟨hsingle, fun x y hxy => ?_⟩
  let v (i : Fin n) := prefixLengthTwo (x i) (y i)
  have hv (i : Fin n) : v i ≤ 2 := by
    dsimp [v, prefixLengthTwo]
    split_ifs <;> omega
  let s := ∑ i, v i
  let r := (univ.filter (fun i => v i = 2)).card
  let pp := uniformEvent (fun g : Class × (Fin n → JetShuffle K) =>
    x ∈ (C g.1).image (shuffleWord g.2) ∧ y ∈ (C g.1).image (shuffleWord g.2))
  have hr : r ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hratio := averagedJetCode_pairSingleRatio hQ F ev hev M hM x y hxy
  dsimp only at hratio
  rw [hsingle x, hcounts v hv] at hratio
  change pp ≤ π * pairRatioPrefactor Q θ Z J n m * ∏ i, pairTilt Q θ 2 (v i)
  have hcoef := hseries v hv
  by_cases hs : s ≤ m
  · change pp / π = (Q - 1) / J * (if s ≤ m then A v (m - s) else 0) *
      ((Q ^ s / Q ^ (2 * n)) / (1 - 1 / Q) ^ (n - r)) at hratio
    rw [ite_eq_left hs] at hratio
    have hl := pairRatio_coefficient_bound hQ' hθ hJ hs hr (A v) (hA v) hcoef.1 hcoef.2
    change (Q - 1) / J * A v (m - s) * (Q ^ s / Q ^ (2 * n)) /
      (1 - 1 / Q) ^ (n - r) ≤ pairRatioPrefactor Q θ Z J n m *
        (Real.exp ((s : ℝ) * (-θ)) * ((1 - 1 / Q) / (1 - z)) ^ r) at hl
    simp only [← mul_div_assoc] at hratio hl
    rw [← hratio] at hl
    have hprod : (∏ i, pairTilt Q θ 2 (v i)) =
        Real.exp ((s : ℝ) * (-θ)) * ((1 - 1 / Q) / (1 - z)) ^ r := by
      simpa only [s, Nat.cast_sum] using pairTilt_product v Q θ 2
    rw [hprod, mul_assoc]
    exact (div_le_iff₀ hπ).mp hl |>.trans_eq (mul_comm _ _)
  · change pp / π = (Q - 1) / J * (if s ≤ m then A v (m - s) else 0) *
      ((Q ^ s / Q ^ (2 * n)) / (1 - 1 / Q) ^ (n - r)) at hratio
    rw [ite_eq_right hs, mul_zero, zero_mul] at hratio
    have hzero : pp = 0 := (div_eq_zero_iff.mp hratio).resolve_right hπ.ne'
    rw [hzero]
    have hf : 0 < pairRatioPrefactor Q θ Z J n m := (pairRatioPrefactor_log hQ' hθ hZ hJ hn).1
    refine mul_nonneg (mul_nonneg hπ.le hf.le) (prod_nonneg fun i _ => ?_)
    have hsmall : Real.exp (-θ) < Q := (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hθ)).trans hQ'
    unfold pairTilt
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg
      (div_nonneg (sub_nonneg.mpr ((div_lt_one hQ₀).mpr hQ').le)
        (sub_nonneg.mpr ((div_lt_one hQ₀).mpr hsmall).le)) _)

open Lean in
run_cmd do
  for result in #[``uniformEvent_eq_sum, ``uniformEvent_relabelJetCode,
      ``relabelledJetCode_membership, ``averagedJetCode_singleMembership,
      ``averagedJetCode_pairEstimate] do
    for ax in ← collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
