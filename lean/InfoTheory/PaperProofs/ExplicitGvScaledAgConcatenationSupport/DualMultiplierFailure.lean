import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.IndependentAssembly
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.MultiplierAssembly
import Lean.Util.CollectAxioms

/-! Two-sided failure probability with a second AG code supplying the multipliers. -/

open Filter Finset
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Choosing a basis of the multiplier code identifies messages of exactly
`k * K` binary coordinates with all its codewords. -/
noncomputable def agCode_binarySeedEquiv {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n K g : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (C : AbstractAGCode F n K g) :
    ((Fin K × Fin k) → ZMod 2) ≃ C.code :=
  (Equiv.curry (Fin K) (Fin k) (ZMod 2)).trans
    ((Equiv.piCongrRight (fun _ : Fin K => iso.toEquiv.symm)).trans
      (Module.finBasisOfFinrankEq F C.code C.finrank_eq).equivFun.toEquiv.symm)

theorem agCode_binarySeed_card (k K : ℕ) :
    Fintype.card ((Fin K × Fin k) → ZMod 2) = 2 ^ (k * K) := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  rw [Nat.mul_comm K k]

/-- The law used in the even-moment proof assigns exactly the uniform binary
seed probability to each point produced by the basis encoding. -/
theorem agCode_binarySeed_probability {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n K g t : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (C : AbstractAGCode F n K g)
    (ht : t ≤ K - g) (seed : (Fin K × Fin k) → ZMod 2) :
    (agCode_tWiseIndep C ht).pmf (agCode_binarySeedEquiv iso C seed).1 =
      ((2 : ℝ) ^ (k * K))⁻¹ := by
  have hQ : Fintype.card F = 2 ^ k := by
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  change (if (agCode_binarySeedEquiv iso C seed).1 ∈ C.code
    then ((Fintype.card F : ℝ) ^ K)⁻¹ else 0) = _
  rw [if_pos (agCode_binarySeedEquiv iso C seed).2, hQ, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]

/-- Probability of the two bad tails under the uniform multiplier-code measure. -/
noncomputable def dualMultiplierFailureFraction {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g Kmult t : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (Cout : AbstractAGCode F n K g) (Cmult : AbstractAGCode F n Kmult g) (hdual : t ≤ Kmult - g)
    (δ : ℝ) : ℝ :=
  let N := (n : ℝ) * (m : ℝ)
  let encode (f : F) := innerEncode G (iso f)
  let μ := agCode_tWiseIndep Cmult hdual
  ∑ α ∈ univ.filter (fun α : Fin n → F => ∃ f ∈ Cout.code, f ≠ 0 ∧
      ((concatWt encode α f : ℝ) ≤ δ * N ∨ (1 - δ) * N ≤ (concatWt encode α f : ℝ))), μ.pmf α

/-- At fixed inner parameters the dual multiplier construction has the
same eventual exponential rate as the independent construction. -/
theorem agTower_dualMultiplierFailure_exponent_forall {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m : ℕ} (hm : 0 < m) (tower : AbstractAGTower F) (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) {s δ u ε bPlus : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hu0 : 0 < u) (hu1 : u < 1) (hbPlus : 1 - 2 * δ ≤ bPlus)
    (hZlt : ZVal G s < 1) :
    let Q : ℕ := Fintype.card F
    let γ := (Real.sqrt (Q : ℝ) - 1)⁻¹
    let τ := thetaUpper s * (bPlus * (m : ℝ) / 2 + (u + γ) * (m : ℝ) / 2)
    γ < u → u + γ < (1 - 2 * δ) / 2 → u + γ + τ + 2 * γ < 1 →
    (Q : ℝ) ^ γ * (Real.exp 1 * ((Q : ℝ) * UParam m s)⁻¹ / (u - γ)) ^ (u - γ) < 1 →
    -(δ * (m : ℝ)) * Real.log (zParam s) + u * Real.log (Q : ℝ) +
      Real.log (ZVal G s + (Q : ℝ)⁻¹) < -(ε * (m : ℝ)) * Real.log 2 →
    ∀ᶠ i in atTop,
      let n := tower.n i
      let g := tower.g i
      let K := ⌊u * (n : ℝ)⌋₊
      let t := twoSidedMomentOrder n m (K + g - 1) s bPlus
      Nonempty (AbstractAGCode F n K g) ∧
      ∃ (Cmult : AbstractAGCode F n (t + g) g) (hdual : t ≤ t + g - g),
        ∀ Cout : AbstractAGCode F n K g,
          dualMultiplierFailureFraction iso G Cout Cmult hdual δ ≤
            (2 : ℝ) ^ (-(ε * ((n : ℝ) * (m : ℝ)))) := by
  intro Q γ τ hgap hdegree hsum hcontract hmargin
  let Z := ZVal G s
  let U := UParam m s
  let q := q0Param Q Z
  let K (i : ℕ) := ⌊u * (tower.n i : ℝ)⌋₊
  let t (i : ℕ) := twoSidedMomentOrder (tower.n i) m (K i + tower.g i - 1) s bPlus
  let R (i : ℕ) := (Q : ℝ) ^ tower.g i * binTailGt (tower.n i) q (K i - tower.g i)
  let P (i : ℕ) := 2 * Real.exp 3 * Real.sqrt (t i : ℝ) * (1 + R i)
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hQ0 : (0 : ℝ) < Q := by
    have hQpos : 0 < Q := by omega
    exact_mod_cast hQpos
  have hU : 0 < U := by dsimp [U, UParam]; positivity
  have hUZ : U ≤ Z := (lemma1_walsh_ineqs G hs0).1
  have hZ : 0 < Z := hU.trans_le hUZ
  have hq0 : 0 < q := q0Param_pos hQ2 hZ hZlt
  have hq1 : q < 1 := q0Param_lt_one hQ2 hZ hZlt
  have hZu : Z ≤ Ztilde Q Z := by
    have hRight := div_nonneg (sub_nonneg.mpr hZlt.le) hQ0.le
    unfold Ztilde
    exact le_add_of_nonneg_right hRight
  have hqU : q ≤ ((Q : ℝ) * U)⁻¹ := by
    change (1 - Z) / ((Q : ℝ) * Ztilde Q Z) ≤ ((Q : ℝ) * U)⁻¹
    rw [← one_div]
    exact (div_le_div_of_nonneg_right (by linarith only [hZ])
        (mul_nonneg hQ0.le (hZ.le.trans hZu))).trans
      (one_div_le_one_div_of_le (mul_pos hQ0 hU) (mul_le_mul_of_nonneg_left (hUZ.trans hZu) hQ0.le))
  have hcontractActual : (Q : ℝ) ^ γ * (Real.exp 1 * q / (u - γ)) ^ (u - γ) < 1 := by
    have ha : 0 < u - γ := sub_pos.mpr hgap
    have hle : Real.exp 1 * q / (u - γ) ≤ Real.exp 1 * ((Q : ℝ) * U)⁻¹ / (u - γ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqU (Real.exp_nonneg _)) ha.le
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle ha.le)
      (Real.rpow_nonneg hQ0.le _)).trans_lt hcontract
  have hTail : Tendsto R atTop (𝓝 0) :=
    agTower_genusWeighted_tail_tendsto tower hu0.le hu1 hgap hq0 hq1 hcontractActual
  have hR0 : ∀ᶠ i in atTop, 0 ≤ R i := by
    refine Eventually.of_forall fun i => ?_
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
    dsimp only [R, binTailGt]
    apply mul_nonneg (pow_nonneg hQ0.le _)
    apply Finset.sum_nonneg
    intro j _
    unfold binProb
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _)) (pow_nonneg h1q _)
  have hCodes := agTower_eventually_multiplier_codes tower hm hu0 hδ1 hs0 hs1 hbPlus hgap hdegree hsum
  have ht : ∀ᶠ i in atTop, 2 ≤ t i ∧ t i ≤ tower.n i := hCodes.mono fun i hi => by
    have ⟨_, _, ht2, _, hdeg, _⟩ := hi
    have hdeg' : K i + tower.g i - 1 + (t i + 2 * tower.g i - 1) < tower.n i := hdeg
    exact ⟨ht2, by omega⟩
  have hPpos : ∀ᶠ i in atTop, 0 < P i := by
    filter_upwards [ht, hR0] with i hti hRi
    have htpos : (0 : ℝ) < t i := by exact_mod_cast (by omega : 0 < t i)
    dsimp [P]
    positivity
  have hlogP : Tendsto (fun i => Real.log (P i) / (tower.n i : ℝ)) atTop (𝓝 0) :=
    evenMoment_log_prefactor_div_tendsto tower.n_tendsto ht hR0 hTail
  have hz : 0 < zParam s := div_pos (by linarith) (by linarith)
  have hZplus : 0 < Z + (Q : ℝ)⁻¹ := add_pos hZ (inv_pos.mpr hQ0)
  have hUpper := agTower_eventually_failure_exponent tower hu0.le m hz hZplus hPpos hlogP hmargin
  have hZtilde : Ztilde Q Z ≤ Z + (Q : ℝ)⁻¹ := by
    unfold Ztilde
    rw [← one_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hZ]) hQ0.le)
  filter_upwards [hUpper, hCodes, hR0] with i hUp hi hRi
  obtain ⟨hCout, ⟨Cmult⟩, ht2, heven, _, hRange⟩ := hi
  have hDual : t i ≤ t i + tower.g i - tower.g i := by omega
  refine ⟨hCout, Cmult, hDual, ?_⟩
  intro Cout
  have hf := theorem1b_finite_failure iso G Cout Cmult heven ht2 hDual hs0 hs1 hδ0 hδ1 hZlt hRange
  dsimp only at hf
  change dualMultiplierFailureFraction iso G Cout Cmult hDual δ ≤ _ at hf
  refine hf.trans ?_
  have hPow := pow_le_pow_left₀ (hZ.le.trans hZu) hZtilde (tower.n i)
  have hmultiply := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hPow (show 0 ≤ 2 * Real.exp 3 * Real.sqrt (t i : ℝ) *
      (zParam s) ^ (-(δ * ((tower.n i : ℝ) * (m : ℝ)))) *
      (Q : ℝ) ^ K i by positivity)) (show 0 ≤ 1 + R i by linarith only [hRi])
  refine hmultiply.trans ?_
  convert hUp using 1 <;> dsimp [P, R, q, K, Z, Q] <;> ring

/-- The two-sided multiplier failure bound holds for an outer code at each
sufficiently large tower level. -/
theorem agTower_dualMultiplierFailure_exponent {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m : ℕ} (hm : 0 < m) (tower : AbstractAGTower F) (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) {s δ u ε bPlus : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hu0 : 0 < u) (hu1 : u < 1) (hbPlus : 1 - 2 * δ ≤ bPlus)
    (hZlt : ZVal G s < 1) :
    let Q : ℕ := Fintype.card F
    let γ := (Real.sqrt (Q : ℝ) - 1)⁻¹
    let τ := thetaUpper s * (bPlus * (m : ℝ) / 2 + (u + γ) * (m : ℝ) / 2)
    γ < u → u + γ < (1 - 2 * δ) / 2 → u + γ + τ + 2 * γ < 1 →
    (Q : ℝ) ^ γ * (Real.exp 1 * ((Q : ℝ) * UParam m s)⁻¹ / (u - γ)) ^ (u - γ) < 1 →
    -(δ * (m : ℝ)) * Real.log (zParam s) + u * Real.log (Q : ℝ) +
      Real.log (ZVal G s + (Q : ℝ)⁻¹) < -(ε * (m : ℝ)) * Real.log 2 →
    ∀ᶠ i in atTop,
      let n := tower.n i
      let g := tower.g i
      let K := ⌊u * (n : ℝ)⌋₊
      let t := twoSidedMomentOrder n m (K + g - 1) s bPlus
      ∃ (Cout : AbstractAGCode F n K g) (Cmult : AbstractAGCode F n (t + g) g)
        (hdual : t ≤ t + g - g),
        dualMultiplierFailureFraction iso G Cout Cmult hdual δ ≤
          (2 : ℝ) ^ (-(ε * ((n : ℝ) * (m : ℝ)))) := by
  intro Q γ τ hgap hdegree hsum hcontract hmargin
  have h := agTower_dualMultiplierFailure_exponent_forall hm tower iso G hs0 hs1 hδ0 hδ1 hu0 hu1
    hbPlus hZlt hgap hdegree hsum hcontract hmargin
  filter_upwards [h] with i hi
  obtain ⟨⟨Cout⟩, Cmult, hdual, hBad⟩ := hi
  exact ⟨Cout, Cmult, hdual, hBad Cout⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [
      ``agCode_binarySeedEquiv, ``agCode_binarySeed_card,
      ``agCode_binarySeed_probability, ``dualMultiplierFailureFraction,
      ``agTower_dualMultiplierFailure_exponent_forall, ``agTower_dualMultiplierFailure_exponent] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
