import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyRationalScore
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConstDeltaTheorem
import Lean.Util.CollectAxioms

/-! The exact rounded Cayley degree and bit budget at constant distance. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

private theorem cayley_degree_budget_algebra {L ν U B : ℝ}
    (hν : 0 < ν) (hU : 0 < U) (hB : 0 < B) :
    8 * L / (ν * U / (2 * B)) ^ 2 = 32 * L / ν ^ 2 * (B / U) ^ 2 := by
  field_simp [hν.ne', hU.ne', hB.ne']
  <;> ring

/-- The chosen Cayley step has a power-of-two degree, the requested spectral
threshold, and the exact finite step seed-rate bound. -/
theorem exists_constDelta_cayley_seed {Q m : ℕ} (hQ : 3 ≤ Q) (hm : 0 < m)
    {δ δin s ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hdin : δin ≤ δ)
    (hs0 : 0 < s) (hsOpt : s ≤ 1 - 2 * δ) (hε : 0 < ε) :
    let ν := min (1 / 2 : ℝ) (ε * (m : ℝ) * Real.log 2 / 16)
    let U := UParam m s
    let B := (zParam s) ^ (δin * (m : ℝ))
    let lam := ν * U / (2 * B)
    0 < ν ∧ ν ≤ 1 / 2 ∧ 0 < lam ∧ lam < 1 ∧
    ∃ e : ℕ, let ℓ := (2 : ℕ) ^ e
      ∃ gs : Fin ℓ → Fin (Q - 1),
        let P := cayleyMatrix (Q - 1) ℓ gs
        P.transpose = P ∧ (∀ x, ∑ y : Fin (Q - 1), P x y = 1) ∧ (∀ x y, 0 ≤ P x y) ∧
        (∀ v : Fin (Q - 1) → ℝ, (∑ x : Fin (Q - 1), v x = 0) →
          ∑ x : Fin (Q - 1), (P.mulVec v x) ^ 2 ≤ lam ^ 2 * ∑ x : Fin (Q - 1), (v x) ^ 2) ∧
        2 * ℓ = (2 : ℕ) ^ (e + 1) ∧
        log2 (2 * ℓ) / (m : ℝ) ≤
          2 * gammaParam δ δin + (log2 (32 * Real.log (4 * (Q : ℝ))) + 2 * log2 (1 / ν)) / (m : ℝ) ∧
        ∃ (threshold approxTilt : ℚ),
          let result := cayleyRationalGenerators (show 0 < Q - 1 by omega) threshold approxTilt
          e = cayleyDegreeExponent threshold ∧ cayleyGeneratorDyadicInputs (Q - 1) e threshold approxTilt ∧
            ∃ hLen : result.length = ℓ,
            ∀ i : Fin ℓ, gs i = result.get (Fin.cast hLen.symm i) := by
  intro ν U B lam
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hs1 : s < 1 := by linarith only [hsOpt, hδ0]
  have hz0 : 0 < zParam s := div_pos (sub_pos.mpr hs1) (by positivity)
  have hU : 0 < U := by unfold U UParam; positivity
  have hB : 0 < B := Real.rpow_pos_of_pos hz0 _
  have hν0 : 0 < ν := lt_min (by norm_num) (by positivity)
  have hν1 : ν ≤ 1 / 2 := min_le_left _ _
  have hBU : U ≤ B := by
    have hMono := gTilt_monotoneOn hδ0 hδ1 hdin
    have hExt : gTilt δin 0 ≤ gTilt δin s :=
      hMono ⟨le_rfl, hs0.le.trans hsOpt⟩ ⟨hs0.le, hsOpt⟩ hs0.le
    have hZero : gTilt δin 0 = 0 := by simp [gTilt, log2]
    rw [hZero, ← log2_B_div_U_eq_gTilt hm hs0 hs1] at hExt
    change 0 ≤ (Real.log (B / U) / Real.log 2) / (m : ℝ) at hExt
    have hL : 0 ≤ Real.log (B / U) := by
      have h1 : 0 ≤ Real.log (B / U) / Real.log 2 := by
        rcases div_nonneg_iff.mp hExt with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ha
        · linarith
      rcases div_nonneg_iff.mp h1 with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact ha
      · linarith
    have h1 : 1 ≤ B / U := (Real.log_le_log_iff zero_lt_one (div_pos hB hU)).mp (by rwa [Real.log_one])
    simpa only [one_mul] using (le_div_iff₀ hU).mp h1
  have hlam0 : 0 < lam := div_pos (mul_pos hν0 hU) (by positivity)
  have hlam1 : lam < 1 := by
    apply (div_lt_one (show 0 < 2 * B by positivity)).mpr
    have h := mul_le_mul hν1 hBU hU.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith only [h, hB]
  refine ⟨hν0, hν1, hlam0, hlam1, ?_⟩
  have hN : 2 ≤ Q - 1 := by omega
  obtain ⟨threshold, approxTilt, hThreshold1, hThresholdL, hThresholdU, hTiltRange, hTiltApprox, hInputs⟩ :=
    exists_cayley_rational_inputs hN hlam0 hlam1
  let e := cayleyDegreeExponent threshold
  let ℓ := (2 : ℕ) ^ e
  obtain ⟨hDegree, hLen, hSym, hRows, hNonneg, hSpec⟩ :=
    cayleyRationalGenerators_spectral hN hlam0 hlam1.le
      threshold approxTilt hThreshold1 hThresholdL hTiltRange hTiltApprox
  let result := cayleyRationalGenerators (show 0 < Q - 1 by omega) threshold approxTilt
  let gs := fun i : Fin ℓ => result.get (Fin.cast hLen.symm i)
  have hQ' : Q - 1 + 1 = Q := by omega
  rw [hQ'] at hThresholdU
  have hBudget : (2 * ℓ : ℝ) ≤ 32 * Real.log (4 * (Q : ℝ)) / ν ^ 2 * (B / U) ^ 2 := by
    calc
      _ ≤ 4 * (threshold : ℝ) := hDegree
      _ ≤ 4 * (2 * Real.log (4 * (Q : ℝ)) / lam ^ 2) :=
        mul_le_mul_of_nonneg_left hThresholdU (by norm_num)
      _ = 8 * Real.log (4 * (Q : ℝ)) / lam ^ 2 := by ring
      _ = _ := cayley_degree_budget_algebra hν0 hU hB
  refine ⟨e, gs, hSym, hRows, hNonneg, hSpec, by simp [ℓ, pow_succ, Nat.mul_comm],
    theorem3b_seed_rate_bound hm (by omega : 2 ≤ Q) hδ0 hδ1 hdin hs0 hsOpt hν0
      (show (0 : ℝ) < 2 * ℓ by positivity) hBudget, threshold, approxTilt, rfl, hInputs, hLen, fun _ => rfl⟩

/-- Each step is indexed by precisely `e + 1` binary coordinates when the
number of independent generators is `2^e`. -/
noncomputable def cayleyBinaryStepEquiv (e : ℕ) :
    (Fin (e + 1) → ZMod 2) ≃ (Fin 2 × Fin ((2 : ℕ) ^ e)) := by
  apply Fintype.equivOfCardEq
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, pow_succ, Nat.mul_comm]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``exists_constDelta_cayley_seed, ``cayleyBinaryStepEquiv] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
