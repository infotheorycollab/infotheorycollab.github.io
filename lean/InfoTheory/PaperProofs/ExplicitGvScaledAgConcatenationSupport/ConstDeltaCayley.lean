import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConstDeltaIndependent
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConstDeltaTargetDistance
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleySeed
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyPrimitiveCoordinates
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.WeightedFailureAsymptotics
import Lean.Util.CollectAxioms

/-! The same constant-distance concatenation with independent and Cayley multipliers. -/

open Filter Finset InfoTheory.Bridge
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

universe v

/-- The same inner map and outer code have the half-gap failure exponent for
both independent multipliers and the constructed Cayley walk. -/
theorem constDelta_cayley_tower
    {δ r τ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hr : rCrit δ < r) (hr1 : r < 1)
    (hτ0 : 0 < τ) (hτ1 : τ < invBinaryEntropy (1 - r)) :
    let δin := invBinaryEntropy (1 - r) - τ
    ∃ m₁ : ℕ, ∀ {m : ℕ}, m₁ ≤ m → ∀ {ε : ℝ}, 0 < ε → ε ≤ RGV δ / 2 →
      log2 (40 / (ε * Real.log 2)) ≤ (r - rCrit δ) * (m : ℝ) →
      let k := constDeltaDimension r m
      let u := (RGV δ - ε) / ((k : ℝ) / (m : ℝ))
      ∀ (F : Type v) [Field F] [Fintype F] [DecidableEq F],
      let N₀ := Fintype.card F - 1
      let ν := min (1 / 2 : ℝ) (ε * (m : ℝ) * Real.log 2 / 16)
      ∀ (iso : F ≃+ (Fin k → ZMod 2)) (primitive : Fˣ)
        (hPrimitive : ∀ a : Fˣ, a ∈ Subgroup.zpowers primitive) (tower : AbstractAGTower F),
        let η := cayleyPrimitiveSymbolEquiv primitive hPrimitive
        ∃ (s : ℚ) (G : Matrix (Fin k) (Fin m) (ZMod 2)) (e : ℕ) (gs : Fin ((2 : ℕ) ^ e) → Fin N₀),
          let P := cayleyMatrix N₀ ((2 : ℕ) ^ e) gs
          G = constDeltaGreedyMatrix k m s ⌈δin * (m : ℝ)⌉₊ ∧
          (∃ bits numerator : ℕ, numerator < 2 ^ bits ∧ s = (numerator : ℚ) / (2 : ℚ) ^ bits ∧
            (bits : ℝ) < log2 (1 / constDeltaTiltScale δ ε) + 3) ∧
          (∃ (threshold approxTilt : ℚ) (hN : 0 < N₀),
            let result := cayleyRationalGenerators hN threshold approxTilt
            e = cayleyDegreeExponent threshold ∧ cayleyGeneratorDyadicInputs N₀ e threshold approxTilt ∧
              ∃ hLen : result.length = 2 ^ e,
              ∀ j : Fin (2 ^ e), gs j = result.get (Fin.cast hLen.symm j)) ∧
          P.transpose = P ∧ (∀ x, ∑ y : Fin N₀, P x y = 1) ∧ (∀ x y, 0 ≤ P x y) ∧
          (∀ n : ℕ, ∑ α : Fin n → Fin N₀, markovWalkProb P n α = 1) ∧
          (∃ spectralBound : ℝ, 0 < spectralBound ∧ spectralBound < 1 ∧
            ∀ v : Fin N₀ → ℝ, (∑ x : Fin N₀, v x = 0) →
              ∑ x : Fin N₀, (P.mulVec v x) ^ 2 ≤ spectralBound ^ 2 * ∑ x : Fin N₀, (v x) ^ 2) ∧
          Function.Injective (innerEncode G) ∧
          (∀ a : Fin k → ZMod 2, a ≠ 0 →
            δin * (m : ℝ) ≤ (hammingWt (innerEncode G a) : ℝ) ∧
            (hammingWt (innerEncode G a) : ℝ) ≤ (1 - δin) * (m : ℝ)) ∧
          ((e + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 2 * gammaParam δ δin +
            (log2 (32 * Real.log (4 * (Fintype.card F : ℝ))) + 2 * log2 (1 / ν)) / (m : ℝ) ∧
          Tendsto (fun i => ((k : ℝ) / (m : ℝ)) * ((⌊u * (tower.n i : ℝ)⌋₊ : ℕ) : ℝ) / (tower.n i : ℝ))
            atTop (𝓝 (RGV δ - ε)) ∧
          (Tendsto (fun i =>
              ((⌊u * (tower.n i : ℝ)⌋₊ + tower.g i - 1 : ℕ) : ℝ) / (tower.n i : ℝ))
            atTop (𝓝 (u + (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹))) ∧
          ∀ᶠ i in atTop,
            let n := tower.n i
            let K := ⌊u * (n : ℝ)⌋₊
            let encode := fun x => innerEncode G (iso x)
            let W := fun (α : Fin n → Fin N₀) (f : Fin n → F) => concatWt encode (fun j => (η (α j)).val) f
            ∃ C : AbstractAGCode F n K (tower.g i),
              independentFailureFraction iso G C δ ≤ (2 : ℝ) ^ (-(ε / 2 * ((n : ℝ) * (m : ℝ)))) ∧
              strictOuterFailureMass (m := m) C (markovWalkProb P n) W δ ≤
                (2 : ℝ) ^ (-(ε / 2 * ((n : ℝ) * (m : ℝ)))) ∧
              ∀ α : Fin n → F, (∀ j, α j ≠ 0) →
                Function.Injective (scaledEncoder iso G C α) ∧
                Module.finrank (ZMod 2) (scaledConcatenatedCode iso G C α) = k * K ∧
                scaledGmdRecoversThrough iso G C α (δin * (m : ℝ))
                  ((1 - ((K + tower.g i - 1 : ℕ) : ℝ) / (n : ℝ)) * δin / 2) := by
  intro δin
  obtain ⟨hd0, hd1, hdδ, hGap⟩ := constDelta_targetDistance_margins hδ0 hδ1 hr hr1 hτ0 hτ1
  have hR := constantDistance_RGV_pos hδ0 hδ1
  have hRr : RGV δ < r := (sub_pos.mp (rCrit_identities hδ0 hδ1).2.1).trans hr
  have hη : 0 < r - rCrit δ := sub_pos.mpr hr
  obtain ⟨mI, hIndependent⟩ := constDelta_independent_tower.{v} hδ0 hδ1 hr hr1 hd0 hd1 hGap
  obtain ⟨mO, hOuter⟩ := constDelta_exists_uniform_outer_margins hR hRr hr1 hη
  refine ⟨max mI mO, ?_⟩
  intro m hm₁ ε hε hεR hLength k u F _ _ _ N₀ ν iso primitive hPrimitive tower η
  obtain ⟨s, G, hGreedy, hm, hk, hs0, hs1, hsOpt, hTilt, hPrecision, hQU, hU, hMass, hBudget, hEs, hInj, hWeight, hRate, hIndependent⟩ :=
    hIndependent ((le_max_left _ _).trans hm₁) hε hεR hLength F iso tower
  let Q := Fintype.card F
  let U := UParam m (s : ℝ)
  let invMass := ((Q : ℝ) * U)⁻¹
  let z := zParam (s : ℝ)
  let B := z ^ (δin * (m : ℝ))
  let lam := ν * U / (2 * B)
  let E := EsVal G (s : ℝ)
  let Z := ZVal G (s : ℝ)
  let Zbar := ZBarVal G (s : ℝ)
  let M := ((Q : ℝ) * Z - 1) / ((Q : ℝ) - 1)
  let Mbar := ((Q : ℝ) * Zbar - z ^ m) / ((Q : ℝ) - 1)
  let β := (1 + 2 * ν) * max M Mbar
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hQeq : (Q : ℝ) = (2 : ℝ) ^ k := by
    have hNat : Q = 2 ^ k := by
      unfold Q
      rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast hNat
  have hQ0 : (0 : ℝ) < Q := by rw [hQeq]; positivity
  have hQU' : 16 ≤ (Q : ℝ) * U := by simpa only [hQeq] using hQU
  have hU1 : U ≤ 1 := by dsimp only [U]; linarith only [hU]
  have hQ16 : (16 : ℝ) ≤ Q := hQU'.trans (mul_le_of_le_one_right hQ0.le hU1)
  have hQ3 : 3 ≤ Q := by
    have h : (3 : ℝ) ≤ Q := by linarith only [hQ16]
    exact_mod_cast h
  have hN : 0 < N₀ := by unfold N₀; omega
  have hz0 : 0 < z := div_pos (sub_pos.mpr hs1) (by positivity)
  have hz1 : z < 1 := by dsimp only [z, zParam]; rw [div_lt_one (by positivity)]; linarith only [hs0]
  have hU0 : 0 < U := by unfold U UParam; positivity
  have hB0 : 0 < B := Real.rpow_pos_of_pos hz0 _
  have hνBound : ν ≤ ε * (m : ℝ) * Real.log 2 / 16 := min_le_right _ _
  obtain ⟨hν0, hν1, hlam0, hlam1, e, gs, hSym, hRow, hP0, hSpec, hDegree, hSeed, threshold, approxTilt,
      hExp, hInputs, hLen, hGenerators⟩ :=
    exists_constDelta_cayley_seed hQ3 hm hδ0 hδ1 hdδ.le hs0 hsOpt hε
  let P := cayleyMatrix N₀ (2 ^ e) gs
  have hZid : Z = U * (1 + E) := lemma1_walsh_Z G (show 1 + (s : ℝ) ≠ 0 by positivity)
  have hEs' : E ≤ 2 * invMass := by change EsVal G (s : ℝ) ≤ 2 * ((Q : ℝ) * U)⁻¹; rw [hQeq]; exact hEs.le
  have hZbar := (lemma1_walsh_ineqs G hs0).2
  obtain ⟨hM, hMbar, hβ0, hβ1, hq, hMoment⟩ :=
    constDelta_walk_moment_margins (by omega : 2 ≤ Q) hU0 hU hQU' (EsVal_nonneg G hs0.le) hEs'
      hZid hZbar.1 hZbar.2 (pow_nonneg hz0.le m) (pow_le_one₀ hz0.le hz1.le) hν0.le hν1
  have hMass' : invMass ≤ (2 : ℝ) ^ (-(r - rCrit δ) * (m : ℝ)) := by unfold invMass; rw [hQeq]; exact hMass
  have hBudget' : invMass ≤ ε * Real.log 2 / 40 := by unfold invMass; rw [hQeq]; exact hBudget
  let q := q0Param Q β
  have hq0 : 0 < q := q0Param_pos (by omega : 2 ≤ Q) hβ0 hβ1
  have hqExp := hq.trans (mul_le_mul_of_nonneg_left hMass' (by norm_num : (0 : ℝ) ≤ 2))
  have hqExp' : q ≤ 2 * (2 : ℝ) ^ (-(r - rCrit δ) * (m : ℝ)) := hqExp
  obtain ⟨hu0, hu1, hGenus, _, hContract⟩ := hOuter ((le_max_right _ _).trans hm₁) hε hεR hq0 hqExp'
  have hRs : 0 ≤ RGV δ - ε := by linarith only [hR, hεR]
  have hLogRate := lowRate_logRate_eq iso hk hm (Real.sqrt (RGV δ - ε))
  rw [Real.sq_sqrt hRs] at hLogRate
  have hZt := Ztilde_pos (by omega : 2 ≤ Q) hβ0 hβ1
  have hMargin := constDelta_log_failure_margin hm hε hs0 hs1 hQ0 hν0.le hZt hLogRate hTilt hνBound hBudget' hMoment
  let encode := fun x => innerEncode G (iso x)
  let Ω := fun i => Fin (tower.n i) → Fin N₀
  let walk := fun (i : ℕ) (a : Ω i) => markovWalkProb P (tower.n i) a
  let W := fun (i : ℕ) (a : Ω i) (f : Fin (tower.n i) → F) =>
    concatWt encode (fun j => (η (a j)).val) f
  have hWalk0 (i : ℕ) (a : Ω i) : 0 ≤ walk i a := markovWalkProb_nonneg P hP0 _ _
  have hW (i : ℕ) (a : Ω i) (f : Fin (tower.n i) → F) : W i a f ≤ tower.n i * m := by
    unfold W concatWt
    calc
      _ ≤ ∑ j : Fin (tower.n i), m := sum_le_sum fun _ _ => hammingWt_le _
      _ = _ := by simp
  have hWeight' (a : F) (ha : a ≠ 0) : δin * (m : ℝ) ≤ (hammingWt (encode a) : ℝ) ∧
      (hammingWt (encode a) : ℝ) ≤ (1 - δin) * (m : ℝ) :=
    hWeight (iso a) (fun hi => ha (iso.injective (by simpa using hi)))
  have hMomentWalk (upper : Bool) (i : ℕ) (f : Fin (tower.n i) → F) (hf : f ≠ 0) :
      (∑ a : Ω i, walk i a * z ^ (if upper then tower.n i * m - W i a f else W i a f)) ≤
        β ^ hammingWt f := by
    have hn : 1 ≤ tower.n i := by
      by_contra h
      have hZero : tower.n i = 0 := by omega
      apply hf
      funext j
      exact Fin.elim0 (Fin.cast hZero j)
    let M' := ((N₀ : ℝ)⁻¹) * ∑ x : Fin N₀, tiltedInnerWeight encode z upper (η x).val
    have hMean : M' = if upper then Mbar else M := markovWalk_tiltedMean_eq η iso G hs0 hs1 upper
    have hMeanLo : U / 2 ≤ M' := by
      rw [hMean]
      cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] <;> assumption
    have hMeanHi : M' ≤ max M Mbar := by
      rw [hMean]
      cases upper
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hMean0 : 0 < M' := (by positivity : 0 < U / 2).trans_le hMeanLo
    have hLambdaMean : lam * B / M' ≤ ν := by
      apply (div_le_iff₀ hMean0).mpr
      have hEval : lam * B = ν * U / 2 := by
        unfold lam
        field_simp [hB0.ne']
        <;> ring
      rw [hEval]
      nlinarith only [mul_le_mul_of_nonneg_left hMeanLo hν0.le]
    have hBound := markovWalk_concat_moment_le hN hn η P hSym hRow hP0 hlam0 hlam1 hν1 hz0 hz1
      hSpec encode hWeight' f upper hLambdaMean
    have hBase : ((1 + 2 * ν) * M') ≤ β := mul_le_mul_of_nonneg_left hMeanHi (by positivity)
    exact hBound.trans (pow_le_pow_left₀ (by positivity) hBase _)
  have hWalk := agTower_weightedFailure_exponent tower m Ω walk W hWalk0 hW hu0 hu1 hz0 hz1 hβ0 hβ1
    (fun i f hf => by simpa only [Bool.false_eq_true, if_false] using hMomentWalk false i f hf)
    (fun i f hf => by simpa only [if_true] using hMomentWalk true i f hf)
    (by dsimp only [Q] at hQeq; simpa only [hQeq] using hGenus)
    (by dsimp only [Q] at hQeq; simpa only [hQeq] using hContract) hMargin
  have hDegreeReal : (2 : ℝ) * (((2 : ℕ) ^ e : ℕ) : ℝ) = (2 : ℝ) ^ (e + 1) := by exact_mod_cast hDegree
  have hLogDegree : log2 ((2 : ℝ) * (((2 : ℕ) ^ e : ℕ) : ℝ)) = ((e + 1 : ℕ) : ℝ) := by
    rw [hDegreeReal, log2, Real.log_pow, mul_div_cancel_right₀ _ hl.ne']
  rw [hLogDegree] at hSeed
  refine ⟨s, G, e, gs, hGreedy, hPrecision, ⟨threshold, approxTilt, hN, hExp, hInputs, hLen, hGenerators⟩,
    hSym, hRow, hP0, markovWalkProb_sum_one hN P hSym hRow, ⟨lam, hlam0, hlam1, hSpec⟩,
    hInj, hWeight, hSeed, hRate, agTower_poleDegree_tendsto tower hu0, ?_⟩
  filter_upwards [hIndependent, hWalk] with i hI hWi
  obtain ⟨C, hIC, hEnc⟩ := hI
  exact ⟨C, hIC, (strictOuterFailureMass_le (m := m) C (walk i) (W i) δ (hWalk0 i)).trans (hWi C), hEnc⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  let axioms ← collectAxioms ``constDelta_cayley_tower
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for constDelta_cayley_tower: {axioms}"
