import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowerTailMultiplier

/-! Use the same inner and outer code for all three low-rate multiplier laws. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

universe v

/-- A nonzero multiplier of bounded zero count preserves the binary code dimension. -/
theorem scaledEncoder_of_multiplier_distance {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g Kmult : ℕ} (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (Cout : AbstractAGCode F n K g)
    (Cmult : AbstractAGCode F n Kmult g) (hInj : Function.Injective (innerEncode G))
    (hDegree : K + g - 1 + (Kmult + g - 1) < n)
    (α : Fin n → F) (hα : α ∈ Cmult.code) (hα0 : α ≠ 0) :
    n - hammingWt α ≤ Kmult + g - 1 ∧
    Function.Injective (scaledEncoder iso G Cout α) ∧
    Module.finrank (ZMod 2) (scaledConcatenatedCode iso G Cout α) = k * K := by
  have hDist := Cmult.primal_dist α hα hα0
  have hZeros : n - hammingWt α ≤ Kmult + g - 1 := by omega
  have hEnc := scaledEncoder_injective iso G Cout α hInj (by omega)
  exact ⟨hZeros, hEnc, scaledConcatenatedCode_finrank iso G Cout α hEnc⟩

/-- The low-rate independent, lower-tail and two-sided bounds use one inner matrix
and one outer code at each tower level. -/
theorem lowRate_joint_tower
    {p c : ℝ} (hp : 0 < p) (hc : Real.sqrt (2 / Real.log 2) < c)
    (hD : 3 ≤ p * (1 - Real.sqrt (2 / Real.log 2) / c)) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ xq : ℚ,
      let x := (xq : ℝ)
      0 < x → x ≤ x₀ →
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let r := (k : ℝ) / (m : ℝ)
      let u := x ^ 2 / r
      ∀ (F : Type v) [Field F] [Fintype F] [DecidableEq F]
        (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F),
        ∃ (b : ℝ) (s : ℚ) (G : Matrix (Fin k) (Fin m) (ZMod 2)),
          G = lowRateGreedyMatrix k m s ∧ s = lowRateAlgorithmTilt xq ∧
          0 < b ∧ b < 1 / 2 ∧ 0 < (s : ℝ) ∧ (s : ℝ) ≤ b ∧ b ≤ (s : ℝ) + x ^ 4 ∧
          let δ := (1 - b) / 2
          let γ := (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹
          let bPlus := (s : ℝ) + x ^ 4
          let tL := fun i => twoSidedMomentOrder (tower.n i) m 0 (s : ℝ) bPlus
          let tB := fun i => twoSidedMomentOrder (tower.n i) m (⌊u * (tower.n i : ℝ)⌋₊ +
            tower.g i - 1) (s : ℝ) bPlus
          RGV δ = x ^ 2 + x ^ 4 ∧ Function.Injective (innerEncode G) ∧
          (∀ a : Fin k → ZMod 2, a ≠ 0 →
            (m : ℝ) * (1 / 2 - Real.sqrt r) ≤ (hammingWt (innerEncode G a) : ℝ)) ∧
          Tendsto (fun i => r * ((⌊u * (tower.n i : ℝ)⌋₊ : ℝ) / tower.n i))
            atTop (𝓝 (x ^ 2)) ∧
          Tendsto (fun i => ((k * (tL i + tower.g i) : ℕ) : ℝ) / ((m * tower.n i : ℕ) : ℝ))
            atTop (𝓝 (r * (thetaUpper (s : ℝ) * (bPlus * (m : ℝ) / 2) + γ))) ∧
          Tendsto (fun i => ((k * (tB i + tower.g i) : ℕ) : ℝ) / ((m * tower.n i : ℕ) : ℝ))
            atTop (𝓝 (r * (thetaUpper (s : ℝ) *
              (bPlus * (m : ℝ) / 2 + (u + γ) * (m : ℝ) / 2) + γ))) ∧
          ∀ᶠ i in atTop,
            let n := tower.n i
            let g := tower.g i
            let K := ⌊u * (n : ℝ)⌋₊
            let tLower := tL i
            let tBoth := tB i
            let bound := (2 : ℝ) ^ (-(x ^ 4 / 2 * ((n : ℝ) * (m : ℝ))))
            ∃ (Cout : AbstractAGCode F n K g)
              (Clower : AbstractAGCode F n (tLower + g) g)
              (Cboth : AbstractAGCode F n (tBoth + g) g)
              (hLower : tLower ≤ tLower + g - g) (hBoth : tBoth ≤ tBoth + g - g),
              tLower = rationalMomentOrder n m 0 s (s + xq ^ 4) ∧
              tBoth = rationalMomentOrder n m (K + g - 1) s (s + xq ^ 4) ∧
              Even tLower ∧ Even tBoth ∧
              (K + g - 1) + (tLower + 2 * g - 1) < n ∧
              (K + g - 1) + (tBoth + 2 * g - 1) < n ∧
              independentFailureFraction iso G Cout δ ≤ bound ∧
              lowerTailMultiplierFailureFraction iso G Cout Clower hLower δ ≤ bound ∧
              dualMultiplierFailureFraction iso G Cout Cboth hBoth δ ≤ bound ∧
              (∀ α : Fin n → F, (∀ j, α j ≠ 0) →
                Function.Injective (scaledEncoder iso G Cout α) ∧
                Module.finrank (ZMod 2) (scaledConcatenatedCode iso G Cout α) = k * K) ∧
              (∀ seed : (Fin (tLower + g) × Fin k) → ZMod 2,
                (agCode_tWiseIndep Clower hLower).pmf (agCode_binarySeedEquiv iso Clower seed).1 =
                  ((2 : ℝ) ^ (k * (tLower + g)))⁻¹) ∧
              (∀ seed : (Fin (tBoth + g) × Fin k) → ZMod 2,
                (agCode_tWiseIndep Cboth hBoth).pmf (agCode_binarySeedEquiv iso Cboth seed).1 =
                  ((2 : ℝ) ^ (k * (tBoth + g)))⁻¹) ∧
              (∀ α : Fin n → F, α ∈ Clower.code → α ≠ 0 →
                n - hammingWt α ≤ tLower + 2 * g - 1 ∧
                Function.Injective (scaledEncoder iso G Cout α) ∧
                Module.finrank (ZMod 2) (scaledConcatenatedCode iso G Cout α) = k * K) ∧
              (∀ α : Fin n → F, α ∈ Cboth.code → α ≠ 0 →
                n - hammingWt α ≤ tBoth + 2 * g - 1 ∧
                Function.Injective (scaledEncoder iso G Cout α) ∧
                Module.finrank (ZMod 2) (scaledConcatenatedCode iso G Cout α) = k * K) := by
  obtain ⟨x₀, hx₀, hParams⟩ := lowRate_exists_failureParameters.{v} hp hc hD
  refine ⟨x₀, hx₀, ?_⟩
  intro xq x hx0 hx k m r u F _ _ _ iso tower
  obtain ⟨b, s, G, hGreedy, hm, hb0, hb1, hs0, hsb, hbs, hAlgorithm, hRate, hInj, hWeight, hu0, hu1,
    hγu, hPole, hPole1, hSum, hMass, hZ, hContract, hMargin⟩ := hParams hx0 hx F iso
  let δ := (1 - b) / 2
  let bPlus := (s : ℝ) + x ^ 4
  have hbδ : 1 - 2 * δ = b := by dsimp only [δ]; ring
  have hbPlus : 1 - 2 * δ ≤ bPlus := by rw [hbδ]; exact hbs
  have hs1 : (s : ℝ) < 1 := (hsb.trans hb1.le).trans_lt (by norm_num)
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith only [hb1]
  have hδ1 : δ < 1 / 2 := by dsimp only [δ]; linarith only [hb0]
  have hPoleδ : u + (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹ < (1 - 2 * δ) / 2 := by
    rw [hbδ]
    exact hPole
  have hQ : (0 : ℝ) < Fintype.card F := by exact_mod_cast (Fintype.card_pos (α := F))
  have hZlt : ZVal G (s : ℝ) < 1 := hZ.trans_le (sub_le_self _ (inv_nonneg.mpr hQ.le))
  have hr : r ≠ 0 := by
    intro hr
    change 0 < x ^ 2 / r at hu0
    simp [hr] at hu0
  have hTarget : r * u = x ^ 2 := by
    change r * (x ^ 2 / r) = x ^ 2
    field_simp
  have hRateLimit := (agTower_floorDimension_tendsto tower hu0.le).const_mul r
  rw [hTarget] at hRateLimit
  have hθ : 0 ≤ thetaUpper (s : ℝ) :=
    ((mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs0.le).trans (thetaParam_bounds hs0 hs1).1).trans
      (thetaParam_bounds hs0 hs1).2
  have hbPlus0 : 0 ≤ bPlus := hb0.le.trans hbs
  have hZero : Tendsto (fun i : ℕ => ((0 : ℕ) : ℝ) / (tower.n i : ℝ)) atTop (𝓝 0) := by
    simp only [Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  have hLowerOrder := multiplierOrder_div_tendsto m hθ hbPlus0 tower.n_tendsto hZero
  have hBothOrder := multiplierOrder_div_tendsto m hθ hbPlus0 tower.n_tendsto
    (agTower_poleDegree_tendsto tower hu0)
  simp only [zero_mul, zero_div, add_zero] at hLowerOrder
  refine ⟨b, s, G, hGreedy, hAlgorithm xq rfl, hb0, hb1, hs0, hsb, hbs, hRate, hInj, hWeight, hRateLimit, ?_, ?_, ?_⟩
  · simpa only [twoSidedMomentOrder] using
      multiplierSeedRate_tendsto k m hLowerOrder tower.g_ratio
  · simpa only [twoSidedMomentOrder] using
      multiplierSeedRate_tendsto k m hBothOrder tower.g_ratio
  have hIndependent := agTower_independentFailure_exponent_forall tower iso G hs0 hs1 hδ0 hδ1
    hu0 hu1 hγu hPole1 hMass hZ hContract hMargin
  have hLower := agTower_lowerTailMultiplierFailure_exponent_forall hm tower iso G hs0 hs1 hδ1
    hu0 hu1 hbPlus hZlt hγu hPoleδ hSum hContract hMargin
  have hBoth := agTower_dualMultiplierFailure_exponent_forall hm tower iso G hs0 hs1 hδ0 hδ1
    hu0 hu1 hbPlus hZlt hγu hPoleδ hSum hContract hMargin
  have hLowerCodes := agTower_eventually_lowerTail_multiplier_codes tower hm hu0 hδ1 hs0 hs1
    hbPlus hγu hPoleδ hSum
  have hBothCodes := agTower_eventually_multiplier_codes tower hm hu0 hδ1 hs0 hs1
    hbPlus hγu hPoleδ hSum
  filter_upwards [hIndependent, hLower, hBoth, hLowerCodes, hBothCodes]
    with i hI hL hB hLC hBC
  obtain ⟨⟨Cout⟩, hI⟩ := hI
  obtain ⟨_, Clower, hl, hL⟩ := hL
  obtain ⟨_, Cboth, hb, hB⟩ := hB
  obtain ⟨_, _, _, hlEven, hlDegrees, _⟩ := hLC
  obtain ⟨_, _, _, hbEven, hbDegrees, _⟩ := hBC
  refine ⟨Cout, Clower, Cboth, hl, hb, ?_, ?_, hlEven, hbEven, hlDegrees, hbDegrees,
    hI Cout, hL Cout, hB Cout, ?_,
    agCode_binarySeed_probability iso Clower hl, agCode_binarySeed_probability iso Cboth hb, ?_, ?_⟩
  · simp only [rationalMomentOrder_eq, Rat.cast_add, Rat.cast_pow, x]
  · simp only [rationalMomentOrder_eq, Rat.cast_add, Rat.cast_pow, x]
  · intro α hα
    have hWt : hammingWt α = tower.n i := by simp [hammingWt, hα]
    have hZeros : tower.n i - hammingWt α <
        tower.n i - (⌊u * (tower.n i : ℝ)⌋₊ + tower.g i - 1) := by
      rw [hWt, Nat.sub_self]
      exact Nat.sub_pos_of_lt Cout.hmu_lt
    have hEnc := scaledEncoder_injective iso G Cout α hInj hZeros
    exact ⟨hEnc, scaledConcatenatedCode_finrank iso G Cout α hEnc⟩
  · intro α hα hα0
    simpa only [two_mul, ← add_assoc] using
      scaledEncoder_of_multiplier_distance iso G Cout Clower hInj
        (by simpa only [two_mul, ← add_assoc] using hlDegrees) α hα hα0
  · intro α hα hα0
    simpa only [two_mul, ← add_assoc] using
      scaledEncoder_of_multiplier_distance iso G Cout Cboth hInj
        (by simpa only [two_mul, ← add_assoc] using hbDegrees) α hα hα0

/-- The concatenated distance uses the real inner-weight guarantee directly.
Rounding the inner bound up to an integer preserves the coordinate-wise guarantee. -/
theorem scaledEncoder_weight_of_real_inner_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g erasures : ℕ} (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (Cout : AbstractAGCode F n K g)
    {d : ℝ} (hInner : ∀ a : Fin k → ZMod 2, a ≠ 0 → d ≤ (hammingWt (innerEncode G a) : ℝ))
    (α : Fin n → F) (hZeros : n - hammingWt α ≤ erasures)
    (f : Fin n → F) (hf : f ∈ Cout.code) (hf0 : f ≠ 0) :
    d * ((n - (K + g - 1) - erasures : ℕ) : ℝ) ≤
      (concatWt (fun a => innerEncode G (iso a)) α f : ℝ) := by
  have hRounded (a : Fin k → ZMod 2) (ha : a ≠ 0) : ⌈d⌉₊ ≤ hammingWt (innerEncode G a) :=
    Nat.ceil_le.mpr (hInner a ha)
  have h := theorem1_injective_and_gmd_dist iso G Cout hRounded α hZeros f hf hf0
  have hCast : (⌈d⌉₊ : ℝ) * ((n - (K + g - 1) - erasures : ℕ) : ℝ) ≤
      (concatWt (fun a => innerEncode G (iso a)) α f : ℝ) := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_right (Nat.le_ceil d) (Nat.cast_nonneg _)).trans hCast


/-- Half the normalized distance has a quarter-length lower bound with an
explicit square-root loss. The pole degree and multiplier erasures enter
through their sum, with zero erasures for the independent sampler. -/
theorem lowRate_halfDistance_ge {x r erased pole Cr Ce Cp : ℝ}
    (hCr : 0 ≤ Cr) (hrUpper : r ≤ Cr * x)
    (he : 0 ≤ erased) (hpole : 0 ≤ pole)
    (heUpper : erased ≤ Ce * Real.sqrt x) (hpoleUpper : pole ≤ Cp * Real.sqrt x) :
    1 / 4 - (Real.sqrt Cr / 2 + (Ce + Cp) / 4) * Real.sqrt x ≤
      (1 / 2 - Real.sqrt r) * (1 - pole - erased) / 2 := by
  have hrRoot : Real.sqrt r ≤ Real.sqrt Cr * Real.sqrt x := by
    rw [← Real.sqrt_mul hCr]
    exact Real.sqrt_le_sqrt hrUpper
  have hCross : 0 ≤ Real.sqrt r * (pole + erased) :=
    mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hpole he)
  nlinarith only [hrRoot, heUpper, hpoleUpper, hCross]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``scaledEncoder_of_multiplier_distance, ``lowRate_joint_tower,
      ``scaledEncoder_weight_of_real_inner_bound, ``lowRate_halfDistance_ge] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
