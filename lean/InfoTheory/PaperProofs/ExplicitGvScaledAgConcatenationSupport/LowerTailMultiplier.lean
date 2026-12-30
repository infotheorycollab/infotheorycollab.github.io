import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.DualMultiplierFailure
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateIndependent

/-! The smaller multiplier code suffices when only the lower weight tail is constrained. -/

open Filter Finset
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

universe v

/-- Mass of seeds for which a nonzero outer word encodes below the lower threshold. -/
noncomputable def lowerTailMultiplierFailureFraction {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k m n K g Kmult t : ℕ} (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (Cout : AbstractAGCode F n K g)
    (Cmult : AbstractAGCode F n Kmult g) (ht : t ≤ Kmult - g) (δ : ℝ) : ℝ :=
  let N := (n : ℝ) * (m : ℝ)
  let encode (a : F) := innerEncode G (iso a)
  ∑ α ∈ univ.filter (fun α : Fin n → F => ∃ f ∈ Cout.code, f ≠ 0 ∧
      (concatWt encode α f : ℝ) ≤ δ * N), (agCode_tWiseIndep Cmult ht).pmf α

/-- In the lower-tail ensemble the zero multiplier is a bad outcome.
Removing it and renormalizing can only decrease the failure probability. -/
theorem lowerTailMultiplierFailure_condition_nonzero_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m n K g Kmult t : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (Cout : AbstractAGCode F n K g) (Cmult : AbstractAGCode F n Kmult g)
    (ht : t ≤ Kmult - g) {δ : ℝ} (hδ : 0 ≤ δ) :
    let μ := agCode_tWiseIndep Cmult ht
    let bad := univ.filter (fun α : Fin n → F => ∃ f ∈ Cout.code, f ≠ 0 ∧
      (concatWt (fun a => innerEncode G (iso a)) α f : ℝ) ≤ δ * ((n : ℝ) * (m : ℝ)))
    (∑ α ∈ bad.erase 0, μ.pmf α) / (1 - μ.pmf 0) ≤
      lowerTailMultiplierFailureFraction iso G Cout Cmult ht δ := by
  intro μ bad
  let Q := Fintype.card F
  have hQ : 2 ≤ Q := Fintype.one_lt_card
  have hCount : Fintype.card Cout.code = Q ^ K := by
    rw [Module.card_eq_pow_finrank (K := F), Cout.finrank_eq]
  have hGt : 1 < Fintype.card Cout.code := by
    rw [hCount]
    exact hQ.trans (Nat.le_self_pow (by have := Cout.hK_pos; omega) Q)
  obtain ⟨f, hf⟩ := Fintype.exists_ne_of_one_lt_card hGt (0 : Cout.code)
  have hBad : (0 : Fin n → F) ∈ bad := by
    refine mem_filter.mpr ⟨mem_univ _, f.1, f.2, fun hz => hf (Subtype.ext hz), ?_⟩
    have hWt : concatWt (fun a => innerEncode G (iso a)) 0 f.1 = 0 := by
      simp [concatWt, innerEncode, hammingWt_zero]
    rw [hWt, Nat.cast_zero]
    positivity
  have hPower : 2 ≤ Q ^ Kmult :=
    hQ.trans (Nat.le_self_pow (by have := Cmult.hK_pos; omega) Q)
  have hPowerReal : (2 : ℝ) ≤ (Q : ℝ) ^ Kmult := by exact_mod_cast hPower
  have hμ0 : μ.pmf 0 < 1 := by
    change (if (0 : Fin n → F) ∈ Cmult.code then ((Q : ℝ) ^ Kmult)⁻¹ else 0) < 1
    rw [if_pos Cmult.code.zero_mem]
    exact (inv_lt_one₀ (by linarith only [hPowerReal])).mpr (by linarith only [hPowerReal])
  have hSum := sum_erase_add bad μ.pmf hBad
  have hMass : (∑ α ∈ bad, μ.pmf α) ≤ 1 := by
    rw [← μ.sum_eq_one]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun α _ _ => μ.nonneg α)
  change (∑ α ∈ bad.erase 0, μ.pmf α) / (1 - μ.pmf 0) ≤ ∑ α ∈ bad, μ.pmf α
  rw [div_le_iff₀ (sub_pos.mpr hμ0)]
  nlinarith only [hSum, mul_nonneg (μ.nonneg 0) (sub_nonneg.mpr hMass)]

/-- The lower-tail union bound needs only the lower tilted deviation to fit the
moment order. This permits a smaller AG multiplier seed than two-sided balance. -/
theorem lowerTailMultiplierFailure_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g Kmult t : ℕ} (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (Cout : AbstractAGCode F n K g)
    (Cmult : AbstractAGCode F n Kmult g) (ht : t ≤ Kmult - g) (heven : Even t)
    (htwo : 2 ≤ t) {s δ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hZ1 : ZVal G s < 1)
    (hRange : ∀ w : ℕ, n - (K + g - 1) ≤ w → w ≤ n →
      let T := (w : ℝ) * (m : ℝ) / 2 - δ * ((n : ℝ) * (m : ℝ))
      2 ≤ thetaParam s * T ∧ thetaParam s * T ≤ (t : ℝ)) :
    let Q := Fintype.card F
    let N := (n : ℝ) * (m : ℝ)
    lowerTailMultiplierFailureFraction iso G Cout Cmult ht δ ≤
      Real.exp 3 * Real.sqrt (t : ℝ) * (zParam s) ^ (-(δ * N)) *
        (Q : ℝ) ^ K * (Ztilde Q (ZVal G s)) ^ n *
        (1 + (Q : ℝ) ^ g * binTailGt n (q0Param Q (ZVal G s)) (K - g)) := by
  intro Q N
  let encode (a : F) := innerEncode G (iso a)
  let μ := agCode_tWiseIndep Cmult ht
  let words := univ.filter (fun f : Fin n → F => f ∈ Cout.code ∧ f ≠ 0)
  let tail (α f : Fin n → F) := (concatWt encode α f : ℝ) ≤ δ * N
  let bad (α : Fin n → F) := ∃ f ∈ Cout.code, f ≠ 0 ∧ tail α f
  let P := Real.exp 3 * Real.sqrt (t : ℝ) * (zParam s) ^ (-(δ * N))
  have hpoint (α : Fin n → F) :
      (if bad α then μ.pmf α else 0) ≤
        ∑ f ∈ words, if tail α f then μ.pmf α else 0 := by
    have hnonneg (f : Fin n → F) : 0 ≤ if tail α f then μ.pmf α else 0 := by
      split_ifs
      · exact μ.nonneg α
      · exact le_rfl
    by_cases h : bad α
    · have hwitness := h
      obtain ⟨f, hf, hf0, htail⟩ := hwitness
      have hmem : f ∈ words := mem_filter.mpr ⟨mem_univ _, hf, hf0⟩
      rw [if_pos h]
      simpa only [if_pos htail] using single_le_sum (fun f _ => hnonneg f) hmem
    · rw [if_neg h]
      exact sum_nonneg fun f _ => hnonneg f
  have hunion := sum_le_sum (s := univ) fun α _ => hpoint α
  rw [sum_comm] at hunion
  have htailBound (f : Fin n → F) (hf : f ∈ words) :
      (∑ α : Fin n → F, if tail α f then μ.pmf α else 0) ≤ P * (ZVal G s) ^ hammingWt f := by
    obtain ⟨hfC, hf0⟩ := (mem_filter.mp hf).2
    obtain ⟨hT0, hT1⟩ := hRange (hammingWt f) (Cout.primal_dist f hfC hf0) (hammingWt_le f)
    rw [← sum_filter]
    exact (lemma3_cosh_tilt (δ := δ) iso G hs0 hs1 heven htwo μ f hf0).1 hT0 hT1
  have hZ0 : 0 < ZVal G s :=
    (show 0 < UParam m s by unfold UParam; positivity).trans_le (lemma1_walsh_ineqs G hs0).1
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hQ0 : 0 < (Q : ℝ) := by positivity
  have hZt := Ztilde_pos hQ2 hZ0 hZ1
  have hOuter :=
    (div_le_iff₀ (show 0 < (Q : ℝ) ^ K * (Ztilde Q (ZVal G s)) ^ n by positivity)).mp
      (lemma2_outer_count Cout hZ0 hZ1 (j₁ := 0) (Nat.zero_le (K - g))).2
  have hP : 0 ≤ P := by
    have hz : 0 < zParam s := div_pos (by linarith) (by positivity)
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hz.le _)
  calc
    lowerTailMultiplierFailureFraction iso G Cout Cmult ht δ
        = ∑ α : Fin n → F, if bad α then μ.pmf α else 0 := by
          rw [← sum_filter]
          rfl
    _ ≤ ∑ f ∈ words, ∑ α : Fin n → F, if tail α f then μ.pmf α else 0 := hunion
    _ ≤ ∑ f ∈ words, P * (ZVal G s) ^ hammingWt f := sum_le_sum htailBound
    _ = P * ∑ f ∈ words, (ZVal G s) ^ hammingWt f := by rw [mul_sum]
    _ ≤ P * ((1 + (Q : ℝ) ^ g * binTailGt n (q0Param Q (ZVal G s)) (K - g)) *
          ((Q : ℝ) ^ K * (Ztilde Q (ZVal G s)) ^ n)) := mul_le_mul_of_nonneg_left hOuter hP
    _ = _ := by dsimp only [P]; ring

/-- The largest lower deviation occurs at full support, so the lower tail needs
no pole-degree term in the even moment order. -/
theorem lowerTail_momentOrder_range {n m w : ℕ} (hw : w ≤ n) {δ s bPlus : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hbPlus : 1 - 2 * δ ≤ bPlus)
    (hlo : 2 ≤ thetaParam s * ((w : ℝ) * (m : ℝ) / 2 - δ * ((n : ℝ) * (m : ℝ)))) :
    thetaParam s * ((w : ℝ) * (m : ℝ) / 2 - δ * ((n : ℝ) * (m : ℝ))) ≤
      (twoSidedMomentOrder n m 0 s bPlus : ℝ) := by
  have hθ : 0 < thetaParam s := by linarith only [hs0, (thetaParam_bounds hs0 hs1).1]
  have hwm := mul_le_mul_of_nonneg_right (show (w : ℝ) ≤ n by exact_mod_cast hw)
    (Nat.cast_nonneg m)
  have hBN := mul_le_mul_of_nonneg_right hbPlus
    (show 0 ≤ (n : ℝ) * (m : ℝ) by positivity)
  have hTd : (w : ℝ) * (m : ℝ) / 2 - δ * ((n : ℝ) * (m : ℝ)) ≤
      bPlus * ((n : ℝ) * (m : ℝ)) / 2 := by
    linarith only [hwm, hBN,
      show (1 - 2 * δ) * ((n : ℝ) * (m : ℝ)) =
        (n : ℝ) * (m : ℝ) - 2 * (δ * ((n : ℝ) * (m : ℝ))) by ring]
  have hB : 0 ≤ bPlus * ((n : ℝ) * (m : ℝ)) / 2 := by
    by_contra! hneg
    have hTneg := hTd.trans_lt hneg
    linarith only [hlo, mul_neg_of_pos_of_neg hθ hTneg]
  refine (mul_le_mul_of_nonneg_left hTd hθ.le).trans
    ((mul_le_mul_of_nonneg_right (thetaParam_bounds hs0 hs1).2 hB).trans ?_)
  simpa only [twoSidedMomentOrder, Nat.cast_zero, zero_mul, zero_div, add_zero]
    using le_evenMomentOrder (thetaUpper s * (bPlus * ((n : ℝ) * (m : ℝ)) / 2))

/-- At each sufficiently large tower level the smaller order still gives a multiplier
code whose possible zero coordinates fit the outer code's erasure budget. -/
theorem agTower_eventually_lowerTail_multiplier_codes
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (tower : AbstractAGTower F)
    {m : ℕ} (hm : 0 < m) {u δ s bPlus : ℝ} (hu : 0 < u)
    (hδ : δ < 1 / 2) (hs0 : 0 < s) (hs1 : s < 1) (hbPlus : 1 - 2 * δ ≤ bPlus) :
    let γ := (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹
    let τ := thetaUpper s * (bPlus * (m : ℝ) / 2 + (u + γ) * (m : ℝ) / 2)
    γ < u → u + γ < (1 - 2 * δ) / 2 → u + γ + τ + 2 * γ < 1 →
    ∀ᶠ i in atTop,
      let n := tower.n i
      let g := tower.g i
      let K := ⌊u * (n : ℝ)⌋₊
      let μ := K + g - 1
      let t := twoSidedMomentOrder n m 0 s bPlus
      Nonempty (AbstractAGCode F n K g) ∧
      Nonempty (AbstractAGCode F n (t + g) g) ∧
      2 ≤ t ∧ Even t ∧ μ + (t + 2 * g - 1) < n ∧
      ∀ w : ℕ, n - μ ≤ w → w ≤ n →
        let T := (w : ℝ) * (m : ℝ) / 2 - δ * ((n : ℝ) * (m : ℝ))
        2 ≤ thetaParam s * T ∧ thetaParam s * T ≤ (t : ℝ) := by
  intro γ τ hgap hμsmall hsum
  have hCodes := agTower_eventually_multiplier_codes tower hm hu hδ hs0 hs1 hbPlus hgap hμsmall hsum
  filter_upwards [hCodes] with i hi
  let n := tower.n i
  let g := tower.g i
  let K := ⌊u * (n : ℝ)⌋₊
  let μ := K + g - 1
  let t := twoSidedMomentOrder n m 0 s bPlus
  obtain ⟨hC, _, _, _, hdeg, hRange⟩ := hi
  have hθ : 0 ≤ thetaUpper s :=
    (show 0 ≤ thetaParam s by linarith only [hs0, (thetaParam_bounds hs0 hs1).1]).trans
      (thetaParam_bounds hs0 hs1).2
  have htBound : t ≤ twoSidedMomentOrder n m μ s bPlus := by
    unfold t twoSidedMomentOrder evenMomentOrder
    apply Nat.mul_le_mul_left
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hθ
    simpa only [Nat.cast_zero, zero_mul, zero_div, add_zero] using
      (le_add_of_nonneg_right (a := bPlus * ((n : ℝ) * (m : ℝ)) / 2)
        (show 0 ≤ (μ : ℝ) * (m : ℝ) / 2 by positivity))
  have hSmallRange (w : ℕ) (hwl : n - μ ≤ w) (hwh : w ≤ n) :
      let T := (w : ℝ) * (m : ℝ) / 2 - δ * ((n : ℝ) * (m : ℝ))
      2 ≤ thetaParam s * T ∧ thetaParam s * T ≤ (t : ℝ) := by
    have hlo := (hRange w hwl hwh).1
    exact ⟨hlo, lowerTail_momentOrder_range hwh hs0 hs1 hbPlus hlo⟩
  have ht2 : 2 ≤ t := by
    have h := hSmallRange n (Nat.sub_le _ _) le_rfl
    exact_mod_cast h.1.trans h.2
  change μ + (twoSidedMomentOrder n m μ s bPlus + 2 * g - 1) < n at hdeg
  have hSmallDegree : μ + (t + 2 * g - 1) < n :=
    lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.sub_le_sub_right (Nat.add_le_add_right htBound _) 1) μ) hdeg
  have hMult := agTower_multiplierCode tower i t (by omega) (by omega)
  exact ⟨hC, ⟨hMult⟩, ht2, evenMomentOrder_even _, hSmallDegree, hSmallRange⟩

/-- The lower-tail sampler at the smaller moment order has the same eventual
exponential failure rate as the two-sided construction. -/
theorem agTower_lowerTailMultiplierFailure_exponent_forall {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m : ℕ} (hm : 0 < m) (tower : AbstractAGTower F) (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) {s δ u ε bPlus : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hδ1 : δ < 1 / 2)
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
      let t := twoSidedMomentOrder n m 0 s bPlus
      Nonempty (AbstractAGCode F n K g) ∧
      ∃ (Cmult : AbstractAGCode F n (t + g) g) (hdual : t ≤ t + g - g),
        ∀ Cout : AbstractAGCode F n K g,
          lowerTailMultiplierFailureFraction iso G Cout Cmult hdual δ ≤
            (2 : ℝ) ^ (-(ε * ((n : ℝ) * (m : ℝ)))) := by
  intro Q γ τ hgap hdegree hsum hcontract hmargin
  let Z := ZVal G s
  let U := UParam m s
  let q := q0Param Q Z
  let K (i : ℕ) := ⌊u * (tower.n i : ℝ)⌋₊
  let t (i : ℕ) := twoSidedMomentOrder (tower.n i) m 0 s bPlus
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
  have hCodes := agTower_eventually_lowerTail_multiplier_codes tower hm hu0 hδ1 hs0 hs1 hbPlus hgap hdegree hsum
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
  have hf := lowerTailMultiplierFailure_le iso G Cout Cmult hDual heven ht2 hs0 hs1 hZlt hRange
  dsimp only at hf
  change lowerTailMultiplierFailureFraction iso G Cout Cmult hDual δ ≤ _ at hf
  refine hf.trans ?_
  have hκ : 0 ≤ Real.exp 3 * Real.sqrt (t i : ℝ) *
      (zParam s) ^ (-(δ * ((tower.n i : ℝ) * (m : ℝ)))) * (Q : ℝ) ^ K i := by
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hz.le _)) (by positivity)
  have hPow := pow_le_pow_left₀ (hZ.le.trans hZu) hZtilde (tower.n i)
  have hR1 : 0 ≤ 1 + R i := by linarith only [hRi]
  have hStep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hκ) hR1
  change Real.exp 3 * Real.sqrt (t i : ℝ) * (zParam s) ^ (-(δ * ((tower.n i : ℝ) * (m : ℝ)))) *
    (Q : ℝ) ^ K i * (Ztilde Q Z) ^ tower.n i * (1 + R i) ≤ _
  refine hStep.trans ?_
  have hUpperNonneg : 0 ≤
      Real.exp 3 * Real.sqrt (t i : ℝ) * (zParam s) ^ (-(δ * ((tower.n i : ℝ) * (m : ℝ)))) *
        (Q : ℝ) ^ K i * (Z + (Q : ℝ)⁻¹) ^ tower.n i * (1 + R i) :=
    mul_nonneg (mul_nonneg hκ (pow_nonneg hZplus.le _)) hR1
  calc
    _ ≤ 2 * (Real.exp 3 * Real.sqrt (t i : ℝ) * (zParam s) ^ (-(δ * ((tower.n i : ℝ) * (m : ℝ)))) *
        (Q : ℝ) ^ K i * (Z + (Q : ℝ)⁻¹) ^ tower.n i * (1 + R i)) := by linarith only [hUpperNonneg]
    _ = P i * (zParam s) ^ (-(δ * ((tower.n i : ℝ) * (m : ℝ)))) *
          (Q : ℝ) ^ K i * (Z + (Q : ℝ)⁻¹) ^ tower.n i := by
      dsimp only [P]
      ring
    _ ≤ _ := hUp

/-- The lower-tail multiplier failure bound holds for an outer code at each
sufficiently large tower level. -/
theorem agTower_lowerTailMultiplierFailure_exponent {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m : ℕ} (hm : 0 < m) (tower : AbstractAGTower F) (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) {s δ u ε bPlus : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hδ1 : δ < 1 / 2)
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
      let t := twoSidedMomentOrder n m 0 s bPlus
      ∃ (Cout : AbstractAGCode F n K g) (Cmult : AbstractAGCode F n (t + g) g)
        (hdual : t ≤ t + g - g),
        lowerTailMultiplierFailureFraction iso G Cout Cmult hdual δ ≤
          (2 : ℝ) ^ (-(ε * ((n : ℝ) * (m : ℝ)))) := by
  intro Q γ τ hgap hdegree hsum hcontract hmargin
  have h := agTower_lowerTailMultiplierFailure_exponent_forall hm tower iso G hs0 hs1 hδ1 hu0 hu1
    hbPlus hZlt hgap hdegree hsum hcontract hmargin
  filter_upwards [h] with i hi
  obtain ⟨⟨Cout⟩, Cmult, hdual, hBad⟩ := hi
  exact ⟨Cout, Cmult, hdual, hBad Cout⟩

/-- The low-rate concatenation with a multiplier code sized for only the lower tail. -/
theorem lowRate_lowerTail_tower
    {p c : ℝ} (hp : 0 < p) (hc : Real.sqrt (2 / Real.log 2) < c)
    (hD : 3 ≤ p * (1 - Real.sqrt (2 / Real.log 2) / c)) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {x : ℝ}, 0 < x → x ≤ x₀ →
      let k := lowRateDimension p x
      let m := lowRateLength c x k
      let u := x ^ 2 / ((k : ℝ) / (m : ℝ))
      ∀ (F : Type v) [Field F] [Fintype F] [DecidableEq F]
        (iso : F ≃+ (Fin k → ZMod 2)) (tower : AbstractAGTower F),
        ∃ (b : ℝ) (s : ℚ) (G : Matrix (Fin k) (Fin m) (ZMod 2)),
          0 < b ∧ b < 1 / 2 ∧ 0 < (s : ℝ) ∧ (s : ℝ) ≤ b ∧ b ≤ (s : ℝ) + x ^ 4 ∧
          let δ := (1 - b) / 2
          let bPlus := (s : ℝ) + x ^ 4
          let γ := (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹
          let τ := thetaUpper (s : ℝ) * (bPlus * (m : ℝ) / 2)
          let t := fun i => twoSidedMomentOrder (tower.n i) m 0 (s : ℝ) bPlus
          RGV δ = x ^ 2 + x ^ 4 ∧ Function.Injective (innerEncode G) ∧
          (∀ a : Fin k → ZMod 2, a ≠ 0 →
            (m : ℝ) * (1 / 2 - Real.sqrt ((k : ℝ) / (m : ℝ))) ≤ (hammingWt (innerEncode G a) : ℝ)) ∧
          Tendsto (fun i => ((k * (t i + tower.g i) : ℕ) : ℝ) / ((m * tower.n i : ℕ) : ℝ))
            atTop (𝓝 (((k : ℝ) / m) * (τ + γ))) ∧
          ∀ᶠ i in atTop,
            let n := tower.n i
            let g := tower.g i
            let K := ⌊u * (n : ℝ)⌋₊
            let tMax := t i
            ∃ (Cout : AbstractAGCode F n K g) (Cmult : AbstractAGCode F n (tMax + g) g)
              (hDual : tMax ≤ tMax + g - g),
              Even tMax ∧ (K + g - 1) + (tMax + 2 * g - 1) < n ∧
              lowerTailMultiplierFailureFraction iso G Cout Cmult hDual δ ≤
                (2 : ℝ) ^ (-(x ^ 4 / 2 * ((n : ℝ) * (m : ℝ)))) ∧
              (∀ seed : (Fin (tMax + g) × Fin k) → ZMod 2,
                (agCode_tWiseIndep Cmult hDual).pmf (agCode_binarySeedEquiv iso Cmult seed).1 =
                  ((2 : ℝ) ^ (k * (tMax + g)))⁻¹) ∧
              ∀ α : Fin n → F, α ∈ Cmult.code → α ≠ 0 →
                n - hammingWt α ≤ tMax + 2 * g - 1 ∧
                Function.Injective (scaledEncoder iso G Cout α) ∧
                Module.finrank (ZMod 2) (scaledConcatenatedCode iso G Cout α) = k * K := by
  obtain ⟨x₀, hx₀, hParams⟩ := lowRate_exists_failureParameters.{v} hp hc hD
  refine ⟨x₀, hx₀, ?_⟩
  intro x hx0 hx k m u F _ _ _ iso tower
  obtain ⟨b, s, G, _, hm, hb0, hb1, hs0, hsb, hbs, _, hRate, hInj, hWeight, hu0, hu1,
    hγu, hPole, _, hSum, _, hZ, hContract, hMargin⟩ := hParams hx0 hx F iso
  let δ := (1 - b) / 2
  let bPlus := (s : ℝ) + x ^ 4
  have hbδ : 1 - 2 * δ = b := by dsimp only [δ]; ring
  have hbPlus : 1 - 2 * δ ≤ bPlus := by rw [hbδ]; exact hbs
  have hbPlus0 : 0 ≤ bPlus := hb0.le.trans hbs
  have hs1 : (s : ℝ) < 1 := (hsb.trans hb1.le).trans_lt (by norm_num)
  have hδ1 : δ < 1 / 2 := by dsimp only [δ]; linarith only [hb0]
  have hPoleδ : u + (Real.sqrt (Fintype.card F : ℝ) - 1)⁻¹ < (1 - 2 * δ) / 2 := by
    rw [hbδ]
    exact hPole
  have hQ : (0 : ℝ) < Fintype.card F := by exact_mod_cast (Fintype.card_pos (α := F))
  have hZlt : ZVal G (s : ℝ) < 1 := hZ.trans_le (sub_le_self _ (inv_nonneg.mpr hQ.le))
  have hθ : 0 ≤ thetaUpper (s : ℝ) :=
    ((mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs0.le).trans (thetaParam_bounds hs0 hs1).1).trans
      (thetaParam_bounds hs0 hs1).2
  have hZero : Tendsto (fun i : ℕ => ((0 : ℕ) : ℝ) / (tower.n i : ℝ)) atTop (𝓝 0) := by
    simp only [Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  have hOrder := multiplierOrder_div_tendsto m hθ hbPlus0 tower.n_tendsto hZero
  simp only [zero_mul, zero_div, add_zero] at hOrder
  have hSeed := multiplierSeedRate_tendsto k m hOrder tower.g_ratio
  have hFailure := agTower_lowerTailMultiplierFailure_exponent hm tower iso G hs0 hs1 hδ1 hu0 hu1
    hbPlus hZlt hγu hPoleδ hSum hContract hMargin
  have hCodes := agTower_eventually_lowerTail_multiplier_codes tower hm hu0 hδ1 hs0 hs1
    hbPlus hγu hPoleδ hSum
  refine ⟨b, s, G, hb0, hb1, hs0, hsb, hbs, hRate, hInj, hWeight, hSeed, ?_⟩
  filter_upwards [hFailure, hCodes] with i hi hc_i
  obtain ⟨Cout, Cmult, hDual, hBad⟩ := hi
  obtain ⟨_, _, _, htEven, hDegrees, _⟩ := hc_i
  refine ⟨Cout, Cmult, hDual, htEven, hDegrees, hBad, agCode_binarySeed_probability iso Cmult hDual, ?_⟩
  intro α hα hα0
  have hDist := Cmult.primal_dist α hα hα0
  have hWtLe := hammingWt_le α
  have hZeros : tower.n i - hammingWt α ≤
      twoSidedMomentOrder (tower.n i) m 0 s bPlus +
        2 * tower.g i - 1 := by
    have h1 : tower.n i - (twoSidedMomentOrder (tower.n i) m 0 s bPlus +
        tower.g i + tower.g i - 1) ≤ hammingWt α := hDist
    omega
  have hStrict : tower.n i - hammingWt α < tower.n i - (⌊u * (tower.n i : ℝ)⌋₊ + tower.g i - 1) := by
    have h2 : (⌊u * (tower.n i : ℝ)⌋₊ + tower.g i - 1) +
        (twoSidedMomentOrder (tower.n i) m 0 s bPlus +
          2 * tower.g i - 1) < tower.n i := hDegrees
    omega
  have hEnc := scaledEncoder_injective iso G Cout α hInj hStrict
  exact ⟨hZeros, hEnc, scaledConcatenatedCode_finrank iso G Cout α hEnc⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``lowerTailMultiplierFailureFraction, ``lowerTailMultiplierFailure_condition_nonzero_le,
      ``lowerTailMultiplierFailure_le,
      ``lowerTail_momentOrder_range, ``agTower_eventually_lowerTail_multiplier_codes,
      ``agTower_lowerTailMultiplierFailure_exponent_forall, ``agTower_lowerTailMultiplierFailure_exponent,
      ``lowRate_lowerTail_tower] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
