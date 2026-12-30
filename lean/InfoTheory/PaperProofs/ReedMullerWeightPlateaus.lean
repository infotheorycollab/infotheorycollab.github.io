import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ExitFamily
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ExitInfluence
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.SpectrumUpper
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.RmCumulative
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.RmExactLimit
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ConstantRateNormalExponents
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.PhaseDropTheorem

/-! Top-level guarded entry for the Reed–Muller weight-plateaus manuscript,
exporting exact Lean 4 theorems corresponding to Lemma 1 and Theorems 1–6. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set
open scoped Asymptotics Topology BigOperators
open CssStabilizerGvBarriers ReedMullerGeneralDmc
open InfoTheory.Problems.ReedMullerCapacityGeneralDmc

/-- Lemma 1 (Polynomial BEC Decay for Doubly Transitive Codes):
Every sequence of doubly transitive binary linear codes with diverging blocklengths
and limiting rate `R ∈ (0, 1)` satisfies `P_b^{(m)}(λ) ≤ N_m^{-δ}` eventually for every
fixed `λ ∈ (0, 1 - R)`, derived from the EXIT area theorem, Russo's formula, and
Talagrand's variance inequality. -/
theorem polynomial_bec_decay (hArea : ExitAreaTheorem)
    (hRusso : ErasureRussoFormula) (hTalagrand : ErasureTalagrandBound) :
    PublishedErasureDecay :=
  erasure_decay_of_symmetric_influence hArea
    (symmetricErasureInfluence_of_russo_talagrand hRusso hTalagrand)

/-- Theorem 1 (Doubly Transitive List-Size and Spectrum Upper Bounds):
Sublinear-to-linear Hamming-ball list-size exponent upper bound `b(R)` up to
`log₂(N_m / w_m) = o(log₂ N_m)`, full-range partition function limit on `(0, 1]`,
and uniform weight-spectrum and list-size upper bounds with a single vanishing `ε_m → 0`. -/
theorem doubly_transitive_list_and_spectrum (hQ2 : Q2ErasureBound)
    (hPublished : PublishedErasureDecay)
    {N : ℕ → ℕ} {C : ∀ m, BitSubspace (N m)} {R : ℝ}
    (hR : R ∈ Ioo 0 1) (hN : Tendsto N atTop atTop)
    (hRate : Tendsto (fun m => codeRate (C m)) atTop (𝓝 R))
    (hDT : ∀ m, DoublyTransitive (C m)) :
    (∀ w : ℕ → ℕ, (∀ m, 0 < w m) → (∀ m, w m ≤ N m) →
      ((fun m => binaryLog ((N m : ℝ) / w m)) =o[atTop] (fun m => binaryLog (N m))) →
      limsup (fun m => sublinearListExponent (C m) (w m)) atTop ≤ lowerSpectrumSlope R) ∧
    (∀ z ∈ Ioc (0 : ℝ) 1, Tendsto (fun m => normalizedLogPartition (C m) z) atTop
      (𝓝 (limitingFreeEnergy R z))) ∧
    (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ m,
      (∀ j ≤ N m, (weightCount (C m) j : ℝ) ≤
        (2 : ℝ) ^ ((N m : ℝ) * (spectrumProfile R ((j : ℝ) / N m) + ε m))) ∧
      (∀ x ∈ Ioc (0 : ℝ) (1 / 2), (maximalListCount (C m) ⌊x * N m⌋₊ : ℝ) ≤
        (2 : ℝ) ^ ((N m : ℝ) * (spectrumProfile R x + ε m)))) := by
  refine ⟨fun _ hw hwN hsmall => doubly_transitive_sublinear_lists
      hQ2 hPublished hR hN hRate hDT hw hwN hsmall,
    (doubly_transitive_partition_bounds hQ2 hPublished hR hN hRate hDT).1,
    ?_⟩
  obtain ⟨ε, hε, hb⟩ := doubly_transitive_uniform_spectrum
    hQ2 hPublished hR hN hRate hDT
  exact ⟨ε, hε, fun m => ⟨(hb m).1, fun x hx => (hb m).2 x (Ioc_subset_Icc_self hx)⟩⟩

private theorem eventual_order_le_dim_of_rate_lt_one {r : ℕ → ℕ} {R : ℝ} (hR : R < 1)
    (hRate : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R)) :
    ∀ᶠ m in atTop, r m ≤ m := by
  filter_upwards [hRate.eventually (eventually_lt_nhds hR)] with m hm
  by_contra! hgt
  have h1 : binomialRate m (r m) = 1 := by
    unfold binomialRate
    have hsum : (∑ i ∈ Finset.range (r m + 1), (m.choose i : ℝ)) = (2 : ℝ) ^ m := by
      have hnat : ∑ i ∈ Finset.range (r m + 1), m.choose i = 2 ^ m := by
        rw [← Nat.sum_range_choose m]
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
        rw [Finset.mem_range] at hi
        exact Nat.choose_eq_zero_of_lt (by omega)
      exact_mod_cast hnat
    rw [hsum, div_self (by positivity)]
  linarith

/-- Theorem 2 (Exact Constant-Rate and Shrinking-Weight Exponents for `RM(r_m, m)`):
All four parts:
1. Full-range cumulative and list-size exponents `F_R(x)` for every `x ∈ (0, 1/2]`.
2. Ax–McEliece divisibility `D_m ∣ |c|` for every codeword and exact individual weight
   exponent `F_R(x)` whenever `w_m / 2^m → x ∈ (0, 1)` and `D_m ∣ w_m` eventually.
3. Unified linear regime `b(R)` for `1 ≤ w_m ≤ a(R) 2^m` with `log₂(2^m / w_m) = o(√m)`.
4. Critical `√m` scaling bracket `[b(R_c), b(R)]` for `log₂(2^m / w_m) / √m → c ∈ (0, ∞)`. -/
theorem reedMuller_constant_rate_exponents (hQ2 : Q2ErasureBound)
    (hPublished : PublishedErasureDecay)
    {r : ℕ → ℕ} {R : ℝ} (hR : R ∈ Ioo 0 1)
    (hRate : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R)) :
    (∀ x ∈ Ioc (0 : ℝ) (1 / 2),
      Tendsto (fun m => binaryLog (rmLowWeightCount m (r m) ⌊x * (2 : ℝ) ^ m⌋₊) / (2 : ℝ) ^ m)
        atTop (𝓝 (spectrumProfile R x)) ∧
      Tendsto (fun m => binaryLog (maximalListCount (indexedReedMuller m (r m))
        ⌊x * (2 : ℝ) ^ m⌋₊) / (2 : ℝ) ^ m) atTop (𝓝 (spectrumProfile R x))) ∧
    ((∀ m, ∀ c ∈ reedMullerCode m (r m), reedMullerLatticeStep m (r m) ∣ rmWordWeight c) ∧
     (∀ w : ℕ → ℕ, ∀ x ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun m => (w m : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 x) →
      (∀ᶠ m in atTop, reedMullerLatticeStep m (r m) ∣ w m) →
      Tendsto (fun m => binaryLog (weightCount (indexedReedMuller m (r m)) (w m)) / (2 : ℝ) ^ m)
        atTop (𝓝 (spectrumProfile R x)))) ∧
    (∀ w : ℕ → ℕ, (∀ m, 0 < w m) →
      (∀ᶠ m in atTop, (w m : ℝ) ≤ contactWeight R * (2 : ℝ) ^ m) →
      ((fun m => binaryLog ((2 : ℝ) ^ m / w m)) =o[atTop] (fun m => Real.sqrt (m : ℝ))) →
      Tendsto (fun m => reedMullerCumulativeExponent m (r m) (w m)) atTop (𝓝 (lowerSpectrumSlope R)) ∧
      Tendsto (fun m => sublinearListExponent (indexedReedMuller m (r m)) (w m)) atTop
        (𝓝 (lowerSpectrumSlope R)) ∧
      ((∀ᶠ m in atTop, reedMullerLatticeStep m (r m) ∣ w m) →
        Tendsto (fun m => reedMullerExactExponent m (r m) (w m)) atTop (𝓝 (lowerSpectrumSlope R)))) ∧
    (∀ w : ℕ → ℕ, ∀ c : ℝ, (∀ m, 0 < w m) → 0 < c →
      Tendsto (fun m => binaryLog ((2 : ℝ) ^ m / w m) / Real.sqrt (m : ℝ)) atTop (𝓝 c) →
      let Rc := criticalShiftedRate R c
      let I := Icc (lowerSpectrumSlope Rc) (lowerSpectrumSlope R)
      Rc ∈ Ioo 0 R ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ x,
        Tendsto (fun i => reedMullerCumulativeExponent (φ i) (r (φ i)) (w (φ i))) atTop (𝓝 x) → x ∈ I) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ x,
        Tendsto (fun i => sublinearListExponent (indexedReedMuller (φ i) (r (φ i))) (w (φ i)))
          atTop (𝓝 x) → x ∈ I) ∧
      ((∀ᶠ m in atTop, reedMullerLatticeStep m (r m) ∣ w m) →
        ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x,
          Tendsto (fun i => reedMullerExactExponent (φ i) (r (φ i)) (w (φ i))) atTop (𝓝 x) → x ∈ I)) := by
  have hr : ∀ᶠ m in atTop, r m ≤ m := eventual_order_le_dim_of_rate_lt_one hR.2 hRate
  exact ⟨fun x hx => reedMuller_full_cumulative_and_list_limit hQ2 hPublished hR hRate hx,
    ⟨fun m _ hc => reedMuller_weight_divisible hc,
     fun w x hx hw hD => reedMuller_exact_shell_limit hQ2 hPublished hR hx hRate hw hD⟩,
    fun w hw hwCap hscale => reedMuller_unified_linear_regime hQ2 hPublished hR hr hRate hw hwCap hscale,
    fun w c hw hc hscale => reedMuller_critical_sqrt_regime hQ2 hPublished hR hr hRate hw hc hscale⟩

/-- Theorem 3 (Weighted-Template Characterization for Fixed Degree):
Re-exported directly from `TemplateRegularity`. -/
theorem fixed_degree_weighted_template_characterization (hReg : NonclassicalRegularity)
    {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 2))
    (t : TemplateTarget x)
    (hvalid : match t with | .cumulative => (1 : ℝ) / (2 : ℝ) ^ d ≤ x | .exact => reedMullerAttainable d x) :
    ∃ (C₀ sStar eStar : ℕ), 1 ≤ sStar ∧ sStar ≤ d ∧ 1 ≤ eStar ∧
      (∀ (j : ℕ), 1 ≤ j → j ≤ d → ∀ (H : WeightedTemplate d j),
        H.relWeight ∈ t.interval → 0 < H.effectiveCodim →
          j < sStar ∨ (j = sStar ∧ H.effectiveCodim ≤ eStar)) ∧
      (∃ H : WeightedTemplate d sStar,
        H.totalVars ≤ d * C₀ ∧ H.relWeight ∈ t.interval ∧ H.effectiveCodim = eStar) ∧
      (fun m : ℕ => Real.logb 2 (t.count m d : ℝ) - (eStar : ℝ) * (m.choose sStar : ℝ)) =O[atTop]
        (fun m : ℕ => (m : ℝ) ^ (sStar - 1)) :=
  weighted_template_characterization hReg hd hx t hvalid

/-- Theorem 4 (Complete Fixed-Degree Cumulative Leading Constants):
All three parts across `[2^{-d}, 1/2]`:
1. Medium-weight regime `2^{1-d} ≤ x < 1/2` (`d ≥ 3`): exact `e * choose(m, s) + O(m^{s-1})`,
   step-endpoint exact counts, and plateau uniformity.
2. Low-weight regime `2^{-d} ≤ x < 2^{1-d}` (`d ≥ 2`): `(d - 2 + 2e) m + O(1)` for cumulative
   and attainable exact counts.
3. Half-weight endpoint `x = 1/2` (`d ≥ 2`): `choose(m, d) + O(m^{d-1})` for exact and cumulative. -/
theorem fixed_degree_cumulative_constants (hReg : NonclassicalRegularity)
    (hKT : KasamiTokuraLowWeightEnumeration) :
    (∀ d ℓ : ℕ, 3 ≤ d → 1 ≤ ℓ → ℓ + 2 ≤ d → ∀ x : ℝ,
      (1 : ℝ) / (2 : ℝ) ^ (ℓ + 1) ≤ x → x < (1 : ℝ) / (2 : ℝ) ^ ℓ →
      let s := d - ℓ
      let e := ⌊Real.logb 2 (1 / (1 - (2 : ℝ) ^ ℓ * x))⌋₊
      2 ≤ s ∧ 1 ≤ e ∧
      (fun m : ℕ => Real.logb 2 (rmLowWeightCount m d ⌊x * (2 : ℝ) ^ m⌋₊ : ℝ) -
        (e : ℝ) * (m.choose s : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ (s - 1))) ∧
    (∀ d ℓ e : ℕ, 3 ≤ d → 1 ≤ ℓ → ℓ + 2 ≤ d → 1 ≤ e →
      let s := d - ℓ
      let x₀ := (1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ e)
      ((fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m d x₀ : ℝ) -
        (e : ℝ) * (m.choose s : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ (s - 1))) ∧
      (∀ δ : ℝ, 0 < δ → x₀ ≤ (1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ (e + 1)) - δ →
        ∃ C : ℝ, ∀ᶠ m in atTop, ∀ x ∈ Icc x₀ ((1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ (e + 1)) - δ),
          |Real.logb 2 (rmLowWeightCount m d ⌊x * (2 : ℝ) ^ m⌋₊ : ℝ) - (e : ℝ) * (m.choose s : ℝ)| ≤
            C * (m : ℝ) ^ (s - 1))) ∧
    (∀ d : ℕ, 2 ≤ d → ∀ x : ℝ,
      (1 : ℝ) / (2 : ℝ) ^ d ≤ x → x < (1 : ℝ) / (2 : ℝ) ^ (d - 1) →
      let e := ⌊Real.logb 2 (1 / (1 - (2 : ℝ) ^ (d - 1) * x))⌋₊
      1 ≤ e ∧
      ((fun m : ℕ => Real.logb 2 (rmLowWeightCount m d ⌊x * (2 : ℝ) ^ m⌋₊ : ℝ) -
        ((d - 2 + 2 * e : ℕ) : ℝ) * (m : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ))) ∧
      ((fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m d
          ((1 : ℝ) / (2 : ℝ) ^ (d - 1) * (1 - (1 : ℝ) / (2 : ℝ) ^ e)) : ℝ) -
        ((d - 2 + 2 * e : ℕ) : ℝ) * (m : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ)))) ∧
    (∀ d : ℕ, 2 ≤ d →
      ((fun m : ℕ => Real.logb 2 (Nat.card {g : reedMullerCode m d // rmWordWeight g.val = 2 ^ (m - 1)} : ℝ) -
        (m.choose d : ℝ)) =O[atTop] (fun m => (m : ℝ) ^ (d - 1))) ∧
      ((fun m : ℕ => Real.logb 2 (rmLowWeightCount m d (2 ^ (m - 1)) : ℝ) -
        (m.choose d : ℝ)) =O[atTop] (fun m => (m : ℝ) ^ (d - 1)))) :=
  ⟨fun _ _ hd hℓ1 hℓd _ hxLo hxHi => fixed_degree_cumulative_medium hReg hd hℓ1 hℓd hxLo hxHi,
   fun _ _ _ hd hℓ1 hℓd he1 => fixed_degree_cumulative_plateau_and_endpoint hReg hd hℓ1 hℓd he1,
   fun _ hd _ hxLo hxHi => fixed_degree_cumulative_low hKT hd hxLo hxHi,
   fun _ hd => halfWeight_log_count_asymptotic (by omega)⟩

/-- Theorem 5 (All-Degree Level-`(d - 1)` Exact-Weight Formula and Matching Criterion):
Part 1 (bias-doubling formula on `(0, 1/2)`), Part 2 (Kasami–Tokura matching criterion
on `(1/4, 1/2)`), and the cubic (`d = 3`) iff specialization. -/
theorem all_degree_exact_weight_bias_doubling (hReg : NonclassicalRegularity)
    (hKT : KasamiTokuraLowWeightBias) :
    (∀ d : ℕ, 3 ≤ d → ∀ x ∈ Ioo (0 : ℝ) (1 / 2), reedMullerAttainable d x →
      let β := 1 - 2 * x
      ∃ t_d : ℕ, IsGreatest {i : ℕ | (2 : ℝ) ^ i * β ∈ reedMullerBiasSet d} t_d ∧
        (fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m d x : ℝ) -
          (t_d : ℝ) * (m.choose (d - 1) : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ (d - 2))) ∧
    (∀ d : ℕ, 3 ≤ d → ∀ x ∈ Ioo (1 / 4 : ℝ) (1 / 2), reedMullerAttainable d x →
      let β := 1 - 2 * x
      let e := biasDoublingBound β
      ∃ t_d : ℕ, IsGreatest {i : ℕ | (2 : ℝ) ^ i * β ∈ reedMullerBiasSet d} t_d ∧
        t_d ≤ e ∧
        (t_d = e ↔ (2 : ℝ) ^ e * β ∈ reedMullerBiasSet d) ∧
        (((fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m d x : ℝ) -
            Real.logb 2 (rmLowWeightCount m d ⌊x * (2 : ℝ) ^ m⌋₊ : ℝ)) =O[atTop]
              (fun m : ℕ => (m : ℝ) ^ (d - 2))) ↔ t_d = e) ∧
        (1 - 2 / (2 : ℝ) ^ (d - 1) < (2 : ℝ) ^ e * β →
          (t_d = e ↔ (2 : ℝ) ^ e * β = 1 ∨
            ∃ μ ≥ 1, (2 : ℝ) ^ e * β = 1 - 2 / (2 : ℝ) ^ (d - 1) + 2 / ((2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ μ)))) ∧
    (∀ x ∈ Ioo (1 / 4 : ℝ) (1 / 2), reedMullerAttainable 3 x →
      let β := 1 - 2 * x
      let e := biasDoublingBound β
      ∃ t_3 : ℕ, IsGreatest {i : ℕ | (2 : ℝ) ^ i * β ∈ reedMullerBiasSet 3} t_3 ∧
        (((fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m 3 x : ℝ) -
            Real.logb 2 (rmLowWeightCount m 3 ⌊x * (2 : ℝ) ^ m⌋₊ : ℝ)) =O[atTop]
              (fun m : ℕ => (m : ℝ))) ↔ t_3 = e) ∧
        (t_3 = e ↔ (2 : ℝ) ^ e * β = 1 ∨
          ∃ μ ≥ 1, (2 : ℝ) ^ e * β = 1 / 2 + 1 / (2 : ℝ) ^ (μ + 1))) :=
  ⟨fun _ hd _ hx hAt => all_degree_bias_doubling_formula hReg hd hx hAt,
   fun _ hd _ hx hAt => kasamiTokura_matching_criterion hReg hKT hd hx hAt,
   fun _ hx hAt => cubic_matching_criterion hReg hKT hx hAt⟩

/-- Theorem 6 (All-Degree Exact-vs.-Cumulative Phase Drop):
Full power-of-`m` phase drop at every `d ≥ 3`, the 9-bit cubic witness `x_3 = 37/128`
with `e_* ≥ 9`, and strict drops on every plateau height `r ≥ 0`. -/
theorem all_degree_exact_vs_cumulative_phase_drop (hReg : NonclassicalRegularity)
    (hKT : KasamiTokuraLowWeightBias) :
    (∀ (d : ℕ) (hd : 3 ≤ d),
      let k_d := degreePhaseExponent d hd
      let x_d := degreePhaseWeight d hd 0
      3 ≤ k_d ∧ k_d ≤ 2 ^ (d - 1) - 1 ∧
      x_d ∈ Ioc (1 / 4 : ℝ) (1 / 4 + 1 / (2 : ℝ) ^ (d + 1)) ∧
      reedMullerAttainable d x_d ∧
      ((fun m : ℕ => Real.logb 2 (rmLowWeightCount m d ⌊x_d * (2 : ℝ) ^ m⌋₊ : ℝ) -
        (m.choose (d - 1) : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ (d - 2))) ∧
      ((fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m d x_d : ℝ)) =O[atTop]
        (fun m : ℕ => (m : ℝ) ^ (d - 2))) ∧
      (∀ r : ℕ,
        let x_dr := degreePhaseWeight d hd r
        x_dr ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧
        reedMullerAttainable d x_dr ∧
        ((fun m : ℕ => Real.logb 2 (rmLowWeightCount m d ⌊x_dr * (2 : ℝ) ^ m⌋₊ : ℝ) -
          ((r + 1 : ℕ) : ℝ) * (m.choose (d - 1) : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ (d - 2))) ∧
        ((fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m d x_dr : ℝ) -
          (r : ℝ) * (m.choose (d - 1) : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ (d - 2))))) ∧
    (degreePhaseExponent 3 (by decide) = 3 ∧
     degreePhaseWeight 3 (by decide) 0 = 37 / 128 ∧
     ((fun m : ℕ => Real.logb 2 (rmLowWeightCount m 3 ⌊(37 / 128 : ℝ) * (2 : ℝ) ^ m⌋₊ : ℝ) -
       (m.choose 2 : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ))) ∧
     (∃ eStar : ℕ, 9 ≤ eStar ∧
       (fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m 3 (37 / 128) : ℝ) -
         (eStar : ℝ) * (m : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ)))) :=
  ⟨fun _ hd => all_degree_phase_drop hReg hKT hd,
   cubic_nine_bit_phase_drop hReg hKT⟩

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Lean in
run_cmd do
  for name in #[
      ``InfoTheory.PaperProofs.ReedMullerWeightPlateaus.polynomial_bec_decay,
      ``InfoTheory.PaperProofs.ReedMullerWeightPlateaus.doubly_transitive_list_and_spectrum,
      ``InfoTheory.PaperProofs.ReedMullerWeightPlateaus.reedMuller_constant_rate_exponents,
      ``InfoTheory.PaperProofs.ReedMullerWeightPlateaus.fixed_degree_weighted_template_characterization,
      ``InfoTheory.PaperProofs.ReedMullerWeightPlateaus.fixed_degree_cumulative_constants,
      ``InfoTheory.PaperProofs.ReedMullerWeightPlateaus.all_degree_exact_weight_bias_doubling,
      ``InfoTheory.PaperProofs.ReedMullerWeightPlateaus.all_degree_exact_vs_cumulative_phase_drop] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
