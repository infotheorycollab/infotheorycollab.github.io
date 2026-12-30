import InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensusSupport.CitedInputs
import InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensusSupport.Toolkit
import InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensusSupport.WeightedDuality
import InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensusSupport.SmallGraphs
import InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensusSupport.AlgebraicTheta
import InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensusSupport.PentagonCubeBarrier
import InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensusSupport.TwoWheelFourier
import InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensusSupport.Q12CubeColoring

/-!
# Lean 4 Proofs for `paper/zero-error-side-info-pentagon-census`

Kernel-checked proofs of every analytical theorem, proposition, lemma, and corollary in
"Witsenhausen's Zero-Error Source Coding Rate on Small Graphs: A Seven-Vertex Core Census,
Algebraic Theta Values, and Strict Pentagon-Cube Separation", stated against the repository's
frozen definitions (`strongPower`, `indepNumber`, `shannonCapacity`, `witsenhausenRate`,
`lovaszTheta`, `cycleGraph`, `ProbDist`, `shannonEntropy`, `log2`).

## Paper-to-Lean Map
- **Lemma 1 (`lem:toolkit`):** `lemma1a_hom_mono`, `lemma1b_cohom_mono`, `lemma1c_theta_and_join`,
  `lemma1d_fractional_power`
- **Proposition 1 (`prop:duality`):** `proposition1_weighted_duality`, `proposition1_finite_cover`
- **Theorem 1(b)–(c) (`thm:census`):** `theorem1b_exact_rates_and_no_W5_hom`, `theorem1c_hom_transfer`
  (Theorem 1(a)'s 1,252-graph enumeration is certified by `code/verify_pentagon_census.py`.)
- **Theorem 2 (`thm:algebraic-theta`):** `theorem2a_shannon_capacities`, `theorem2b_cubic_theta_Q9_Q10_Q14`,
  `theorem2c_cubic_theta_Q12`, `theorem2d_length3_coloring_barrier`
- **Theorem 3 (`thm:two-wheel`):** `theorem3_two_wheel_criterion`, `theorem3_Q9_Q10_Q12_Q14`
- **Corollary 1 (`cor:q9-strict`):** `corollary1_pentagon_tilt`
- **Theorem 4 (`thm:q12-cube`):** `theorem4_Q12_cube_fractional_coloring`

## Cited External Literature Inputs
Only two genuinely cited external published theorems are packaged in `CitedInputs.lean`
(with proved non-vacuity witnesses `lovaszOrProduct_unit` and `martonSimonyiInput_unit`):
1. `LovaszOrProduct` (Lovász 1979, Thm. 7) — used solely in `lemma1c_theta_and_join` for general `G`.
2. `MartonSimonyiInput` (Marton 1993; Simonyi 2003, Lemmas 1–3; Vrana 2021, Prop. 4.1) — used in
   `proposition1_weighted_duality`, `theorem3_two_wheel_criterion`, and `corollary1_pentagon_tilt`.
All of Theorems 1(b)–(c), 2(a)–(d), 4, and Lemma 1(a),(b),(c-join),(d) are proved unconditionally.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

namespace InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus

/-! ## Lemma 1 (`lem:toolkit`) -/

/-- **Lemma 1(a):** Homomorphism monotonicity of `χ_∞` and `ϑ(·ᶜ)`, and invariance under
homomorphic equivalence. -/
theorem lemma1a_hom_mono {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    chiInf G ≤ chiInf H ∧ lovaszTheta Gᶜ ≤ lovaszTheta Hᶜ :=
  ⟨chiInf_mono_hom f, lovaszTheta_compl_mono_hom f⟩

/-- **Lemma 1(b):** Cohomomorphism monotonicity of `α(G^{⊠ k})` and `Θ(G)`. -/
theorem lemma1b_cohom_mono {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (g : Gᶜ →g Hᶜ) :
    (∀ k : ℕ, indepNumber (strongPower G k) ≤ indepNumber (strongPower H k)) ∧
    shannonCapacity G ≤ shannonCapacity H :=
  ⟨indepNumber_strongPower_mono_cohom g, shannonCapacity_mono_cohom g⟩

/-- **Lemma 1(c):** `ϑ(Gᶜ) ≤ χ_∞(G)` (from `LovaszOrProduct`) and join subadditivity
`χ_∞(G ∨ H) ≤ χ_∞(G) + χ_∞(H)` (unconditional). -/
theorem lemma1c_theta_and_join {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (hLov : LovaszOrProduct V) (G : SimpleGraph V) (H : SimpleGraph W) :
    lovaszTheta Gᶜ ≤ chiInf G ∧ chiInf (graphJoin G H) ≤ chiInf G + chiInf H :=
  ⟨lovaszTheta_compl_le_chiInf hLov G, chiInf_join_le G H⟩

/-- **Lemma 1(d):** For every `m ≥ 1`, `χ_∞(G) ≤ χ_f(G^{⊠ m})^{1/m}`. -/
theorem lemma1d_fractional_power {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {m : ℕ} (hm : 0 < m) :
    chiInf G ≤ fractionalChromatic (strongPower G m) ^ ((1 : ℝ) / (m : ℝ)) :=
  chiInf_le_fractionalChromatic_rpow G hm

/-! ## Proposition 1 (`prop:duality`) -/

/-- **Proposition 1:** Weighted-capacity duality `χ_∞(G) = sup_{p ∈ Δ(V)} 1 / Θ_G(p)`. -/
theorem proposition1_weighted_duality {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (hMS : MartonSimonyiInput V) (G : SimpleGraph V) :
    chiInf G = sSup { r : ℝ | ∃ p : ProbDist V, r = 1 / weightedCapacity G p } :=
  chiInf_eq_weightedCapacity_dual hMS G

/-- **Proposition 1, finite-block corollary:** uniform finite-power weighted lower bound
`max_{1 ≤ j ≤ m} A_j(G, p)^{1/j} ≥ ρ > 0` implies `χ_∞(G) ≤ 1 / ρ`. -/
theorem proposition1_finite_cover {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (hMS : MartonSimonyiInput V) (G : SimpleGraph V) {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hcov : ∀ p : ProbDist V, ∃ j ∈ Finset.Icc 1 m, ρ ^ j ≤ weightedIndepNumber G j p) :
    chiInf G ≤ 1 / ρ :=
  chiInf_le_inv_of_weighted_cover hMS G hρ hcov

/-! ## Theorem 1(b)–(c) (`thm:census`) -/

/-- **Theorem 1(b):** Exact evaluations `χ_∞(G) = ϑ(Gᶜ)` on all 12 settled cores (`K_1..K_7`,
`C_5`, `W_5`, `Q_11`, `Q_13`, `C_5 ∨ K_2`), and `IsEmpty (W5 →g Q)` for `Q ∈ {Q11, Q13}`
(and in fact all six `Q9..Q14`). Unconditional. -/
theorem theorem1b_exact_rates_and_no_W5_hom :
    (∀ m : ℕ, 0 < m → chiInf (⊤ : SimpleGraph (Fin m)) = (m : ℝ) ∧
      lovaszTheta (⊤ : SimpleGraph (Fin m))ᶜ = (m : ℝ)) ∧
    (chiInf (cycleGraph 5) = Real.sqrt 5 ∧ lovaszTheta (cycleGraph 5)ᶜ = Real.sqrt 5) ∧
    (chiInf W5 = 1 + Real.sqrt 5 ∧ lovaszTheta W5ᶜ = 1 + Real.sqrt 5) ∧
    (chiInf Q11 = 1 + Real.sqrt 5 ∧ lovaszTheta Q11ᶜ = 1 + Real.sqrt 5) ∧
    (chiInf Q13 = 1 + Real.sqrt 5 ∧ lovaszTheta Q13ᶜ = 1 + Real.sqrt 5) ∧
    (chiInf C5JoinK2 = 2 + Real.sqrt 5 ∧ lovaszTheta C5JoinK2ᶜ = 2 + Real.sqrt 5) ∧
    IsEmpty (W5 →g Q11) ∧ IsEmpty (W5 →g Q13) :=
  ⟨chiInf_and_theta_complete, chiInf_and_theta_cycle5, chiInf_and_theta_W5,
    chiInf_and_theta_Q11, chiInf_and_theta_Q13, chiInf_and_theta_C5JoinK2,
    no_hom_W5_to_Q11, no_hom_W5_to_Q13⟩

/-- **Theorem 1(c):** Homomorphic-equivalence transfer of `χ_∞ = ϑ(·ᶜ)`. -/
theorem theorem1c_hom_transfer {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (g : H →g G) (hH : chiInf H = lovaszTheta Hᶜ) :
    chiInf G = lovaszTheta Gᶜ :=
  chiInf_eq_theta_of_hom_equiv_settled f g hH

/-! ## Theorem 2 (`thm:algebraic-theta`) -/

/-- **Theorem 2(a):** Exact Shannon capacities `Θ(Q9) = Θ(Q10) = Θ(Q14) = √5` and `Θ(Q12) = 3`. -/
theorem theorem2a_shannon_capacities :
    shannonCapacity Q9 = Real.sqrt 5 ∧
    shannonCapacity Q10 = Real.sqrt 5 ∧
    shannonCapacity Q14 = Real.sqrt 5 ∧
    shannonCapacity Q12 = 3 :=
  shannonCapacity_Q9_Q10_Q14_Q12

/-- **Theorem 2(b):** Spanning-subgraph chain `Q9 ⊂neq Q10 ⊂neq Q14`, exact cubic Lovász theta
`ϑ(Q9ᶜ) = ϑ(Q10ᶜ) = ϑ(Q14ᶜ) = t_*` (unique root of `t³ - 5t² - 8t + 44` in `(3, 4)`), bracket
`(3.19655759, 3.19655760)`, and `7 / √5 < 3.13050 < t_* < 1 + √5`. -/
theorem theorem2b_cubic_theta_Q9_Q10_Q14 :
    Function.Bijective phi9_10_fun ∧
    Function.Bijective phi10_14_fun ∧
    lovaszTheta Q9ᶜ = tStar ∧ lovaszTheta Q10ᶜ = tStar ∧ lovaszTheta Q14ᶜ = tStar ∧
    P1 tStar = 0 ∧ (3.19655759 : ℝ) < tStar ∧ tStar < 3.19655760 ∧
    7 / Real.sqrt 5 < (3.13050 : ℝ) ∧ (3.13050 : ℝ) < tStar ∧ tStar < 1 + Real.sqrt 5 :=
  ⟨phi9_10_bijective, phi10_14_bijective,
    lovaszTheta_compl_Q9_Q10_Q14.1, lovaszTheta_compl_Q9_Q10_Q14.2.1,
    lovaszTheta_compl_Q9_Q10_Q14.2.2, P1_tStar, tStar_bracket.1, tStar_bracket.2,
    seven_div_sqrt5_lt_tStar.1, seven_div_sqrt5_lt_tStar.2, tStar_lt_one_add_sqrt5⟩

/-- **Theorem 2(c):** Exact cubic Lovász theta `ϑ(Q12ᶜ) = 4 cos(2π/9)` (unique root of
`t³ - 12t + 8` in `(3, 4)`) and bracket `(3.06417777, 3.06417778)`. -/
theorem theorem2c_cubic_theta_Q12 :
    lovaszTheta Q12ᶜ = 4 * Real.cos (2 * Real.pi / 9) ∧
    P2 (4 * Real.cos (2 * Real.pi / 9)) = 0 ∧
    (3.06417777 : ℝ) < 4 * Real.cos (2 * Real.pi / 9) ∧
    4 * Real.cos (2 * Real.pi / 9) < 3.06417778 :=
  ⟨lovaszTheta_compl_Q12, four_cos_two_pi_div_nine_spec.1,
    four_cos_two_pi_div_nine_spec.2.1, four_cos_two_pi_div_nine_spec.2.2.1⟩

/-- **Theorem 2(d):** Exact cube independence number `α(C₅^{⊠ 3}) = α(Q^{⊠ 3}) = 10` and
length-`≤ 3` ordinary coloring barriers (`χ(Q^{⊠ 2}) ≥ 11`, `χ(Q^{⊠ 3}) ≥ 35`) for
`Q ∈ {Q9, Q10, Q14}`. -/
theorem theorem2d_length3_coloring_barrier {Q : SimpleGraph (Fin 7)}
    (hQ : Q = Q9 ∨ Q = Q10 ∨ Q = Q14) :
    indepNumber (strongPower (cycleGraph 5) 3) = 10 ∧
    indepNumber (strongPower Q 3) = 10 ∧
    (∀ (m : ℕ) (c : (Fin 2 → Fin 7) → Fin m),
      (∀ x y, (strongPower Q 2).Adj x y → c x ≠ c y) → 11 ≤ m) ∧
    1 + Real.sqrt 5 < Real.sqrt 11 ∧
    (∀ (m : ℕ) (c : (Fin 3 → Fin 7) → Fin m),
      (∀ x y, (strongPower Q 3).Adj x y → c x ≠ c y) → 35 ≤ m) ∧
    1 + Real.sqrt 5 < (35 : ℝ) ^ ((1 : ℝ) / 3) := by
  have hαQ : indepNumber (strongPower Q 3) = 10 := by
    rcases hQ with rfl | rfl | rfl
    · exact indepNumber_Q9_Q10_Q14_cube.1
    · exact indepNumber_Q9_Q10_Q14_cube.2.1
    · exact indepNumber_Q9_Q10_Q14_cube.2.2
  have hb := coloring_barrier_Q9_Q10_Q14 hQ
  exact ⟨indepNumber_C5_cube, hαQ, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩

/-! ## Theorem 3 (`thm:two-wheel`) & Corollary 1 (`cor:q9-strict`) -/

/-- **Theorem 3 (General Criterion):** Two-wheel-map Fourier-stability criterion yielding
`χ_∞(G) ≤ ((1 + √5)⁻¹ + 10⁻⁷)⁻¹ < 3.2360670 < 1 + √5`. -/
theorem theorem3_two_wheel_criterion {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (hMS : MartonSimonyiInput V) (G : SimpleGraph V)
    (emb : ZMod 5 → V) (hemb_inj : Function.Injective emb)
    (hemb_adj : ∀ i j : ZMod 5, G.Adj (emb i) (emb j) ↔ (cycleGraph 5).Adj i j)
    (f h : G →g W5)
    (hf_rim : ∀ i : ZMod 5, f (emb i) = ⟨i.val, by have := ZMod.val_lt i; omega⟩)
    (hf_out : ∀ v : V, (∀ i : ZMod 5, v ≠ emb i) → f v = 5)
    (i₀ j₀ : ZMod 5) (hij₀_ne : i₀ ≠ j₀) (hij₀_nadj : ¬ (cycleGraph 5).Adj i₀ j₀)
    (hh_apex : ∀ v : V, h v = 5 ↔ v = emb i₀ ∨ v = emb j₀) :
    chiInf G ≤ 1 / ((1 / (1 + Real.sqrt 5)) + 1 / 10000000) ∧
    1 / ((1 / (1 + Real.sqrt 5)) + 1 / 10000000) < (3.2360670 : ℝ) ∧
    (3.2360670 : ℝ) < 1 + Real.sqrt 5 :=
  two_wheel_map_bound hMS G emb hemb_inj hemb_adj f h hf_rim hf_out i₀ j₀ hij₀_ne hij₀_nadj hh_apex

/-- **Theorem 3 (Instantiations):** Strict separation `χ_∞(Q) < 3.2360670 < 1 + √5` on
`Q9, Q10, Q12, Q14`. -/
theorem theorem3_Q9_Q10_Q12_Q14 (hMS : MartonSimonyiInput (Fin 7)) :
    (chiInf Q9 ≤ 1 / ((1 / (1 + Real.sqrt 5)) + 1 / 10000000) ∧
     chiInf Q10 ≤ 1 / ((1 / (1 + Real.sqrt 5)) + 1 / 10000000) ∧
     chiInf Q12 ≤ 1 / ((1 / (1 + Real.sqrt 5)) + 1 / 10000000) ∧
     chiInf Q14 ≤ 1 / ((1 / (1 + Real.sqrt 5)) + 1 / 10000000)) ∧
    1 / ((1 / (1 + Real.sqrt 5)) + 1 / 10000000) < (3.2360670 : ℝ) ∧
    (3.2360670 : ℝ) < 1 + Real.sqrt 5 :=
  chiInf_Q9_Q10_Q12_Q14_strict_sep hMS

/-- **Corollary 1:** Strict upper bound on non-uniform pentagon tilt:
`H(P) + P(0) + P(2) - C(C₅, P) ≤ log₂(((1 + √5)⁻¹ + 10⁻⁷)⁻¹) < log₂(1 + √5)`. -/
theorem corollary1_pentagon_tilt (hMS7 : MartonSimonyiInput (Fin 7))
    (hMS5 : MartonSimonyiInput (ZMod 5)) (P : ProbDist (ZMod 5)) :
    shannonEntropy P + P.pmf 0 + P.pmf 2 - hMS5.probCap (cycleGraph 5) P ≤
      log2 (1 / ((1 / (1 + Real.sqrt 5)) + 1 / 10000000)) ∧
    log2 (1 / ((1 / (1 + Real.sqrt 5)) + 1 / 10000000)) < log2 (1 + Real.sqrt 5) :=
  corollary_q9_strict hMS7 hMS5 P

/-! ## Theorem 4 (`thm:q12-cube`) -/

/-- **Theorem 4:** Symmetry-reduced fractional coloring of `Q₁₂^{⊠ 3}` of weight `2385/74`,
yielding `χ_∞(Q₁₂) ≤ (2385/74)^{1/3} < 3.1824` and bit saving `> 0.024` relative to `log₂(1+√5)`. -/
theorem theorem4_Q12_cube_fractional_coloring :
    fractionalChromatic (strongPower Q12 3) ≤ (2385 : ℝ) / 74 ∧
    chiInf Q12 ≤ ((2385 : ℝ) / 74) ^ ((1 : ℝ) / 3) ∧
    ((2385 : ℝ) / 74) ^ ((1 : ℝ) / 3) < 3.1824 ∧
    (0.024 : ℝ) < log2 (1 + Real.sqrt 5) - (1 / 3 : ℝ) * log2 (2385 / 74) :=
  ⟨fractionalChromatic_Q12_cube_le, chiInf_Q12_cube_bound.1,
    chiInf_Q12_cube_bound.2.1, chiInf_Q12_cube_bound.2.2⟩

end InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus

/-! ## Standard-Axiom Guard -/

open Lean in
run_cmd do
  for result in #[
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.lovaszOrProduct_unit,
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.martonSimonyiInput_unit,
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.lemma1a_hom_mono,
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.lemma1b_cohom_mono,
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.lemma1c_theta_and_join,
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.lemma1d_fractional_power,
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.proposition1_weighted_duality,
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.proposition1_finite_cover,
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.theorem1b_exact_rates_and_no_W5_hom,
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.theorem1c_hom_transfer,
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.theorem2a_shannon_capacities,
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.theorem2b_cubic_theta_Q9_Q10_Q14,
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.theorem2c_cubic_theta_Q12,
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.theorem2d_length3_coloring_barrier,
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.theorem3_two_wheel_criterion,
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.theorem3_Q9_Q10_Q12_Q14,
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.corollary1_pentagon_tilt,
      ``InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus.theorem4_Q12_cube_fractional_coloring] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
