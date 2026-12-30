import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.SharpGap
import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.FourWay
import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Conic

/-!
# Exact LOCC simulation of qubit-input channels

Main theorems. The objects are the actual ones: channels are Kraus families acting on matrices of
any finite size (`Chan`), protocols are finite-round LOCC trees (`Locc`), simulation is equality of
linear maps (`Simulates`), and all costs are infima over all finite-dimensional resources.

* `effect_set`, `tail_effect`: the two lemmas on the effect set `C(N)`;
* `one_shot_criterion`, `one_shot_closure`, `one_shot_pure`, `one_shot_mixed`: exact simulation;
* `conic_formula`, `ppt_relaxation`, `ppt_exact`: separable-cone and semidefinite formulas;
* `universal_chain`, `universal_gap`, `universal_jump`, `sharp_sup`, `sharp_sequence`: overhead;
* `heralded_additive`, `heralded_cost`, `heralded_choi`, `heralded_choi_strict`,
  `heralded_choi_example`: heralded channels;
* `heralded_rank`, `four_way`, `erasure_half`: separation of the costs.
-/

open scoped BigOperators Matrix ComplexOrder Kronecker Topology
open Filter

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

open InfoTheory

section qubit
variable {D : Type} [Fintype D] [DecidableEq D]

/-- **Lemma 1.** The effect set is compact and convex, contains `I/2`, and all its elements are
realized by framed Kraus representations of one common finite length. -/
theorem effect_set (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    IsCompact (effSet N) ∧ Convex ℝ (effSet N) ∧
      (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ effSet N ∧
      ∀ Y ∈ effSet N, ∃ w : Fin (len D) → Dat D, (∀ i, Ortho (w i)) ∧
        SameFam N.K (fun i => op (w i)) ∧ Y = ∑ i, out (w i).2.2.2 :=
  ⟨effSet_isCompact N, effSet_convex N, half_mem_effSet hD N, fun _ h => effSet_bounded_length h⟩

/-- **Lemma 2.** The channel tail lies in `[0, 1/2]` and is the least `s` with `s I ∈ C(N)`. -/
theorem tail_effect (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    0 ≤ chanTail N ∧ chanTail N ≤ 1 / 2 ∧
      IsLeast {s : ℝ | ((s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ effSet N} (chanTail N) :=
  ⟨chanTail_nonneg N, chanTail_le_half hD N, chanTail_isLeast hD N⟩

/-- **Theorem 1, part 1.** For a pure resource the following are equivalent: one-way LOCC
simulation, LOCC simulation, separate convertibility into the output of each pure input, and the
spectral condition `λ_max ≤ 1 - t(N)`. -/
theorem one_shot_criterion {A₀ B₀ : Type} [Fintype A₀] [DecidableEq A₀] [Fintype B₀]
    [DecidableEq B₀] (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) (Φ : Matrix A₀ B₀ ℂ)
    (hΦ : hs Φ = 1) : List.TFAE
      [∃ P : Locc Unit D (Fin 2 × A₀) B₀, P.OneWay ∧ Simulates P (proj Φ) N,
       ∃ P : Locc Unit D (Fin 2 × A₀) B₀, Simulates P (proj Φ) N,
       ∀ X : Matrix (Fin 2) (Fin 2) ℂ, hs X = 1 →
         ∃ Q : Locc (Fin 2) D A₀ B₀, Q.app (proj Φ) = N.ext (proj X),
       lamMax Φ ≤ 1 - chanTail N] := one_shot_tfae hD N Φ hΦ

/-- **Theorem 1, part 1, closure.** Exact simulation of a sequence of channels converging to `N`
already forces the condition for `N`. -/
theorem one_shot_closure {A₀ B₀ : Type} [Fintype A₀] [DecidableEq A₀] [Fintype B₀]
    [DecidableEq B₀] (hD : 2 ≤ Fintype.card D) (Φ : Matrix A₀ B₀ ℂ) (hΦ : hs Φ = 1)
    {N : ℕ → Chan (Fin 2) D} {M : Chan (Fin 2) D} (h : Tendsto N atTop (𝓝 M))
    (hsim : ∀ k, ∃ P : Locc Unit D (Fin 2 × A₀) B₀, Simulates P (proj Φ) (N k)) :
    lamMax Φ ≤ 1 - chanTail M := closure_criterion hD Φ hΦ h hsim

/-- **Theorem 1, part 2.** The pure cost, its optimal two-qubit resource, and the zero case. -/
theorem one_shot_pure (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    (∃ P : Locc Unit D (Fin 2 × Fin 2) (Fin 2), P.OneWay ∧
      Simulates P (proj (stdRes (chanTail N))) N) ∧
    pureCost N = binaryEntropy (chanTail N) ∧ (chanTail N = 0 ↔ EntBreaking N) :=
  ⟨stdRes_simulates hD N, pureCost_eq hD N, chanTail_eq_zero_iff hD N⟩

/-- **Theorem 1, part 3.** The tail is continuous; the mixed cost is the lower convex envelope of
the pure cost, with the minimum attained, and it is lower semicontinuous. -/
theorem one_shot_mixed (hD : 2 ≤ Fintype.card D) :
    Continuous (chanTail : Chan (Fin 2) D → ℝ) ∧
    (∀ N : Chan (Fin 2) D, IsLeast {r : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ)
      (C : Fin m → Chan (Fin 2) D), IsMix N p C ∧ r = ∑ k, p k * binaryEntropy (chanTail (C k))}
      (mixedCost N)) ∧
    LowerSemicontinuous (mixedCost : Chan (Fin 2) D → ℝ) := by
  refine ⟨continuous_chanTail hD, fun N => ⟨?_, ?_⟩, mixedCost_lsc hD⟩
  · obtain ⟨m, p, C, h, h1⟩ := mixedCost_attained hD N
    exact ⟨m, p, C, h, by rw [h1]; simp only [pureCost_eq hD]⟩
  · rintro r ⟨m, p, C, h, rfl⟩
    rw [mixedCost_eq hD]; exact envelope_le hD h

end qubit

section heralded
variable {d : ℕ} {D₀ D₁ κ : Type} [Fintype D₀] [DecidableEq D₀] [Fintype D₁] [DecidableEq D₁]
  [Fintype κ] {K₀ : Matrix D₀ (Fin d) ℂ} {V : Matrix (Fin d) (Fin d) ℂ} {g : Fin d → ℝ}
  {b : κ → D₁ → ℂ} {a : κ → Fin d → ℂ}

/-- **Theorem 4, part 1.** Strong additivity of `E_F` for heralded channels. -/
theorem heralded_additive (hd : 2 ≤ d) (hg : SingVals K₀ V g) (hg1 : ∀ i, g i ≤ 1)
    (h : ∑ i, (herK K₀ b a i)ᴴ * herK K₀ b a i = 1) {A' B' : Type} [Fintype A'] [DecidableEq A']
    [Nonempty A'] [Fintype B'] [DecidableEq B'] (M : Chan A' B') :
    chanEF ((her K₀ b a h).tensor M) = chanEF (her K₀ b a h) + chanEF M := by
  obtain ⟨E, ⟨⟨-, hE⟩, -⟩, -⟩ := exists_root hd hg.pos hg1
  exact her_tensor (by omega) hg M hE

/-- **Theorem 4, part 2.** `E_F = E_C = E*`, the unique positive root of
`∑ 2^(-E/g_i) = 1`, which is at most `log₂ d`, and an optimal pure input. -/
theorem heralded_cost (hd : 2 ≤ d) (hg : SingVals K₀ V g) (hg1 : ∀ i, g i ≤ 1)
    (h : ∑ i, (herK K₀ b a i)ᴴ * herK K₀ b a i = 1) :
    ∃ E : ℝ, 0 < E ∧ E ≤ log2 d ∧ ∑ i, (2 : ℝ) ^ (-(E / g i)) = 1 ∧
      (∀ E' : ℝ, ∑ i, (2 : ℝ) ^ (-(E' / g i)) = 1 → E' = E) ∧
      chanEF (her K₀ b a h) = E ∧ entCost (her K₀ b a h) = E ∧
      hs (optX V g E) = 1 ∧ EF ((her K₀ b a h).ext (proj (optX V g E))) = E := by
  obtain ⟨E, ⟨⟨h0, hE⟩, hle⟩, -⟩ := exists_root hd hg.pos hg1
  have hd0 : 0 < d := by omega
  obtain ⟨h1, h2⟩ := optX_attains hd0 hg hE
  refine ⟨E, h0, hle, ?_, fun E' hE' => ?_, her_EF_eq hd0 hg hE, her_entCost hd0 hg hE, h1, ?_⟩
  · simpa only [kw_eq_rpow] using hE
  · exact root_unique hg.pos (by simpa only [kw_eq_rpow] using hE') hE
  · rw [her_EF h1, h2]

/-- **Theorem 4, part 3.** The Choi value, and when it equals the cost. With
`z_i = g_i / ∑ g_j`, equality holds iff `-z_i log₂ z_i` does not depend on `i`. -/
theorem heralded_choi (hd : 2 ≤ d) (hg : SingVals K₀ V g) (hg1 : ∀ i, g i ≤ 1)
    (h : ∑ i, (herK K₀ b a i)ᴴ * herK K₀ b a i = 1) :
    EF ((her K₀ b a h).ext (proj (maxEnt (Fin d)))) =
        (∑ i, g i) / d * ∑ i, negPLogP (g i / ∑ j, g j) ∧
      EF ((her K₀ b a h).ext (proj (maxEnt (Fin d)))) ≤ entCost (her K₀ b a h) ∧
      (EF ((her K₀ b a h).ext (proj (maxEnt (Fin d)))) = entCost (her K₀ b a h) ↔
        ∀ i j, negPLogP (g i / ∑ k, g k) = negPLogP (g j / ∑ k, g k)) := by
  obtain ⟨E, ⟨⟨-, hE⟩, -⟩, -⟩ := exists_root hd hg.pos hg1
  have hd0 : 0 < d := by omega
  rw [her_choi hd0 hg, her_entCost hd0 hg hE]
  obtain ⟨h1, h2⟩ := choiVal_criterion hd0 hg.pos hE
  exact ⟨rfl, h1, h2⟩

/-- **Theorem 4, part 3.** The Choi input is strictly suboptimal when three distinct singular
values occur. -/
theorem heralded_choi_strict (hd : 2 ≤ d) (hg : SingVals K₀ V g) (hg1 : ∀ i, g i ≤ 1)
    (h : ∑ i, (herK K₀ b a i)ᴴ * herK K₀ b a i = 1) {i j k : Fin d} (hij : g i < g j)
    (hjk : g j < g k) :
    EF ((her K₀ b a h).ext (proj (maxEnt (Fin d)))) < entCost (her K₀ b a h) := by
  obtain ⟨E, ⟨⟨-, hE⟩, -⟩, -⟩ := exists_root hd hg.pos hg1
  rw [her_choi (by omega) hg, her_entCost (by omega) hg hE]
  exact choiVal_three hg.pos hij hjk hE

/-- **Theorem 5, part 1.** `n` uses need Schmidt rank exactly `d^n`, at cost `log₂ d` per use. -/
theorem heralded_rank (hd : 2 ≤ d) (hg : SingVals K₀ V g)
    (h : ∑ i, (herK K₀ b a i)ᴴ * herK K₀ b a i = 1) :
    (∀ n : ℕ, minRank ((her K₀ b a h).pow n) = d ^ n) ∧ rankCost (her K₀ b a h) = log2 d :=
  ⟨fun n => her_minRank (by omega) hg n, her_rankCost (by omega) hg⟩

end heralded

/-- **Theorem 4, part 3, qubit inputs.** At `d = 2` the Choi input is strictly suboptimal unless
the two singular values agree. -/
theorem heralded_choi_qubit {D₀ D₁ κ : Type} [Fintype D₀] [DecidableEq D₀] [Fintype D₁]
    [DecidableEq D₁] [Fintype κ] {K₀ : Matrix D₀ (Fin 2) ℂ} {V : Matrix (Fin 2) (Fin 2) ℂ}
    {g : Fin 2 → ℝ} {b : κ → D₁ → ℂ} {a : κ → Fin 2 → ℂ} (hg : SingVals K₀ V g)
    (hg1 : ∀ i, g i ≤ 1) (h : ∑ i, (herK K₀ b a i)ᴴ * herK K₀ b a i = 1) (hne : g 0 ≠ g 1) :
    EF ((her K₀ b a h).ext (proj (maxEnt (Fin 2)))) < entCost (her K₀ b a h) := by
  obtain ⟨E, ⟨⟨-, hE⟩, -⟩, -⟩ := exists_root le_rfl hg.pos hg1
  rw [her_choi two_pos hg, her_entCost two_pos hg hE]
  exact choiVal_two hg.pos hne hE

/-- **Theorem 4, part 3, example.** For squared singular values `(1, 1/2, 1/2)` both values are
one bit although the singular values are not all equal. -/
theorem heralded_choi_example {D₀ D₁ κ : Type} [Fintype D₀] [DecidableEq D₀] [Fintype D₁]
    [DecidableEq D₁] [Fintype κ] {K₀ : Matrix D₀ (Fin 3) ℂ} {V : Matrix (Fin 3) (Fin 3) ℂ}
    {b : κ → D₁ → ℂ} {a : κ → Fin 3 → ℂ} (hg : SingVals K₀ V ![1, 1 / 2, 1 / 2])
    (h : ∑ i, (herK K₀ b a i)ᴴ * herK K₀ b a i = 1) :
    EF ((her K₀ b a h).ext (proj (maxEnt (Fin 3)))) = 1 ∧ entCost (her K₀ b a h) = 1 := by
  obtain ⟨h1, h2⟩ := choiVal_example
  exact ⟨(her_choi (by norm_num) hg).trans h1, her_entCost (by norm_num) hg h2⟩

end InfoTheory.PaperProofs.QubitLocc

open InfoTheory.PaperProofs.QubitLocc in
run_cmd do
  for result in #[``effect_set, ``tail_effect, ``one_shot_criterion, ``one_shot_closure,
      ``one_shot_pure, ``one_shot_mixed, ``conic_formula, ``ppt_relaxation, ``ppt_exact,
      ``pptSuffices_unit, ``universal_chain, ``universal_gap, ``universal_jump, ``sharp_sup,
      ``sharp_sequence, ``fam_mixed, ``fam_diag_mixed, ``her_app, ``tensor_app,
      ``heralded_additive, ``heralded_cost, ``heralded_choi, ``heralded_choi_strict,
      ``heralded_choi_qubit, ``heralded_choi_example, ``heralded_rank, ``erasure_app, ``four_way,
      ``erasure_half] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
