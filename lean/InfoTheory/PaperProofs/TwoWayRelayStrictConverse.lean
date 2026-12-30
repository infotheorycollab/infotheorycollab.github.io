import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Achiev
import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.HalfDuplex
import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Master
import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Table
import Lean.Util.CollectAxioms

/-! # The cut-set bound is not tight for the symmetric Gaussian two-way relay channel

The channel, codes, power constraint, error probability, capacity region and symmetric capacity are
defined in `Support/ModelDefs.lean`. The published theorems that are assumed are the propositions
`GaussianT2`, `GaussianLogSobolev`, `DecodeForward` and `NestedLattice` of
`Support/CitedInputs.lean`; they appear as explicit hypotheses.

* `proposition_1`: the master inequality for every code, and the resulting bound on the region;
* `theorem_1`: the cut-set bound is not tight at any `S > 0`;
* `theorem_2`: explicit gaps at six signal-to-noise ratios;
* `proposition_2`: time sharing with power control;
* `corollary_1`: explicit intervals at `S = 1` and `S = 10`;
* `corollary_2`: the two-phase half-duplex channel (`Support/HalfDuplex.lean`). -/

open Real

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

/-- **Proposition 1 (master inequality).** For every design, every block length and every code the
deficit `x` satisfies `G(x)/(2K) ≤ r(x)`; and if `r(x⋆) < G(x⋆)/(2K)` then every rate pair of the
capacity region has `min(R_A, R_B) ≤ ½ log₂(1+S) - x⋆/ln 2`. -/
theorem proposition_1 (hT : GaussianT2) (hL : GaussianLogSobolev) {s : ℝ} (hs : 0 < s)
    (D : Design) (hD : D.Adm) :
    (∀ (n NA NB : ℕ) [NeZero NA] [NeZero NB] (c : Code n NA NB), 0 < n → c.PowerLE s →
      0 ≤ c.toSys.deficit s ∧
        Gf s (c.toSys.deficit s) / (2 * D.K) ≤ D.r s (c.toSys.deficit s)) ∧
    ∀ xs : ℝ, D.r s xs < Gf s xs / (2 * D.K) →
      ∀ p ∈ region s, min p.1 p.2 ≤ 1 / 2 * Real.logb 2 (1 + s) - xs / Real.log 2 :=
  ⟨fun _ _ _ _ _ c hn hp => c.master hT hL hn hs hp D hD,
  fun _ hv _ hp => converse_region hT hL hs D hD hv hp⟩

/-- **Theorem 1.** The cut-set bound is not tight at any finite signal-to-noise ratio. -/
theorem theorem_1 (hT : GaussianT2) (hL : GaussianLogSobolev) {s : ℝ} (hs : 0 < s) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ region s, min p.1 p.2 ≤ 1 / 2 * Real.logb 2 (1 + s) - ε) ∧
      Csym s < 1 / 2 * Real.logb 2 (1 + s) :=
  cutset_not_tight hT hL hs

/-- A row of the table gives a gap below the cut-set bound. -/
theorem gap_of_row (hT : GaussianT2) (hL : GaussianLogSobolev) {s g xs : ℝ} (hs : 0 < s)
    {D : Design} (h : Row s D xs g) :
    (∀ p ∈ region s, min p.1 p.2 ≤ 1 / 2 * Real.logb 2 (1 + s) - g) ∧
      Csym s ≤ 1 / 2 * Real.logb 2 (1 + s) - g :=
  have hg := h.gap
  ⟨fun _ hp => (converse_region hT hL hs D h.adm h.viol hp).trans (by unfold cutset; linarith),
    (Csym_le hT hL hs D h.adm h.viol).trans (by unfold cutset; linarith)⟩

/-- **Theorem 2.** Every row `(S, γ, β, t, μ, x⋆, g)` of the table: the design with
`ϑ = √(2 x⋆)` violates the master inequality at `x⋆`, `g ≤ x⋆/ln 2`, and every rate pair of the
capacity region has `min(R_A, R_B) ≤ ½ log₂(1+S) - g`. -/
theorem theorem_2 (hT : GaussianT2) (hL : GaussianLogSobolev) :
    ∀ e ∈ table, Row e.S ⟨e.γ, e.β, e.t, e.μ, √(2 * e.x)⟩ e.x e.g ∧
      (∀ p ∈ region e.S, min p.1 p.2 ≤ 1 / 2 * Real.logb 2 (1 + e.S) - e.g) ∧
      Csym e.S ≤ 1 / 2 * Real.logb 2 (1 + e.S) - e.g := fun e he =>
  have h := table_rows e he
  ⟨h.2, gap_of_row hT hL h.1 h.2⟩

/-- **Proposition 2.** -/
theorem proposition_2 (hDF : DecodeForward) (hNL : NestedLattice) {s : ℝ}
    (h1 : (Real.exp 1 - 1) / 2 ≤ s) (h2 : s ≤ Real.exp 1 - 1 / 2) :
    (1 + 2 * s) / (4 * Real.exp 1 * Real.log 2) ≤ Csym s ∧
      ((Real.exp 1 - 1) / 2 < s → s < Real.exp 1 - 1 / 2 →
        1 / 4 * Real.logb 2 (1 + 2 * s) < (1 + 2 * s) / (4 * Real.exp 1 * Real.log 2) ∧
        1 / 2 * Real.logb 2 (1 / 2 + s) < (1 + 2 * s) / (4 * Real.exp 1 * Real.log 2)) :=
  prop_ach hDF hNL h1 h2

/-- **Corollary 1.** -/
theorem corollary_1 (hT : GaussianT2) (hL : GaussianLogSobolev) (hDF : DecodeForward)
    (hNL : NestedLattice) :
    (0.39805 ≤ Csym 1 ∧ Csym 1 ≤ 1 / 2 - 2.2794 / 10 ^ 7) ∧
      (1.69615 ≤ Csym 10 ∧ Csym 10 ≤ 1 / 2 * Real.logb 2 11 - 3.1883 / 10 ^ 9) := by
  refine ⟨⟨Csym_one_ge hDF hNL, ?_⟩, Csym_ten_ge hNL, ?_⟩
  · have h := (gap_of_row hT hL one_pos rowOne).2
    have e : Real.logb 2 (1 + 1) = 1 := by
      rw [show (1 : ℝ) + 1 = 2 by norm_num]; exact Real.logb_self_eq_one (by norm_num)
    rw [e] at h; linarith
  · have h := (gap_of_row hT hL (by norm_num) rowTen).2
    rwa [show (1 : ℝ) + 10 = 11 by norm_num] at h

/-- **Corollary 2 (two-phase half-duplex channel).** With `c = ½ ln(1+S)`: if a design violates the
master inequality at `x⋆`, then every achievable exchange rate of the two-phase channel is at most
`c (c - x⋆) / ((2c - x⋆) ln 2)`; and for every `S > 0` there is `δ(S) > 0` such that every achievable
exchange rate is at most `¼ log₂(1+S) - δ(S)`. -/
theorem corollary_2 (hT : GaussianT2) (hL : GaussianLogSobolev) {s : ℝ} (hs : 0 < s) :
    (∀ D : Design, D.Adm → ∀ xs : ℝ, D.r s xs < Gf s xs / (2 * D.K) →
      ∀ R, ExchangeRate s R → R ≤ Cap s * (Cap s - xs) / ((2 * Cap s - xs) * Real.log 2)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ R, ExchangeRate s R → R ≤ 1 / 4 * Real.logb 2 (1 + s) - δ :=
  two_phase_not_tight hT hL hs

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse

open Lean InfoTheory.PaperProofs.TwoWayRelayStrictConverse in
run_cmd
  for result in [``proposition_1, ``theorem_1, ``theorem_2, ``proposition_2,
      ``corollary_1, ``corollary_2, ``link_cut, ``gap_of_row, ``table_rows, ``Code.master, ``converse_region, ``Sys.deficit_nonneg,
      ``Sys.pvar_le_Jp, ``Sys.arm_one, ``Sys.arm_two, ``cutset_bound, ``Code.outputs_spec, ``Code.outputs_unique,
      ``transport_dual, ``Sys.MI_lower, ``Sys.dependence_le, ``Sys.arm, ``Sys.replace,
      ``Sys.Inf_pair, ``Sys.leak_le, ``Sys.abs_rho_le_kap, ``pvar_le_info, ``info_midpoint,
      ``info_smul_le, ``fano, ``time_sharing, ``gaussianT2_self, ``gaussianLogSobolev_one,
      ``achievable_zero] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
