import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.Defs
import Lean.Util.CollectAxioms

/-! Transfer from deterministic subsequential fluid drainage to stochastic
vanishing of the terminal scaled-backlog tails. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- A finite collection of vanishing coordinate tails has a vanishing union tail. -/
theorem mpr_finite_union_tail_tendsto {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ℕ → I → Set Ω)
    (h : ∀ i, Tendsto (fun n => μ.real (E n i)) atTop (𝓝 0)) :
    Tendsto (fun n => μ.real (⋃ i, E n i)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => ∑ i, μ.real (E n i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => h i)
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg)
    (fun n => measureReal_iUnion_fintype_le (E n)) hsum

/-- If the path errors vanish in probability and every sequence of paths with
vanishing error has a draining subsequence, then the terminal backlog vanishes
in probability. The paths may be selected from different realizations at each
scale, as in the fluid compactness argument. -/
theorem mpr_fluid_tail_of_ae_pathwise_subsequences
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (error backlog : ∀ n, Ω n → ℝ)
    (good : ∀ n, Ω n → Prop) (hGood : ∀ n, ∀ᵐ z ∂μ n, good n z)
    (hErrorNonneg : ∀ n z, 0 ≤ error n z)
    (hError : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (μ n).real {z | ε < error n z}) atTop (𝓝 0))
    (hPaths : ∀ (ns : ℕ → ℕ) (zs : ∀ n, Ω (ns n)), StrictMono ns →
      (∀ n, good (ns n) (zs n)) →
      Tendsto (fun n => error (ns n) (zs n)) atTop (𝓝 0) →
      ∃ ms : ℕ → ℕ, StrictMono ms ∧
        Tendsto (fun n => backlog (ns (ms n)) (zs (ms n))) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (μ n).real {z | ε < backlog n z}) atTop (𝓝 0) := by
  classical
  intro ε hε
  by_contra hfail
  let bad := fun n => (μ n).real {z | ε < backlog n z}
  have hcounter : ¬ ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, bad n < δ := by
    intro hall
    apply hfail
    apply Metric.tendsto_nhds.2
    intro δ hδ
    exact (hall δ hδ).mono fun n hn => by
      have hnonneg : 0 ≤ bad n := measureReal_nonneg
      change dist (bad n) 0 < δ
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  push Not at hcounter
  obtain ⟨δ, hδ, hbad⟩ := hcounter
  let tol (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have htol (i : ℕ) : 0 < tol i := by dsimp [tol]; positivity
  have hex (i k : ℕ) :
      ∃ n, k < n ∧ δ ≤ bad n ∧ (μ n).real {z | tol i < error n z} < δ := by
    have hsmall : ∀ᶠ n in atTop, (μ n).real {z | tol i < error n z} < δ :=
      (hError (tol i) (htol i)).eventually (Iio_mem_nhds hδ)
    have hf := hbad.and_eventually (hsmall.and (eventually_gt_atTop k))
    obtain ⟨n, hn, hs, hk⟩ := hf.exists
    exact ⟨n, hk, by simpa only [not_lt] using hn, hs⟩
  let next (i k : ℕ) := (hex i k).choose
  have hnext (i k : ℕ) :
      k < next i k ∧ δ ≤ bad (next i k) ∧
        (μ (next i k)).real {z | tol i < error (next i k) z} < δ := (hex i k).choose_spec
  let ns : ℕ → ℕ := Nat.rec (next 0 0) (fun i n => next (i + 1) n)
  have hmono : StrictMono ns :=
    strictMono_nat_of_lt_succ (fun n => (hnext (n + 1) (ns n)).1)
  have hns (i : ℕ) : δ ≤ bad (ns i) ∧ (μ (ns i)).real {z | tol i < error (ns i) z} < δ := by
    cases i with
    | zero => exact (hnext 0 0).2
    | succ i => exact (hnext (i + 1) (ns i)).2
  have hpath (n : ℕ) :
      ∃ z, good (ns n) z ∧ ε < backlog (ns n) z ∧ error (ns n) z ≤ tol n := by
    by_contra! hp
    have hsubset : {z | ε < backlog (ns n) z} ≤ᵐ[μ (ns n)] {z | tol n < error (ns n) z} := by
      filter_upwards [hGood (ns n)] with z hz hbad
      exact hp z hz hbad
    have hmass : bad (ns n) ≤ (μ (ns n)).real {z | tol n < error (ns n) z} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsubset)
    exact (not_lt_of_ge ((hns n).1.trans hmass)) (hns n).2
  choose zs hgood hback herr using hpath
  have htolLim : Tendsto tol atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have he : Tendsto (fun n => error (ns n) (zs n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => hErrorNonneg _ _) herr htolLim
  obtain ⟨ms, _, hlim⟩ := hPaths ns zs hmono hgood he
  have hsmall : ∀ᶠ n in atTop, backlog (ns (ms n)) (zs (ms n)) < ε :=
    hlim.eventually (Iio_mem_nhds hε)
  obtain ⟨n, hn⟩ := hsmall.exists
  exact (not_lt_of_ge (hback (ms n)).le) hn

/-- Transfer on paths satisfying the deterministic hypotheses everywhere. -/
theorem mpr_fluid_tail_of_pathwise_subsequences_varying
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (error backlog : ∀ n, Ω n → ℝ)
    (hErrorNonneg : ∀ n z, 0 ≤ error n z)
    (hError : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (μ n).real {z | ε < error n z}) atTop (𝓝 0))
    (hPaths : ∀ (ns : ℕ → ℕ) (zs : ∀ n, Ω (ns n)), StrictMono ns →
      Tendsto (fun n => error (ns n) (zs n)) atTop (𝓝 0) →
      ∃ ms : ℕ → ℕ, StrictMono ms ∧
        Tendsto (fun n => backlog (ns (ms n)) (zs (ms n))) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (μ n).real {z | ε < backlog n z}) atTop (𝓝 0) :=
  mpr_fluid_tail_of_ae_pathwise_subsequences μ error backlog (fun _ _ => True)
    (fun _ => Filter.Eventually.of_forall fun _ => True.intro) hErrorNonneg hError
    (fun ns zs hns _ => hPaths ns zs hns)

/-- Fixed-law specialization of the pathwise-to-probability transfer. -/
theorem mpr_fluid_tail_of_pathwise_subsequences {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (error backlog : ℕ → Ω → ℝ)
    (hErrorNonneg : ∀ n z, 0 ≤ error n z)
    (hError : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ.real {z | ε < error n z}) atTop (𝓝 0))
    (hPaths : ∀ (ns : ℕ → ℕ) (zs : ℕ → Ω), StrictMono ns →
      Tendsto (fun n => error (ns n) (zs n)) atTop (𝓝 0) →
      ∃ ms : ℕ → ℕ, StrictMono ms ∧
        Tendsto (fun n => backlog (ns (ms n)) (zs (ms n))) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ.real {z | ε < backlog n z}) atTop (𝓝 0) :=
  mpr_fluid_tail_of_pathwise_subsequences_varying (fun _ => μ) error backlog
    hErrorNonneg hError hPaths

open Lean Elab Command in
run_cmd do
  for declaration in #[``mpr_finite_union_tail_tendsto, ``mpr_fluid_tail_of_ae_pathwise_subsequences,
      ``mpr_fluid_tail_of_pathwise_subsequences_varying,
      ``mpr_fluid_tail_of_pathwise_subsequences] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
