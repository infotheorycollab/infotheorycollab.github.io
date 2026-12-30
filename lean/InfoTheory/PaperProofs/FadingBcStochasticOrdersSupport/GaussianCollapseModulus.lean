import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCollapseCompact

/-! Global compact-plus-tail deficit modulus for Gaussian collapse. -/
open Set Filter
open scoped Topology
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- On a compact parameter region strict positive-cloud deficit plus the
tail bound `b ≤ D` yield the uniform estimate used for time-sharing. -/
theorem compact_tail_cloud_modulus {α : Type*} [TopologicalSpace α]
    (K : Set α) (hK : IsCompact K) (b D : α → ℝ)
    (hb : Continuous b) (hD : Continuous D)
    (hD0 : ∀ x, 0 ≤ D x)
    (hstrict : ∀ x ∈ K, 0 < b x → 0 < D x)
    (htail : ∀ x ∉ K, b x ≤ D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, b x ≤ ε + A * D x := by
  by_cases hn : K.Nonempty
  · obtain ⟨δ,hδ,hmin⟩ := compact_positive_cloud_deficit hK hb hD hstrict hε
    obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hn hb.continuousOn
    let A := max 1 (max 0 (b x) / δ)
    have hA1 : 1 ≤ A := le_max_left _ _
    have hA0 : 0 ≤ A := le_trans (by norm_num) hA1
    refine ⟨A,hA0,?_⟩
    intro y
    by_cases hy : y ∈ K
    · by_cases hyb : ε ≤ b y
      · have hδy := hmin y hy hyb
        have hB : b y ≤ max 0 (b x) := (hmax hy).trans (le_max_right _ _)
        have hA : max 0 (b x) / δ ≤ A := le_max_right _ _
        have hmul : max 0 (b x) ≤ A * δ := (div_le_iff₀ hδ).mp hA
        have hd := mul_le_mul_of_nonneg_left hδy hA0
        linarith
      · have := mul_nonneg hA0 (hD0 y)
        linarith
    · have hh := htail y hy
      have hm := mul_le_mul_of_nonneg_right hA1 (hD0 y)
      linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro x
    have hx : x ∉ K := fun hx => hn ⟨x,hx⟩
    have hh := htail x hx
    linarith

/-- A uniform deficit modulus closes the time-shared rate region: whenever
nonnegative deficits vanish, nonnegative weak-user rates also vanish. -/
theorem cloud_rate_tendsto_zero {β : Type*} {l : Filter β} (R D : β → ℝ)
    (hR : ∀ x, 0 ≤ R x) (hD : Filter.Tendsto D l (𝓝 0))
    (hmod : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 ≤ A ∧ ∀ x, R x ≤ ε + A * D x) :
    Filter.Tendsto R l (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun x => lt_of_lt_of_le ha (hR x)
  · intro u hu
    obtain ⟨A,hA,hbound⟩ := hmod (u/2) (by linarith)
    have hlim : Filter.Tendsto (fun x => A * D x) l (𝓝 0) := by
      simpa using hD.const_mul A
    have he := (tendsto_order.1 hlim).2 (u/2) (by linarith)
    filter_upwards [he] with x hx
    have := hbound x
    linarith

open Lean in
run_cmd do
  for decl in #[``compact_tail_cloud_modulus, ``cloud_rate_tendsto_zero] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
