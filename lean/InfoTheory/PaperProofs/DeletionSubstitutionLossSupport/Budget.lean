import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Scalar

/-! Passage from fixed-grid estimates to a common coefficient for a family of
sequences. The estimates are hypotheses here, not assertions about capacity. -/
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open Real Filter Topology

noncomputable def leftErr (T : ℕ) : ℝ := 10^6 / (T:ℝ)^2
noncomputable def rightErr (T : ℕ) : ℝ := (40 + 30*log T) / T

theorem errors_vanish :
    Tendsto leftErr atTop (𝓝 0) ∧ Tendsto rightErr atTop (𝓝 0) := by
  have h : Tendsto (fun T : ℕ => log T / (T:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  constructor
  · unfold leftErr
    simpa [div_pow, show (1000:ℝ)^2 = 10^6 by norm_num] using
      (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1000).pow 2
  · unfold rightErr
    simpa [add_div, mul_div_assoc] using
      (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 40).add (h.const_mul 30)

def FixedGrid (V x : ℕ → ℝ) : Prop :=
  ∀ T : ℕ, 2 ≤ T → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, V T - leftErr T - ε ≤ x n ∧ x n ≤ V T + rightErr T + ε

theorem common_limit {α : Type*} [Nonempty α] {V : ℕ → ℝ} {x : α → ℕ → ℝ}
    (h : ∀ a, FixedGrid V (x a)) :
    ∃ κ : ℝ, (∀ T : ℕ, 2 ≤ T → V T - leftErr T ≤ κ ∧ κ ≤ V T + rightErr T) ∧
      Tendsto V atTop (𝓝 κ) ∧ ∀ a, Tendsto (x a) atTop (𝓝 κ) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  let S := {r : ℝ | ∃ T : ℕ, 2 ≤ T ∧ r = V T - leftErr T}
  have hs : S.Nonempty := ⟨_, 2, le_rfl, rfl⟩
  have hu (T : ℕ) (ht : 2 ≤ T) : V T + rightErr T ∈ upperBounds S := by
    rintro _ ⟨j,hj,rfl⟩
    by_contra! hn
    let ε := (V j - leftErr j - (V T + rightErr T))/3
    have he : 0 < ε := by unfold ε; linarith
    obtain ⟨n,hnj,hnt⟩ := ((h a j hj ε he).and (h a T ht ε he)).exists
    unfold ε at hnj hnt
    linarith [hnj.1, hnt.2]
  have hb (T : ℕ) (ht : 2 ≤ T) :
      V T - leftErr T ≤ sSup S ∧ sSup S ≤ V T + rightErr T :=
    ⟨le_csSup (show BddAbove S from ⟨_, hu 2 le_rfl⟩) ⟨T,ht,rfl⟩, csSup_le hs (hu T ht)⟩
  refine ⟨sSup S, hb, ?_, ?_⟩
  · apply tendsto_order.2
    constructor
    · intro b hlt
      filter_upwards [eventually_ge_atTop 2,
        errors_vanish.2.eventually (gt_mem_nhds (sub_pos.mpr hlt))] with T ht hT
      linarith [(hb T ht).2]
    · intro b hlt
      filter_upwards [eventually_ge_atTop 2,
        errors_vanish.1.eventually (gt_mem_nhds (sub_pos.mpr hlt))] with T ht hT
      linarith [(hb T ht).1]
  · intro i
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he : 0 < ε/3 := by positivity
    obtain ⟨T,ht,hL,hR⟩ := ((eventually_ge_atTop (2:ℕ)).and
      ((errors_vanish.1.eventually (gt_mem_nhds he)).and
        (errors_vanish.2.eventually (gt_mem_nhds he)))).exists
    filter_upwards [h i T ht _ he] with n hn
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(hb T ht).1, (hb T ht).2, hn.1, hn.2]

run_cmd do
  for result in #[``errors_vanish, ``common_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
