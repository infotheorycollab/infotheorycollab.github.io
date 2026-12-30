import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Endpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open Filter Topology Real

/-- The part of the joint limit needed for the diagonal argument.
F takes bias and survival as arguments, and has units of nats per survivor. -/
def Joint (F : ℝ → ℝ → ℝ) (κ : ℝ) : Prop :=
  ∀ q : ℝ → ℝ, (∀ᶠ ρ in 𝓝[>] (0:ℝ), q ρ ∈ Set.Ioo 0 1) →
    Tendsto (fun ρ => (1-q ρ)/ρ^3) (𝓝[>] 0) atTop →
    Tendsto (fun ρ => (revealed ρ - F ρ (q ρ))/((1-q ρ)^(1/5:ℝ)*ρ^(12/5:ℝ)))
      (𝓝[>] 0) (𝓝 κ)

theorem diagonal {F : ℝ → ℝ → ℝ} {κ : ℝ} {L : ℝ → ℝ} (hj : Joint F κ)
    (hL : ∀ ρ ∈ Set.Ioo (0:ℝ) 1, Tendsto (F ρ) (𝓝[>] 0) (𝓝 (L ρ))) :
    Tendsto (fun ρ : ℝ => (revealed ρ - L ρ)/ρ^(12/5:ℝ)) (𝓝[>] 0) (𝓝 κ) := by
  have hid : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hint : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ ∈ Set.Ioo 0 1 :=
    (show ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ from self_mem_nhdsWithin).and
      (hid.eventually (gt_mem_nhds zero_lt_one))
  have choose_q (ρ : ℝ) : ∃ q : ℝ, ρ ∈ Set.Ioo (0:ℝ) 1 →
      (0 < q ∧ q < ρ) ∧ dist (F ρ q) (L ρ) < ρ^3 := by
    by_cases hρ : ρ ∈ Set.Ioo (0:ℝ) 1
    · have hp := hρ.1
      obtain ⟨q,hq⟩ := (((show ∀ᶠ q in 𝓝[>] (0:ℝ), 0 < q from self_mem_nhdsWithin).and
        (hid.eventually (gt_mem_nhds hp))).and
        (Metric.tendsto_nhds.mp (hL ρ hρ) (ρ^3) (by positivity))).exists
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => (hρ h).elim⟩
  choose q hq using choose_q
  have hq0 : Tendsto q (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hid
      (hint.mono fun ρ h => (hq ρ h).1.1.le) (hint.mono fun ρ h => (hq ρ h).1.2.le)
  have hd : Tendsto (fun ρ => 1-q ρ) (𝓝[>] 0) (𝓝 1) := by
    simpa using hq0.const_sub 1
  have hdiv : Tendsto (fun ρ => (1-q ρ)/ρ^3) (𝓝[>] 0) atTop := by
    apply tendsto_atTop.2
    intro b
    have hb : Tendsto (fun ρ : ℝ => b*ρ^3) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hid.pow 3).const_mul b
    filter_upwards [hint, hb.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
      hd.eventually (lt_mem_nhds (show (1:ℝ)/2<1 by norm_num))] with ρ hρ h1 h2
    exact (le_div_iff₀ (pow_pos hρ.1 3)).mpr (le_trans (le_of_lt h1) (le_of_lt h2))
  have hmain := hj q (hint.mono fun ρ h => ⟨(hq ρ h).1.1, (hq ρ h).1.2.trans h.2⟩) hdiv
  have hp : Tendsto (fun ρ => (1-q ρ)^(1/5:ℝ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hd.rpow_const (p := 1/5) (Or.inl one_ne_zero)
  have herr : Tendsto (fun ρ => (F ρ (q ρ) - L ρ)/ρ^(12/5:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hid.rpow_const_nhds_zero (show (0:ℝ) < 3/5 by norm_num))
    filter_upwards [hint] with ρ hρ
    have hr := hρ.1
    have hdif := (hq ρ hρ).2
    rw [Real.dist_eq] at hdif
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ρ^(12/5:ℝ)),
      div_le_iff₀ (by positivity : 0 < ρ^(12/5:ℝ)), ← Real.rpow_add hr,
      show (3/5:ℝ)+12/5 = (3:ℕ) by norm_num, Real.rpow_natCast]
    exact hdif.le
  have ht := (hmain.mul hp).add herr
  rw [mul_one, add_zero] at ht
  apply ht.congr'
  filter_upwards [hint] with ρ hρ
  have hr := hρ.1
  have hpos : 0 < 1-q ρ := sub_pos.mpr ((hq ρ hρ).1.2.trans hρ.2)
  field_simp
  ring

run_cmd do
  let axs ← Lean.collectAxioms ``diagonal
  let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "diagonal depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
