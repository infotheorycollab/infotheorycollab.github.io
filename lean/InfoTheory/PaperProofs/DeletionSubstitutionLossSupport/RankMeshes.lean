import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Mesh
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Tuning
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory Filter Topology
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Quadratic (lagMesh meshes)
variable {b : ℕ} {T δ s : ℝ}
noncomputable section

def rankSites (p : Path) (T : ℝ) (b j : ℕ) := max 1 ⌊duration p T j/b⌋₊

instance rankSites_ne (p : Path) (T : ℝ) (b j : ℕ) : NeZero (rankSites p T b j) :=
  ⟨by unfold rankSites; omega⟩

def rankLag (p : Path) (T δ s : ℝ) (b j : ℕ) :=
  ⌊s*((rankSites p T b j:ℝ)/M p j)/δ*lagMesh p j⌋₊

theorem rankSites_estimate (p : Path) (hT : 0 < T) (hb : 0 < b) :
    ∀ᶠ j in atTop,
      (b:ℝ)*rankSites p T b j ≤ duration p T j ∧
      duration p T j ≤ b*((rankSites p T b j:ℝ)+1) ∧
      duration p T j ≤ 2*b*(rankSites p T b j:ℝ) := by
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  filter_upwards [p.survival,(physical_scales p).2.eventually
    (eventually_ge_atTop ((b:ℝ)/T))] with j hq hm
  have hf : (b:ℝ) ≤ duration p T j :=
    ((div_le_iff₀' hT).mp hm).trans ((div_le_iff₀ hq.1).mp (Nat.le_ceil _))
  let F := duration p T j
  have h : 1 ≤ F/b := (one_le_div hb').mpr hf
  have hh : 1 ≤ ⌊F/b⌋₊ := Nat.le_floor (by simpa using h)
  have hr : rankSites p T b j = ⌊F/b⌋₊ := max_eq_right hh
  rw [hr]
  have hl := (le_div_iff₀' hb').mp (Nat.floor_le (show 0 ≤ F/b by linarith))
  have hu := (div_lt_iff₀' hb').mp (Nat.lt_floor_add_one (F/b))
  refine ⟨hl,hu.le,hu.le.trans ?_⟩
  have h' : (1:ℝ) ≤ ⌊F/b⌋₊ := by exact_mod_cast hh
  linarith [mul_le_mul_of_nonneg_left h' hb'.le]

theorem rankSites_limit (p : Path) (hT : 0 < T) (hb : 0 < b) (ht : (b:ℝ)*δ = T) :
    Tendsto (fun j => (rankSites p T b j:ℝ)/M p j) atTop (𝓝 δ) := by
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have h : Tendsto (fun j => duration p T j/M p j / b) atTop (𝓝 δ) := by
    simpa only [duration,show T/(b:ℝ) = δ by rw [← ht,mul_div_cancel_left₀ _ hb'.ne']] using
      (expected_length p hT).div_const (b:ℝ)
  have hl := h.sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (physical_scales p).2)
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h
  · filter_upwards [rankSites_estimate p hT hb,(physical_scales p).2.eventually
      (eventually_gt_atTop 0)] with j hj hm
    rw [sub_le_iff_le_add,← add_div,div_le_iff₀' hb',← mul_div_assoc,
      div_le_div_iff_of_pos_right hm]
    exact hj.2.1
  filter_upwards [rankSites_estimate p hT hb,(physical_scales p).2.eventually
    (eventually_gt_atTop 0)] with j hj hm
  rw [le_div_iff₀' hb',← mul_div_assoc,div_le_div_iff_of_pos_right hm]
  exact hj.1

end

run_cmd do
  for result in #[``rankSites_estimate, ``rankSites_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
