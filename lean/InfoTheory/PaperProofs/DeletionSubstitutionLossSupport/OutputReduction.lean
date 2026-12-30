import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.EmpiricalProfile
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.CoefficientUpper
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory Filter Topology MeasureTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Profile (cells width starts)
variable {n T : ℕ} {q ρ ε : ℝ}
noncomputable section

def outMargin (T : ℕ) := 2000*(T:ℝ)^2*(DeletionSubstitutionLoss.lag T)^(1/5:ℝ)
def alignMargin (T : ℕ) := 2*√(cell T)/DeletionSubstitutionLoss.lag T
def lowerTarget (T : ℕ) := Profile.value T - (alignMargin T + outMargin T)

/-- The remaining output-divergence estimate, expressed against the empirical
    prior of precisely the same input and survivor law used for alignment. -/
def OutputEstimate : Prop :=
  ∀ (p : Path) (T : ℕ), 2 ≤ T → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j in atTop, ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior)
      (P : ProbDist (Word (sites p T j))), blockLoss hr hq P ≤ 100*(T:ℝ) →
    rankDivergence P hq T (rankSites p T (cells T) j)
      (rankLag p T (cell T) (DeletionSubstitutionLoss.lag T) (cells T) j) ≤
      outputCost hr hq P + T*outMargin T + ε

theorem lower_block (h : OutputEstimate) (p : Path) (hT : 2 ≤ T) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior)
      (P : ProbDist (Word (sites p T j))),
      (T:ℝ)*lowerTarget T - 2*ε ≤ blockLoss hr hq P := by
  filter_upwards [empirical_grid p hT he,h p T hT ε he] with j h₁ h₂
  intro hr hq P
  by_cases hp : blockLoss hr hq P ≤ 100*(T:ℝ)
  · have h₃ := h₁ hr hq P hp
    have h₄ := h₂ hr hq P hp
    rw [loss_split,lowerTarget,alignMargin]
    linear_combination h₃ + h₄
  have ht : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hu : lowerTarget T ≤ 100 := by
    have ha : 0 ≤ alignMargin T := by unfold alignMargin DeletionSubstitutionLoss.lag; positivity
    have hd : 0 ≤ outMargin T := by unfold outMargin DeletionSubstitutionLoss.lag; positivity
    unfold lowerTarget
    linarith [Profile.value_upper hT]
  linarith [mul_le_mul_of_nonneg_left hu ht.le]

theorem lower_rate (hr : ρ ∈ Interior) (hq : q ∈ Interior) (hn : 0 < n)
    {r : ℝ} (h : ∀ P : ProbDist (Word n), r ≤ blockLoss hr hq P) :
    r ≤ (n:ℝ)*q*(revealed ρ - capacity ρ q) := by
  have hq' := hq.1
  have hr' := capacity_le ρ q hn
  rw [rate,dif_pos ⟨hr,hq⟩,le_div_iff₀ (by positivity)] at hr'
  have hl : (channel hr hq n).capacity * log 2 ≤ (n:ℝ)*q*revealed ρ-r := by
    have hp : 0 < log 2 := log_pos (by norm_num)
    rw [← le_div_iff₀ hp,DMC.capacity]
    refine csSup_le ⟨_,ProbDist.uniform,rfl⟩ ?_
    rintro _ ⟨P,rfl⟩
    rw [le_div_iff₀ hp]
    exact le_sub_comm.mp (h P)
  linarith

theorem converse_of_output (h : OutputEstimate) (p : Path) (hT : 2 ≤ T) (he : 0 < ε) :
    ∀ᶠ j in atTop, lowerTarget T - ε ≤ loss p j := by
  have ht : (2:ℝ) ≤ T := by exact_mod_cast hT
  have ht' : 0 < (T:ℝ) := by linarith
  have hh := ((expected_length p ht').mul_const (lowerTarget T-ε)).eventually
    (gt_mem_nhds (show (T:ℝ)*(lowerTarget T-ε) < T*lowerTarget T-2*(ε/2) by nlinarith))
  have hρ := p.bias.mono_right nhdsWithin_le_nhds
  filter_upwards [hh,lower_block h p hT (half_pos he),p.survival,
    p.bias.eventually self_mem_nhdsWithin,hρ.eventually (gt_mem_nhds zero_lt_one),
    (physical_scales p).2.eventually (eventually_gt_atTop 0),
    (sites_top p ht').eventually (eventually_gt_atTop 0)] with j h₁ h₂ hq hr hr' hm hn
  have hp : 0 < p.ρ j := hr
  have hd := sub_pos.mpr hq.2
  have h₃ := lower_rate (show p.ρ j ∈ Interior from ⟨hp,hr'⟩) hq hn (h₂ _ hq)
  have hq' := hq.1
  have hu : 0 < (sites p T j:ℝ)*p.q j := by positivity
  have hl := le_trans h₁.le h₃
  rw [div_mul_eq_mul_div,mul_div_assoc] at hl
  have he' : 1/M p j = (1-p.q j)^(1/5:ℝ)*(p.ρ j)^(12/5:ℝ) := (scales_exact hd hp).2.2.2.2
  rw [loss,← he',le_div_iff₀ (by positivity),← div_eq_mul_one_div]
  exact (mul_le_mul_iff_right₀ hu).mp hl

end

run_cmd do
  for result in #[``lower_block, ``lower_rate, ``converse_of_output] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
