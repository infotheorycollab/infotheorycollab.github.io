import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FeeBudget
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.AgreementLimit
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory Filter Topology
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
variable {T a : ℝ}
noncomputable section

def radius (p : Path) (a : ℝ) (j : ℕ) := ⌈w p j/a⌉₊

theorem radius_estimate (p : Path) (hT : 2 ≤ T) (ha : 0 < a) :
    ∀ᶠ j in atTop, 1 ≤ w p j ∧ 0 < radius p a j ∧ w p j/a ≤ radius p a j ∧
      (radius p a j:ℝ) ≤ 2*w p j/a ∧
      (radius p a j:ℝ) ≤ a^2*duration p T j ∧
      duration p T j*(1-p.q j) ≤ ((T+1)*w p j)^2 ∧
      ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior)
        (P : ProbDist (Word (sites p T j))), blockLoss hr hq P ≤ 100*T →
        rawVariation hq P (radius p a j) ≤ a^2*duration p T j ∧
        disagreement hq P ≤ a^2*duration p T j := by
  let u := √(min (min (1/2) (a/2)) (a^2/100000))
  have hp : 0 < min (min (1/2) (a/2)) (a^2/100000) := by positivity
  have hu : 0 < u := sqrt_pos.mpr hp
  have he : u^2 = min (min (1/2) (a/2)) (a^2/100000) := sq_sqrt hp.le
  have hl := he.trans_le (min_le_left _ _)
  have hh := hl.trans (min_le_left _ _)
  have ha' := hl.trans (min_le_right _ _)
  have hu' := he.trans_le (min_le_right _ _)
  filter_upwards [tuned_bounds p hT hu hh,tuning p hT hu hh,raw_eventually p hu hh hT,
    (physical_scales p).1.eventually (eventually_ge_atTop (max 1 a))] with j h₁ h₂ h₃ h₄
  obtain ⟨hw,hwa⟩ := max_le_iff.mp h₄
  obtain ⟨hf,he',hL,_,hv,ht⟩ := h₂
  have hr : (radius p a j:ℝ) ≤ 2*w p j/a := by
    refine (Nat.ceil_lt_add_one (show 0 ≤ w p j/a by positivity)).le.trans ?_
    rw [mul_div_assoc]
    linarith [(one_le_div ha).mpr hwa]
  have hD : (radius p a j:ℝ) ≤ lag p u j := by
    refine hr.trans ((div_le_iff₀ ha).mpr ?_)
    linarith [mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (lag p u j)),
      mul_le_mul_of_nonneg_right hT (show 0 ≤ w p j by linarith)]
  have he'' : 80003*u^2*duration p T j ≤ a^2*duration p T j :=
    mul_le_mul_of_nonneg_right (by linarith [sq_nonneg u]) hf.le
  refine ⟨hw,Nat.ceil_pos.mpr (by positivity),Nat.le_ceil _,hr,
    (hD.trans hL).trans (by linarith [mul_nonneg (sq_nonneg u) hf.le]),hv,?_⟩
  intro hr hq P hb
  refine ⟨(h₃ hr hq P _ (hD.trans he') hb).trans ?_,(h₁ hr hq P hb).2.2.2.trans he''⟩
  change 40000*u^2*duration p T j ≤ _
  linarith [mul_nonneg (sq_nonneg u) hf.le]

end

run_cmd do
  for result in #[``radius_estimate] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
