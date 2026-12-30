import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.RateLimit
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Root
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.StrongDuality
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory PPT Boundary Filter Topology Asymptotics

def binaryEntropy (p : ℝ) := -(p*log p+(1-p)*log (1-p))/log 2

theorem rains_identity {p : ℝ} (hp : 0 < p) (hu : p < 1) :
    rains p = 1 - binaryEntropy p := by
  rw [rains,binaryEntropy,Real.log_mul (by norm_num) hp.ne',
    Real.log_mul (by norm_num) (sub_pos.mpr hu).ne']
  field_simp [Real.log_pos (by norm_num : (1:ℝ)<2)]
  <;> ring

theorem low_noise_forall {a b ε : ℝ} (h : Params a b) (he : rootEq a = log 3)
    (hβ : beta a b < b) (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), 1 - binaryEntropy p - objective a b*p - ε*p ≤ D p := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨d⟩ := design_exists h he hβ (mul_pos hε h₂)
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (one_div_pos.mpr d.budget_pos)).filter_mono nhdsWithin_le_nhds]
    with p hp hu hc
  have hl := d.lower hp hu hc
  rwa [rains_identity hp hu,mul_div_cancel_right₀ _ h₂.ne'] at hl

/-- Theorem 4 part 2, with an explicit little-o remainder. -/
theorem low_noise {a b : ℝ} (h : Params a b) (he : rootEq a = log 3)
    (hβ : beta a b < b) :
    ∃ e : ℝ → ℝ, e =o[𝓝[>] (0:ℝ)] (fun p => p) ∧
      ∀ p, 1 - binaryEntropy p - objective a b*p + e p ≤ D p := by
  let e (p : ℝ) := min 0 (D p - (1 - binaryEntropy p - objective a b*p))
  refine ⟨e,?_,fun p => ?_⟩
  · rw [isLittleO_iff]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin,low_noise_forall h he hβ hε] with p hp hl
    have hp' : 0 < p := hp
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp',abs_le]
    unfold e
    constructor
    · exact le_min (by nlinarith) (by linarith)
    exact (min_le_left _ _).trans (by positivity)
  unfold e
  linarith only [min_le_right 0 (D p - (1 - binaryEntropy p - objective a b*p))]

/-- All three parts with the finite verification of the bracket separated. -/
theorem theorem_four {l u : ℝ} (h : Bracket l u) :
    ∃ a b : ℝ, Params a b ∧ rootEq a = log 3 ∧
      1.5081533007185 < a^2 ∧ a^2 < 1.5081533007186 ∧
      0.1650400303175 < objective a b ∧ objective a b < 0.1650400303180 ∧
      9.6035 < (log 3/log 2)/objective a b ∧
      (∃ e : ℝ → ℝ, e =o[𝓝[>] (0:ℝ)] (fun p => p) ∧
        ∀ p, 1 - binaryEntropy p - objective a b*p + e p ≤ D p) ∧
      Admissible (nu a b) ∧ (∫ c, expense c ∂nu a b)/log 2 = objective a b ∧
      (∫ x, target x ∂sigma a b)/log 2 = objective a b ∧
      IsLeast objectives (objective a b) := by
  obtain ⟨a,ha,he,hx⟩ := root_exists h
  obtain ⟨hl,hu,hr,hβ⟩ := h.box _ _ ha hx
  exact ⟨_,_,ha,he,h.lo.trans_le hx.1,hx.2.trans_lt h.hi,hl,hu,hr,low_noise ha he hβ,
    strong_duality ha he hβ⟩

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.rains_identity, ``Carleman.low_noise_forall, ``Carleman.low_noise, ``Carleman.theorem_four] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
