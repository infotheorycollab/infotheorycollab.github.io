import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.BroadCode
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Filter Topology Thinning
namespace Strategy

def scaledRates (x : Point) (a : ℝ) : Point := (a*x.1,a*x.2.1,x.2.2)

theorem fits_padding {r a : ℝ} (hr : 0 ≤ r) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n in atTop, fits (a*r) n (count (k*r) (n/k)) := by
  rcases hr.eq_or_lt with h|h
  · exact Eventually.of_forall fun n => by simp [fits,← h,count]
  filter_upwards [padded_count (mul_nonneg ha.1.le hr) (by nlinarith [ha.2] : a*r < r) k hk]
    with n hn
  refine ⟨hn,fun he => ?_⟩
  have hz : a = 0 := (mul_eq_zero.mp he).resolve_right h.ne'
  exact False.elim (by linarith [ha.1])

theorem scaled_mem {E : ℕ → Experiment} {x : Point}
    (h : ∀ a ∈ Set.Ioo (0:ℝ) 1, scaledRates x a ∈ operational E) :
    x ∈ operational E := by
  have hc : Continuous (scaledRates x) := by unfold scaledRates; fun_prop
  have ht : Tendsto (scaledRates x) (𝓝[Set.Ioo (0:ℝ) 1] 1) (𝓝 x) := by
    have he : scaledRates x 1 = x := by simp [scaledRates]
    simpa only [ContinuousWithinAt,he] using hc.continuousWithinAt
      (x:=1) (s:=Set.Ioo (0:ℝ) 1)
  have hn : NeBot (𝓝[Set.Ioo (0:ℝ) 1] 1) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)];simp)
  apply isClosed_closure.mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact h a ha
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.scaledRates, ``Strategy.fits_padding, ``Strategy.scaled_mem] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
