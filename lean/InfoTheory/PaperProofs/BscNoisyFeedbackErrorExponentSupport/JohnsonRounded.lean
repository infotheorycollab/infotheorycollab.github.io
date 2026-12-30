import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonChoice
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonFloors
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonOverhead

/-! Simultaneous rounding of the slice, its cutoff, and the witness distance. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Real Filter Topology
variable {a u z e R H : ℝ}

def freq (a : ℝ) (n : ℕ) := (index a n:ℝ)/n
def dist (e : ℝ) (n : ℕ) := 2*freq (e/2) n

theorem dist_limit (he : 0 < e) : Tendsto (dist e) atTop (𝓝 e) := by
  have ht := (index_limit (show 0 ≤ e/2 by linarith)).const_mul 2
  rw [show 2*(e/2)=e by ring] at ht
  exact ht

theorem margin_limit (ha : 0 < a) (hu : 0 < u) (he : 0 < e)
    (h₁ : log 2-binEntropy a+binEntropy u+bernCost e (z/(1+z)) < R)
    (h₂ : log 2-log (1+z)-R+bernCost e (z/(1+z)) < H) :
    ∀ᶠ n : ℕ in atTop,
      let D := bernCost (dist e n) (z/(1+z))
      log 2-binEntropy (freq a n)+binEntropy (freq u n)+D+overhead z n/n ≤ R ∧
      log 2-log (1+z)-R+D+overhead z n/n ≤ H := by
  have hA := binEntropy_continuous.continuousAt.tendsto.comp (index_limit ha.le)
  have hU := binEntropy_continuous.continuousAt.tendsto.comp (index_limit hu.le)
  have hD := (bernCost_cont (z/(1+z))).continuousAt.tendsto.comp (dist_limit he)
  have hA' := (((hA.const_sub (log 2)).add hU).add hD).add (overhead_limit z)
  have hB' := (hD.const_add (log 2-log (1+z)-R)).add (overhead_limit z)
  rw [add_zero] at hA' hB'
  filter_upwards [hA'.eventually (gt_mem_nhds h₁),hB'.eventually (gt_mem_nhds h₂)]
    with n hh hh'
  exact ⟨le_of_lt hh,le_of_lt hh'⟩

theorem tilt_limit (ha : 0 < a) (he : 0 < e ∧ e < 1/2)
    (h₀ : 0 < conditionalBias a e) (h₁ : conditionalBias a e < 1)
    (h₂ : z < shellFactor a e) :
    ∀ᶠ n : ℕ in atTop,
      0 < conditionalBias (freq a n) (dist e n) ∧ conditionalBias (freq a n) (dist e n) < 1 ∧
      z < shellFactor (freq a n) (dist e n) := by
  have hd := dist_limit he.1
  have hb := ((index_limit ha.le).sub (hd.div_const 2)).div
    (hd.const_sub 1) (show 1-e ≠ 0 by linarith [he.2])
  have hc := (hb.mul (hb.const_sub 1)).sqrt.const_mul 2
  exact (hb.eventually (lt_mem_nhds h₀)).and
    ((hb.eventually (gt_mem_nhds h₁)).and (hc.eventually (lt_mem_nhds h₂)))

theorem rounded_frequencies (ha : 0 < a ∧ a ≤ 1/2) (hu : 0 < u ∧ u < a)
    (he : 0 < e ∧ e < 1/2) (h₀ : 0 < conditionalBias a e) :
    ∀ᶠ n : ℕ in atTop,
      2*index a n ≤ n ∧ index u n ≤ index a n ∧ index (e/2) n ≤ index a n ∧
      (0 < freq a n ∧ freq a n < 1) ∧ (0 < freq u n ∧ freq u n < 1) ∧
      (0 < dist e n ∧ dist e n < 1) := by
  have h : e/2 < a := sub_pos.mp ((div_pos_iff_of_pos_right
    (show 0 < 1-e by linarith [he.2])).mp h₀)
  have hA := index_limit ha.1.le
  have hU := index_limit hu.1.le
  have hD := dist_limit he.1
  filter_upwards [index_order hu.2 hu.1.le,index_order h (by linarith [he.1]),
    hA.eventually (lt_mem_nhds ha.1),hU.eventually (lt_mem_nhds hu.1),
    hD.eventually (lt_mem_nhds he.1),hD.eventually (gt_mem_nhds (show e<1 by linarith [he.2])),
    hA.eventually (gt_mem_nhds (show a<1 by linarith [ha.2])),
    hU.eventually (gt_mem_nhds (show u<1 by linarith [ha.2,hu.2]))]
    with n hk hr h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨?_,hk.le,hr.le,⟨h₁,h₅⟩,⟨h₂,h₆⟩,h₃,h₄⟩
  have hf : (index a n:ℝ) ≤ a*n := Nat.floor_le (mul_nonneg ha.1.le (Nat.cast_nonneg n))
  have hN : 2*(index a n:ℝ) ≤ n := by
    linarith only [hf,mul_le_mul_of_nonneg_right ha.2 (Nat.cast_nonneg n)]
  exact_mod_cast hN

end
open Lean Elab Command in
run_cmd do
  for result in #[``dist_limit,``margin_limit,``tilt_limit,``rounded_frequencies] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
