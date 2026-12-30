import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BadTrial
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PressureDisk

/-! Approximate the capacity gap in nats by the pressure deficit using finite conditional entropy, uniformly at every large memory scale. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter Spectral
open scoped Topology

def finiteDeficit (L : ℕ) (d : ℝ) (Y : StationaryLaw) :=
  (finitePressure L d).re - ((1-d)*(Y.H (7*L+1)-Y.H (7*L)+Y.mean (V L d))-log 2)

theorem trial_compare :
    ∃ b c C : ℝ, 0 < b ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ d in 𝓝[≥] (0:ℝ), ∃ hd : 0 ≤ d, ∃ hu : d < 1, (∃ X, Source d X) ∧
        ∀ X, Source d X → ∀ L : ℕ, 1000 ≤ L → d ≤ b/(L*log L) →
          |finiteDeficit L d (X.thinned hd hu) - (excess d - stationaryExcess hd hu X)|
            ≤ C*exp (-c*L) := by
  obtain ⟨b,c,C,hb,hc,hC,h⟩ := pressure_disk
  obtain ⟨_,_,_,_,hm⟩ := benchmark_memory
  refine ⟨min b (1/100),min c (1/2000),C+704,by positivity,by positivity,by positivity,?_⟩
  filter_upwards [hm,bad_trial] with d hd' hx
  obtain ⟨hd,hu,he,hy⟩ := hd'
  refine ⟨hd,hu,he,?_⟩
  intro X hX L hL hD
  have hl : (1000:ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0:ℝ) < L := by linarith
  have hg : 1 ≤ log L := by
    rw [← exp_le_exp,exp_log hp]
    linarith [exp_one_lt_three]
  have hj : 0 < (L:ℝ)*log L := mul_pos hp (by linarith)
  have hs : d*L ≤ 1/100 := by
    have hw := ((le_div_iff₀ hj).mp hD).trans (min_le_right _ _)
    linarith [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ d*L)]
  have ha := trial_reward hL hd hu hs X (hx X hX L)
  have hn := (hy X hX).2 (7*L-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 7*L)] at hn
  let u := min c (1/2000)
  have hc' : u ≤ 1/2000 := min_le_right _ _
  have hp' : -(L:ℝ)/2000 ≤ -u*L := by nlinarith
  have hk : (L:ℝ) ≤ (↑(7*L-1:ℕ):ℝ) := by exact_mod_cast (show L ≤ 7*L-1 by omega)
  have ho := (h L hL).2.2.2 d hd (hD.trans
    (div_le_div_of_nonneg_right (min_le_left _ _) hj.le))
  have hv := (Complex.abs_re_le_norm _).trans ho
  rw [Complex.sub_re,Complex.ofReal_re] at hv
  have hv' := hv.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (show u ≤ c from min_le_left _ _)) hp.le)) hC.le)
  have ha' := ha.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hp') (by norm_num))
  have hn' := hn.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (show -(↑(7*L-1:ℕ):ℝ)/8 ≤ -u*L by linarith)) (by norm_num))
  have hh := abs_le.mp hn'
  have hu' := mul_le_mul_of_nonneg_left hh.2 (sub_nonneg.mpr hu.le)
  have hd'' := mul_le_mul_of_nonneg_left hh.1 (sub_nonneg.mpr hu.le)
  unfold finiteDeficit stationaryExcess
  change |_ - _| ≤ (C+704)*exp (-u*L)
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hv').1,(abs_le.mp hv').2,(abs_le.mp ha').1,
    (abs_le.mp ha').2,mul_nonneg hd (exp_pos (-u*L)).le]

open Lean in
run_cmd do
  for nm in #[``trial_compare] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
