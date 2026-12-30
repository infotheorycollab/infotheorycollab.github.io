import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GrowthLimit
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BranchTransfer

/-! Sum the uniform signed asymptotics over an infinite family, permitting zero initial terms and any exponentially bounded remainder. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter Gevrey
open scoped Topology

variable {w f : ℕ → ℝ} {P : ℕ → ℕ → ℝ} {a b C K : ℝ}

/-- Coefficients indexed by order and length. At a length omitted from the sum the weight and coefficients vanish. -/
def LogFamily (P : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (a C : ℝ) :=
  ∀ k, (w k = 0 ∧ ∀ m, P m k = 0) ∨
    ∃ M L : ℂ → ℂ, DiskBound M 2 C ∧ DiskBound L 2 C ∧ a ≤ (M (-1)).re ∧
      ∀ m, P m k = massTerm w m k * signedCoeff (M*branch+L) m

theorem LogFamily.compare (h : LogFamily P w a C) (hw : RegularWeight w b)
    (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ k,
      (a/2)/(m:ℝ)^2 * massTerm w m k ≤ P m k ∧
      P m k ≤ (C+a/2)/(m:ℝ)^2 * massTerm w m k := by
  filter_upwards [branch_transfer ha C,eventually_gt_atTop (0:ℕ)] with m hm hn k
  have hp : 0 < (m:ℝ)^2 := by positivity
  rcases h k with ⟨hz,hk⟩|⟨M,L,hM,hL,he,hk⟩
  · simp [hk,massTerm,hz,zero_pow hn.ne']
  have ht : 0 ≤ massTerm w m k := by
    have := hw.nonneg k
    unfold massTerm
    positivity
  have hu := hm M L hM hL he
  rw [hk,mul_comm (massTerm w m k)]
  exact ⟨mul_le_mul_of_nonneg_right ((div_le_iff₀' hp).mpr hu.1) ht,
    mul_le_mul_of_nonneg_right ((le_div_iff₀' hp).mpr hu.2) ht⟩

theorem LogFamily.growth (h : LogFamily P w a C) (hw : RegularWeight w b)
    (ha : 0 < a) (hc : 0 ≤ C)
    (he : ∀ᶠ m : ℕ in atTop, |f m - ∑' k, P m k| ≤ K^m) :
    (∀ᶠ m : ℕ in atTop, 0 < f m) ∧
    Tendsto (normalizedRoot f) atTop (𝓝 (b/(exp 1*log 2))) := by
  refine hw.transfer (K:=K) (half_pos ha) (show 0 < C+a/2 by positivity) ?_
  filter_upwards [h.compare hw ha,he,eventually_ge_atTop (1:ℕ)] with m hm hu hn
  have hs := hw.exists_sum hn
  have hl := hs.mul_left (a/2/(m:ℝ)^2)
  have hr := hs.mul_left ((C+a/2)/(m:ℝ)^2)
  have ht : Summable (P m) := by
    apply Summable.of_nonneg_of_le _ (fun k => (hm k).2) hr
    intro k
    have := hw.nonneg k
    exact le_trans (by unfold massTerm; positivity) (hm k).1
  have h₁ := hl.tsum_le_tsum (fun k => (hm k).1) ht
  have h₂ := ht.tsum_le_tsum (fun k => (hm k).2) hr
  rw [tsum_mul_left] at h₁ h₂
  unfold weightedMoment
  constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2]

open Lean in
run_cmd do
  for nm in #[``LogFamily.compare,``LogFamily.growth] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
