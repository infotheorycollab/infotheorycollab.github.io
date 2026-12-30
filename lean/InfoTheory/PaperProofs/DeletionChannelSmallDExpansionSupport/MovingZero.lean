import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RootFactor
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SaddleLimit

/-! Uniform convergence to the affine model selects real zero scales with the required reciprocal asymptotics. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

def radial (b : ℝ) (k : ℕ) := (b*k*log k)⁻¹

def zoom (F : ℕ → ℂ → ℂ) (b : ℝ) (k : ℕ) (z : ℂ) :=
  F k ((radial b k:ℂ)*z)

structure AffineLimit (F : ℕ → ℂ → ℂ) (b : ℝ) : Prop where
  pos : 0 < b
  valid : ∀ᶠ k in atTop, RootWindow (zoom F b k) (1/8)
  limit : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ z : ℂ, ‖z‖ ≤ 10 →
    ‖zoom F b k z - (z+1)‖ ≤ ε

variable {F : ℕ → ℂ → ℂ} {b : ℝ}

theorem radial_pos (hb : 0 < b) {k : ℕ} (hk : 1 < k) : 0 < radial b k := by
  have ht : (1:ℝ) < k := by exact_mod_cast hk
  have := log_pos ht
  unfold radial
  positivity

theorem radial_limit (hb : 0 < b) : Tendsto (radial b) atTop (𝓝 0) := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  exact tendsto_inv_atTop_zero.comp ((ht.const_mul_atTop hb).atTop_mul_atTop₀
    (tendsto_log_atTop.comp ht))

theorem AffineLimit.choose_root (h : AffineLimit F b) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 1) ∧
      ∀ᶠ k in atTop, 0 < s k ∧ ∃ H, NearUnit H ∧
        ∀ z : ℂ, zoom F b k (s k*z) = (z+1)*H z := by
  have hh (k : ℕ) : ∃ t : ℝ, RootWindow (zoom F b k) (1/8) →
      0 < t ∧ |t-1| ≤ 1/8 ∧ ∃ H, NearUnit H ∧
        ∀ z : ℂ, zoom F b k (t*z) = (z+1)*H z := by
    by_cases hk : RootWindow (zoom F b k) (1/8)
    · obtain ⟨t,ht⟩ := hk.factor
      exact ⟨t,fun _ => ht⟩
    exact ⟨1,fun h => (hk h).elim⟩
  choose s hs using hh
  refine ⟨s,Metric.tendsto_nhds.mpr ?_,h.valid.mono (fun k hk => ⟨(hs k hk).1,(hs k hk).2.2⟩)⟩
  intro ε he
  filter_upwards [h.valid,h.limit _ (half_pos he)] with k hk hv
  obtain ⟨hp,hu,H,_,hg⟩ := hs k hk
  have hz := hg (-1)
  have ht := hv (-(s k:ℂ)) (by
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    linarith [(abs_le.mp hu).2])
  simp only [mul_neg_one,neg_add_cancel,zero_mul] at hz
  rw [hz,zero_sub,norm_neg,← Complex.ofReal_neg,← Complex.ofReal_one,
    ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs] at ht
  rw [Real.dist_eq,← abs_neg,neg_sub]
  rw [neg_add_eq_sub] at ht
  linarith

open Lean in
run_cmd do
  for nm in #[``radial_pos,``radial_limit,``AffineLimit.choose_root] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
