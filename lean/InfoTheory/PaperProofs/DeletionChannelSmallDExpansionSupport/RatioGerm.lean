import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.OutputRatio
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.OutputDisk

/-! At zero every normalized output coefficient equals one. The continued coefficients are real on the whole real parameter axis and analytic on a common germ. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter
open scoped Topology ComplexConjugate

variable {T : ℂ → ℂ}

theorem raw_at_identity (a : ℝ) (t : ℂ) (n : ℕ) :
    rawC a t 0 (n+1) = affine a t n := by
  unfold rawC
  rw [tsum_eq_single n]
  · simp [rawCTerm]
  intro k hk
  rcases lt_or_gt_of_ne hk with h|h
  · exact raw_zeroC k (n+1) (by omega)
  simp [rawCTerm,show k-n ≠ 0 by omega]

theorem ratio_zero (hz : T 0 = 0) (n : ℕ) : ratio T n 0 = 1 := by
  rw [ratio,outputC,hz]
  simp only [raw_at_identity,raw_at_zero,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),
    sub_zero,div_one,affine,mul_one]
  change (((1/2:ℝ)^(n+1):ℝ):ℂ) * (2:ℂ)^(n+1) = 1
  push_cast
  rw [← mul_pow]
  norm_num

theorem output_axis (a t d : ℝ) (n : ℕ) :
    conj (outputC a t d n) = outputC a t d n := by
  have he (i) : conj (rawC a t d i) = rawC a t d i := by
    simp [rawC,Complex.conj_tsum,rawCTerm,affine]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [outputC]
    have hi (k : Fin n) := ih k.val k.isLt
    simp only [map_div₀,map_add,map_mul,map_sum,map_sub,map_one,map_pow,he,hi]

theorem ratio_germ (ha : AnalyticAt ℂ T 0) (hz : T 0 = 0) :
    ∀ᶠ z : ℂ in 𝓝 0, ∀ n, AnalyticAt ℂ (ratio T n) z := by
  obtain ⟨δ,b,h⟩ := disk_exists ha hz (by norm_num : (1:ℝ) < 3/2) (by norm_num)
  obtain ⟨r,hr⟩ := h.shrink center
  have ho : IsOpen (region r) := isOpen_lt continuous_norm continuous_const
  filter_upwards [ho.mem_nhds (by simpa [region] using hr.rad : (0:ℂ) ∈ region r)] with z hZ n
  exact ((hr.analytic_output n).analyticAt (ho.mem_nhds hZ)).mul analyticAt_const

open Lean in
run_cmd do
  for nm in #[``raw_at_identity,``ratio_zero,``output_axis,``ratio_germ] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
