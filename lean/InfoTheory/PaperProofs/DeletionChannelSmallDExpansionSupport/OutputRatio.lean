import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RawLower
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.OutputDisk

/-! Normalize by the fair run law. Reciprocal lower and upper envelopes share any fixed geometric base sufficiently close to one on a sufficiently small interval. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter
open Set hiding center
open scoped Topology

def ratio (T : ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  outputC center (T z) z n * (2:ℂ)^(n+1)

variable {T : ℂ → ℂ} {δ L b K d t μ ν : ℝ} {p q : RunLaw} {X : StationaryLaw}

theorem choose_base (J : ℕ) : ∃ L : ℝ, 1 < L ∧ L < 2 ∧ L^(2*J+2) < 2 := by
  have hc : ContinuousAt (fun x : ℝ => x^(2*J+2)) 1 := by fun_prop
  have hh : ∀ᶠ x : ℝ in 𝓝[>] 1, x^(2*J+2) < 2 :=
    hc.continuousWithinAt.eventually (gt_mem_nhds (by norm_num))
  have hu : ∀ᶠ x : ℝ in 𝓝[>] 1, x < 2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (1:ℝ) < 2))
  have hl : ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x := self_mem_nhdsWithin
  exact (hl.and (hu.and hh)).exists

theorem ratio_real (ht : T d = (t:ℂ)) (hm : Matches (affine center) t p)
    (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hq : Residual (X.thinned hd hu) q ν) (n : ℕ) :
    ratio T n d = ((q.mass n * 2^(n+1):ℝ):ℂ) := by
  rw [ratio,ht,output_real hm h hd hu hq]
  push_cast
  rfl

theorem ratio_lower (ht : T d = (t:ℂ)) (hm : Matches (affine center) t p)
    (ht' : 0 ≤ t) (hs : t * exp (center-1) ≤ 1/2)
    (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hq : Residual (X.thinned hd hu) q ν)
    (hk : 2 ≤ K) (hl : 1 ≤ L) (hb : 1 ≤ L*(1-d)) (n : ℕ) :
    1 ≤ K*L^(n+1)*(ratio T n d).re := by
  rw [ratio_real ht hm h hd hu hq,Complex.ofReal_re]
  have he := affine_lower hm ht' hs h hd hu hq n
  have hp : 0 ≤ K := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (by positivity : (0:ℝ) ≤ 2^(n+1))) (show 0 ≤ K*L^(n+1) by positivity))
  refine (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ K*(1/2))
    (one_le_pow₀ (n:=n+1) hb)).trans_eq ?_
  rw [mul_assoc (1/2:ℝ) (((1-d)/2)^(n+1)),← mul_pow,
    show (1-d)/2*2 = 1-d by ring,mul_pow]
  ring

theorem SafePath.ratio_upper (h : SafePath center T δ (2/L) b)
    (hk : 2*size center b ≤ K) (hl : 1 ≤ L)
    (n : ℕ) (z : ℂ) (hz : z ∈ region δ) : ‖ratio T n z‖ ≤ K*L^(n+1) := by
  have hp : 0 < L := by linarith
  rw [ratio,norm_mul,norm_pow,Complex.norm_ofNat]
  have hh := (h.output_le z hz n).trans hk
  rwa [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos hp _)] at hh

open Lean in
run_cmd do
  for nm in #[``choose_base,``ratio_real,``ratio_lower,``SafePath.ratio_upper] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
