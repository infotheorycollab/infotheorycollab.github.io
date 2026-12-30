import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainDisk
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainLaw
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.EntropyWindow

/-! Bound the normalized output masses and their reciprocals to any fixed finite regularity order. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Metric Filter
open Set hiding center
open scoped Topology
open Singular (output_lower choose_base KLBounds)

def ratio (a : Direction) (n : ℕ) (z : ℂ) := outputC a z z n * (2:ℂ)^(n+1)

variable {a : Direction} {δ L b K d μ ν : ℝ} {p q : RunLaw} {X : StationaryLaw}

theorem ratio_real (hm : Matches (tiltScore a.val) d p)
    (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hq : Residual (X.thinned hd hu) q ν) (n : ℕ) :
    ratio a n d = ((q.mass n * 2^(n+1):ℝ):ℂ) := by
  rw [ratio,output_real hm h hd hu hq]
  push_cast
  rfl

theorem tilted_lower (hm : Matches (tiltScore a.val) d p)
    (hs : ∀ k, 1/2 ≤ 1+d*(centered center k+d*a.val k))
    (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hq : Residual (X.thinned hd hu) q ν) (k : ℕ) :
    (1/2:ℝ)*((1-d)/2)^(k+1) ≤ q.mass k := by
  have he : p.mass k = fairRun.mass k * (1+d*(centered center k+d*a.val k)) := by
    apply Complex.ofReal_injective
    simpa [tiltScore] using (hm k).symm
  refine le_trans ?_ (output_lower h hd hu hq k)
  rw [show (1-d)/2 = (1/2:ℝ)*(1-d) by ring,mul_pow,← mul_assoc,he,mul_comm (1/2:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sub_nonneg.mpr hu.le) _)
  exact mul_le_mul_of_nonneg_left (hs k) (fairRun.nonneg k)

theorem ratio_lower (hm : Matches (tiltScore a.val) d p)
    (hs : ∀ k, 1/2 ≤ 1+d*(centered center k+d*a.val k))
    (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hq : Residual (X.thinned hd hu) q ν)
    (hk : 2 ≤ K) (hl : 1 ≤ L) (hb : 1 ≤ L*(1-d)) (n : ℕ) :
    1 ≤ K*L^(n+1)*(ratio a n d).re := by
  rw [ratio_real hm h hd hu hq,Complex.ofReal_re]
  have he := tilted_lower hm hs h hd hu hq n
  have hp : 0 ≤ K := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (by positivity : (0:ℝ) ≤ 2^(n+1))) (show 0 ≤ K*L^(n+1) by positivity))
  refine (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ K*(1/2))
    (one_le_pow₀ (n:=n+1) hb)).trans_eq ?_
  rw [mul_assoc (1/2:ℝ) (((1-d)/2)^(n+1)),← mul_pow,
    show (1-d)/2*2 = 1-d by ring,mul_pow]
  ring

theorem SafePath.ratio_upper (h : SafePath a id δ (2/L) b)
    (hk : 2*size a b ≤ K) (hl : 1 ≤ L)
    (n : ℕ) (z : ℂ) (hz : z ∈ region δ) : ‖ratio a n z‖ ≤ K*L^(n+1) := by
  have hp : 0 < L := by linarith
  rw [ratio,norm_mul,norm_pow,Complex.norm_ofNat]
  have hh := (h.output_le z hz n).trans hk
  rwa [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos hp _)] at hh



theorem regularity (ha : Admissible a.val) (J : ℕ) :
    ∃ r K L ε : ℝ, 0 < r ∧ KLBounds (ratio a) (Icc 0 r) J K L ε := by
  obtain ⟨L,hL,hU,hJ⟩ := choose_base J
  have hpL : 0 < L := by linarith
  obtain ⟨u,b,hs⟩ := disk_exists (T:=id) analyticAt_id rfl
    (by rw [lt_div_iff₀ hpL]; linarith : 1 < 2/L) (by rw [div_lt_iff₀ hpL]; linarith)
  obtain ⟨δ,hd⟩ := hs.shrink a
  have hg : ∀ᶠ x in 𝓝 (0:ℝ), 1 < L*(1-x) :=
    (show ContinuousAt (fun x : ℝ => L*(1-x)) 0 by fun_prop).eventually
      (lt_mem_nhds (by simpa using hL))
  have ht : ∀ᶠ x in 𝓝[≥] (0:ℝ), x < δ/2 ∧
      ∀ K : ℝ, 2 ≤ K → ∀ n, 1 ≤ K*L^(n+1)*(ratio a n x).re := by
    filter_upwards [self_mem_nhdsWithin,ha.lower_bound,ha.exists_input,
      hg.filter_mono nhdsWithin_le_nhds,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hd.rad))] with x hx hl hi hv hu hw
    obtain ⟨X,p,μ,hm,_,hh⟩ := hi
    obtain ⟨q,ν,hq⟩ := hh.output hx hu
    exact ⟨hw,fun K hk n => ratio_lower hm hl hh hx hu hq hk hL.le hv.le n⟩
  obtain ⟨r,hr,hw⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp ht
  let K := max 2 (2*size a b)
  have hk : 2 ≤ K := le_max_left _ _
  have he (x) (hx : x ∈ Icc (0:ℝ) r) : ball (x:ℂ) (δ/2) ⊆ region δ := by
    intro z h
    change ‖z‖ < δ
    have hx' : ‖(x:ℂ)‖ < δ/2 := by simpa [abs_of_nonneg hx.1] using (hw hx).1
    have hu := mem_ball_iff_norm.mp h
    have hn := norm_add_le (z-x) (x:ℂ)
    rw [sub_add_cancel] at hn
    linarith
  refine ⟨r,K,L,δ/2,hr,by linarith,hL.le,half_pos hd.rad,hJ,?_,?_,?_⟩
  · exact fun n x hx => ((hd.analytic_output n).mono (he x hx)).mul_const _
  · exact fun n x hx z hz => hd.ratio_upper (le_max_right _ _) hL.le n z (he x hx hz)
  exact fun n x hx => (hw hx).2 K hk n

open Lean in
run_cmd do
  for nm in #[``ratio_real,``tilted_lower,``ratio_lower,``SafePath.ratio_upper,``regularity] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
