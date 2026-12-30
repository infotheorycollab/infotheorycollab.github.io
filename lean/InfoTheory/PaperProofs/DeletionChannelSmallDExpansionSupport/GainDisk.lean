import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainOutput

/-! Uniform geometric output bounds in every spatial disk of radius below two. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Filter
open scoped Topology

variable {a : Direction} {T : ℂ → ℂ} {δ R b : ℝ}

theorem SafePath.nonneg (h : SafePath a T δ R b) : 0 ≤ size a b := by
  have := h.pos
  exact tsum_nonneg (fun n => by unfold rowMajor; positivity)

theorem SafePath.conv_le (h : SafePath a T δ R b) (z : ℂ) (hz : z ∈ region δ)
    (n : ℕ) (ih : ∀ k < n, ‖outputC a (T z) z k‖ * R^(k+1) ≤ 2 * size a b) :
    ‖∑ k : Fin n, rawC a (T z) z (n-k.val) * outputC a (T z) z k.val‖ * R^(n+1)
      ≤ size a b * (2 * size a b) := by
  let r := rawC a (T z) z
  let q := outputC a (T z) z
  let f := fun k => ‖r k‖ * R^k
  have hr : 0 ≤ R := zero_le_one.trans h.lower.le
  have hc := h.nonneg
  have hh : (∑ k ∈ range n, f (n-k)) ≤ size a b := by
    refine le_trans ?_ (h.weighted a z hz (n+1))
    change _ ≤ ∑ k ∈ range (n+1), f k
    rw [← sum_range_reflect f, Nat.add_sub_cancel, sum_range_succ]
    exact le_add_of_nonneg_right (by unfold f; positivity)
  rw [Fin.sum_univ_eq_sum_range (fun k => r (n-k)*q k)]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ R^(n+1))).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity)))
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro k hk
  have hk' := mem_range.mp hk
  rw [norm_mul,show n+1 = n-k+(k+1) by omega,pow_add]
  calc
    _ = f (n-k) * (‖q k‖*R^(k+1)) := by unfold f; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ih k hk') (by unfold f; positivity)

theorem SafePath.output_le (h : SafePath a T δ R b) (z : ℂ) (hz : z ∈ region δ) (n : ℕ) :
    ‖outputC a (T z) z n‖ * R^(n+1) ≤ 2 * size a b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let r := rawC a (T z) z
    let S := ∑ k : Fin n, r (n-k.val) * outputC a (T z) z k.val
    have hr : 0 ≤ R := zero_le_one.trans h.lower.le
    have hc := h.nonneg
    have hd : 3/4 ≤ ‖1-r 0^2‖ := h.denominator z hz
    rw [outputC]
    rw [norm_div,div_mul_eq_mul_div]
    apply (div_le_iff₀ (by linarith : 0 < ‖1-r 0^2‖)).mpr
    refine (mul_le_mul_of_nonneg_right (norm_add_le (r (n+1)) (r 0*S))
      (by positivity : 0 ≤ R^(n+1))).trans ?_
    rw [add_mul,norm_mul,mul_assoc ‖r 0‖]
    refine (add_le_add (h.coeff a z hz (n+1)) (mul_le_mul_of_nonneg_left
      (h.conv_le z hz n ih) (norm_nonneg (r 0)))).trans ?_
    change size a b + ‖r 0‖ * (size a b * (2 * size a b)) ≤ 2 * size a b * ‖1-r 0^2‖
    rw [← mul_assoc]
    have hcost : ‖r 0‖ * size a b ≤ 1/4 := h.cost z hz
    nlinarith [mul_le_mul_of_nonneg_right hcost hc,mul_le_mul_of_nonneg_right hd hc]


theorem disk_exists (ht : AnalyticAt ℂ T 0) (hz : T 0 = 0) (hr : 1 < R) (hu : R < 2) :
    ∃ δ b, DiskPath T δ R b := by
  let b := (R+2)/4
  have hp : R < 2*b := by unfold b; linarith
  have hc : ContinuousAt (fun z : ℂ => ‖1-z‖*R+‖z‖) 0 := by fun_prop
  have hm : ∀ᶠ z : ℂ in 𝓝 0, ‖1-z‖*R+‖z‖ < 2*b :=
    hc.eventually (gt_mem_nhds (by simpa using hp))
  have hs : ∀ᶠ z : ℂ in 𝓝 0, ‖T z‖ < 1 :=
    ht.continuousAt.norm.eventually (gt_mem_nhds (by simp [hz]))
  obtain ⟨r,hr',he⟩ := Metric.mem_nhds_iff.mp (ht.eventually_analyticAt.and (hs.and hm))
  have hk (z : ℂ) (h : z ∈ region r) := he (show z ∈ Metric.ball (0:ℂ) r by
    simpa using (show ‖z‖ < r from h))
  exact ⟨r,b,hr',hr,by unfold b; linarith,by unfold b; linarith,
    fun z h => (hk z h).1.differentiableAt.differentiableWithinAt,
    fun z h => (hk z h).2.1.le,fun z h => (hk z h).2.2.le⟩

theorem raw_at_zero (a : Direction) (t : ℂ) : rawC a t 0 0 = 0 := by
  simp [rawC,rawCTerm]

theorem DiskPath.shrink (a : Direction) (h : DiskPath T δ R b) : ∃ r, SafePath a T r R b := by
  have hc := ((h.raw_diff a 0).differentiableAt (show region δ ∈ 𝓝 0 from
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using h.rad))).continuousAt.norm
  have hs : ∀ᶠ z in 𝓝 (0:ℂ), ‖rawC a (T z) z 0‖ < 1/2 :=
    hc.eventually (gt_mem_nhds (by norm_num [raw_at_zero]))
  have hm : ∀ᶠ z in 𝓝 (0:ℂ), ‖rawC a (T z) z 0‖ * size a b < 1/4 :=
    (hc.mul continuousAt_const).eventually (gt_mem_nhds (by norm_num [raw_at_zero]))
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (hs.and hm)
  have hk (z : ℂ) (hz : z ∈ region (min r δ)) := he (show z ∈ Metric.ball (0:ℂ) r by
    simpa using (lt_min_iff.mp (show ‖z‖ < min r δ from hz)).1)
  have hu : region (min r δ) ⊆ region δ :=
    fun _ hz => (lt_min_iff.mp (show _ < min r δ from hz)).2
  exact ⟨min r δ,⟨lt_min hr h.rad,h.lower,h.pos,h.upper,h.analytic.mono hu,
    fun z hz => h.small z (hu hz),fun z hz => h.target z (hu hz)⟩,
    fun z hz => (hk z hz).1.le,fun z hz => (hk z hz).2.le⟩



open Lean in
run_cmd do
  for nm in #[``SafePath.nonneg,``SafePath.conv_le,``SafePath.output_le,``disk_exists,``raw_at_zero,``DiskPath.shrink] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
