import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.StationaryExtension
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TermLimit

/-! Select one holomorphic version for every finite cylinder and shrink the parameter disk once to keep the common normalizer nonzero. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Renewal Filter
open scoped Topology
variable {v : ℂ → ℕ → ℂ} {τ : ℝ}

theorem Envelope.radius (h : Envelope v τ ρ) (ht : 0 < τ)
    {p : RunLaw} (hm : Matches v 0 p) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ τ ∧ ∀ t, ‖t‖ < δ → 1 ≤ ‖normalizer v t‖ := by
  have hs : Summable p.tail := by
    have hb (k) := h.suffix.bound 0 (by simpa using ht) k
    apply Summable.of_nonneg_of_le (fun k => (p.tail_unit k).1) _
      ((summable_geometric_of_lt_one rho_pos.le rho_lt).mul_left (3*ρ))
    intro k
    have hh := hb k
    rwa [suffix_real hm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.tail_unit k).1] at hh
  have hv : 1 ≤ ∑' k, p.tail k :=
    p.tail_zero.ge.trans (hs.le_tsum 0 fun k _ => (p.tail_unit k).1)
  have hz : 1 < ‖normalizer v 0‖ := by
    rw [normalizer,second_suffix_real hm]
    simp only [Nat.add_zero,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < ∑' k, p.tail k)]
    linarith
  have hc := (h.norm_diff.differentiableAt (show region τ ∈ 𝓝 0 from
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using ht))).continuousAt.norm
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (hc (lt_mem_nhds hz))
  refine ⟨min r τ,lt_min hr ht,min_le_right _ _,?_⟩
  intro t ht'
  exact le_of_lt (he (show t ∈ Metric.ball (0:ℂ) r by simpa using ht'.trans_le (min_le_left _ _)))

theorem Envelope.select (h : Envelope v τ ρ) (ht : 0 < τ)
    {p : RunLaw} (hm : Matches v 0 p) :
    ∃ δ : ℝ, ∃ W, Family W δ 18 ∧
      ∀ t p X μ, Matches v t p → Residual X p μ → W t = cylinders X := by
  obtain ⟨δ,hδ,he,hn⟩ := h.radius ht hm
  have hh (w) := stationary_extension (h.restrict he) hn w
  unfold Extends at hh
  choose f hf hb hc using hh
  refine ⟨δ,fun t w => f w t,⟨hδ,by norm_num,hf,?_⟩,?_⟩
  · intro t h₁ w
    refine (hb w t h₁).trans ?_
    have hp : ρ ≤ exp (1/10000)/2 := by unfold ρ; linarith [add_one_le_exp (1/10000)]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rho_pos.le hp w.length)
      (show (0:ℝ) ≤ 18 by norm_num)
    rwa [div_pow,← exp_nat_mul,show (w.length:ℝ)*(1/10000) = w.length/10000 by ring,← mul_div_assoc] at hh
  · intro t q X μ hq hx
    exact funext fun w => hc w t q X μ hq hx

open Lean in
run_cmd do
  for nm in #[``Envelope.radius,``Envelope.select] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
