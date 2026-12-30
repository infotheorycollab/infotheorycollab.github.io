import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Bottom
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

open Filter
open scoped Topology

theorem scaled_small {f : Weight → ℝ} (C : ℝ)
    (h : ∀ q, Tiny q → |f q| ≤ C*q.val/(ell q)^2) :
    Tendsto (fun q => f q * ell q / q.val) near (𝓝 0) := by
  have hu : Tendsto (fun q => C / ell q) near (𝓝 0) := tendsto_const_nhds.div_atTop ell_top
  have hl := hu.neg
  rw [neg_zero] at hl
  have hb : ∀ᶠ q in near, |f q * ell q / q.val| ≤ C / ell q := by
    filter_upwards [eventually_tiny] with q H
    have hp := H.pos
    have hL := H.lp
    rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos hL]
    have ht := h q H
    field_simp at ht ⊢
    linarith only [ht]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hb.mono (fun _ he => (abs_le.mp he).1)) (hb.mono (fun _ he => (abs_le.mp he).2))

theorem three_improves :
    Tendsto (fun q => (rho (P₂ q) - rho (P₃ q))*ell q/q.val) near (𝓝 (log 2)) := by
  have ht := scaled_small (f := fun q => rho (P₂ q)-rho (P₃ q)-log 2*q.val/ell q)
    160 (fun _ H => (explicit_expansions H).2)
  have h := ht.add_const (log 2)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_tiny] with q H
  have hl := H.lp
  have hp := H.pos
  field_simp
  ring

theorem optimum_improves :
    Tendsto (fun q => (rho (P₂ q) - bottom q)*ell q/q.val) near (𝓝 (log 2)) := by
  have ht := scaled_small (f := fun q => 1-rho (P₂ q)-slope q) 80 (fun _ H => two_ratio H)
  have h := bottom_scaled.sub ht
  rw [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun q => by ring

theorem strictly_improves : ∀ᶠ q in near, rho (P₃ q) < rho (P₂ q) := by
  filter_upwards [eventually_tiny, three_improves.eventually
    (lt_mem_nhds (log_pos (by norm_num : (1:ℝ) < 2)))] with q H h
  rw [lt_div_iff₀ H.pos,zero_mul] at h
  exact sub_pos.mp (pos_of_mul_pos_left h H.lp.le)

open Lean in
run_cmd do
  for n in #[``scaled_small, ``three_improves, ``optimum_improves, ``strictly_improves] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
