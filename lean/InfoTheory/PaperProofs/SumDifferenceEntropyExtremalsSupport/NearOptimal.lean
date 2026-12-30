import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Typical
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Diffuse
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

namespace Typical
variable (T : Typical true)

theorem opposite_lower :
    ∀ᶠ n in atTop, plus (T.law n)/(T.law n).entropy / cmax ℤ ≤
      minus (T.law n)/(T.law n).entropy := by
  have hc : 0 < cmax ℤ := lt_of_lt_of_le zero_lt_one cmax_one
  filter_upwards [T.grows.eventually (eventually_gt_atTop 0)] with n hn
  have h := excess ((T.law n).hasFiniteEntropy_of_finite_support (flat_finite (T.ha n)))
  unfold K at h
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right _ hn.le
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul] at h
  linarith

theorem diffuse (h : Tendsto T.exponent atTop (𝓝 (1+1/cmax ℤ))) : Nonempty Diffuse := by
  have ha : Tendsto (fun n => plus (T.law n)/(T.law n).entropy) atTop (𝓝 1) := T.scale
  refine ⟨⟨T.law,fun n => flat_finite (T.ha n),T.grows,ha,?_,?_⟩⟩
  · have hb := (h.sub_const 1).add T.loss_zero
    rw [add_zero,add_sub_cancel_left] at hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (ha.div_const (cmax ℤ)) hb
      T.opposite_lower T.opposite_bound
  intro ε hε
  filter_upwards [T.large.eventually (eventually_gt_atTop ε⁻¹)] with n hn
  intro x
  simp only [Quasi.law,flat]
  split
  · exact (inv_lt_comm₀ (by exact_mod_cast (T.ha n).card_pos) hε).mpr hn |>.le
  exact hε.le
end Typical

open Lean in
run_cmd do
  for n in #[``Typical.opposite_lower, ``Typical.diffuse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
