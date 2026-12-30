import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Scaling
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Ratio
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

theorem spike_limit (q : Weight) (hq : 0 < q.val) (hq' : q.val < 1)
    {R : ℕ → GroupPMF G} (hr : ∀ n, (R n).HasFiniteEntropy)
    (hz : ∀ n, (R n).pmf 0 = 0)
    (hh : Tendsto (fun n => (R n).entropy) atTop atTop)
    (ha : Tendsto (fun n => plus (R n)/(R n).entropy) atTop (𝓝 1))
    (hb : Tendsto (fun n => minus (R n)/(R n).entropy) atTop (𝓝 (1/cmax ℤ))) :
    Tendsto (fun n => rho (spike q (R n))) atTop (𝓝 (1/(1-q.val*K ℤ))) := by
  have h₁ := scaling q (D := fun n => plus (spike q (R n))) hh ha
    (fun n => (tail_bounds q (hr n) (hz n)).1)
  have h₂ := scaling q (D := fun n => minus (spike q (R n))) hh hb
    (fun n => (tail_bounds q (hr n) (hz n)).2)
  have e₁ : baseTerm q 1 1 = q.val := by unfold baseTerm; ring
  have e₂ : baseTerm q 1 (1/cmax ℤ) = q.val*(1-q.val*K ℤ) := by unfold baseTerm K; ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  have hu : 0 < 1-q.val*K ℤ :=
    sub_pos.mpr ((mul_le_of_le_one_right hq.le K_bounds.2.le).trans_lt hq')
  have h := h₁.div h₂ (mul_pos hq hu).ne'
  rw [show q.val/(q.val*(1-q.val*K ℤ)) = 1/(1-q.val*K ℤ) by field_simp] at h
  apply h.congr'
  filter_upwards [hh.eventually (eventually_gt_atTop 0)] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

open Lean in
run_cmd do
  for n in #[``spike_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
