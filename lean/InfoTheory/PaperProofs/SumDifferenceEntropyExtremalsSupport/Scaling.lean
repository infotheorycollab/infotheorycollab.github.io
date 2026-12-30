import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.TailBounds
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

theorem scaling (q : Weight) {H Δ D : ℕ → ℝ} {x : ℝ}
    (hh : Tendsto H atTop atTop)
    (hd : Tendsto (fun n => Δ n / H n) atTop (𝓝 x))
    (he : ∀ n, D n - baseTerm q (H n) (Δ n) ∈ Set.Icc (F q) (F q + 3*log 2)) :
    Tendsto (fun n => D n / H n) atTop (𝓝 (baseTerm q 1 x)) := by
  have h₀ := hh.eventually (eventually_gt_atTop 0)
  have hl (a : ℝ) : Tendsto (fun n => a/H n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hh
  have herr : Tendsto (fun n => (D n - baseTerm q (H n) (Δ n))/H n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl (F q)) (hl (F q + 3*log 2)) ?_ ?_
    · exact h₀.mono fun n hn => div_le_div_of_nonneg_right (he n).1 hn.le
    · exact h₀.mono fun n hn => div_le_div_of_nonneg_right (he n).2 hn.le
  have hb : Tendsto (fun n => baseTerm q 1 (Δ n/H n)) atTop (𝓝 (baseTerm q 1 x)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hd)
  have h := herr.add hb
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [h₀] with n hn
  simp only [baseTerm]
  field_simp
  ring

open Lean in
run_cmd do
  for n in #[``scaling] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
