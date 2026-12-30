import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.SpikeLimit
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Center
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

def spectrum (G : Type) [AddCommGroup G] (q : Weight) : Set ℝ :=
  {r | ∃ P : GroupPMF G, AtMass q P ∧ r = rho P}

theorem spike_max (q : Weight) {R : GroupPMF G} (hr : R.HasFiniteEntropy)
    (hz : R.pmf 0 = 0) (hm : ∀ x, q.val*R.pmf x ≤ 1-q.val) : AtMass q (spike q R) := by
  have h : (spike q R).pmf 0 = 1-q.val := by simp [spike,mix,dirac,hz]
  refine ⟨mix_finite _ origin_finite hr,⟨0,h⟩,fun x => ?_⟩
  by_cases hx : x = 0
  · exact hx.symm ▸ h.le
  simpa [spike,mix,dirac,hx] using hm x

theorem spectrum_le (q : Weight) (hq : 0 < q.val) (hq' : q.val < 1)
    {R : ℕ → GroupPMF G} (hr : ∀ n, (R n).HasFiniteEntropy)
    (hz : ∀ n, (R n).pmf 0 = 0)
    (hh : Tendsto (fun n => (R n).entropy) atTop atTop)
    (ha : Tendsto (fun n => plus (R n)/(R n).entropy) atTop (𝓝 1))
    (hb : Tendsto (fun n => minus (R n)/(R n).entropy) atTop (𝓝 (1/cmax ℤ)))
    (hw : ∀ᶠ n in atTop, ∀ x, q.val*(R n).pmf x ≤ 1-q.val)
    {u : ℝ} (hu : u ∈ upperBounds (spectrum G q)) :
    1/(1-q.val*K ℤ) ≤ u := by
  apply le_of_tendsto (spike_limit q hq hq' hr hz hh ha hb)
  filter_upwards [hw] with n hn
  exact hu (show rho (spike q (R n)) ∈ spectrum G q from
    ⟨_,spike_max q (hr n) (hz n) hn,rfl⟩)

open Lean in
run_cmd do
  for n in #[``spectrum, ``spike_max, ``spectrum_le] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
