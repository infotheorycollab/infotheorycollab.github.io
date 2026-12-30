import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.NumericRate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open Set

/-- NUMERIC. Only four finite score checks use interval arithmetic. -/
def TableInputs :=
  Certified (9/40) 0.00008049631971 (by constructor <;> norm_num) ∧
  Certified (91/400) 0.0002279795897 (by constructor <;> norm_num) ∧
  Certified (231/1000) 0.00003142222038 (by constructor <;> norm_num) ∧
  Certified (467/2000) 0.0000004530488119 (by constructor <;> norm_num)

def Benchmark (r side joint : ℝ) :=
  ∀ (p : ℝ) (hp : p ∈ Icc 0 (1/4 : ℝ)), p ≤ r →
    side ≤ (depol p hp).Qss ∧ joint ≤ ((depol p hp).tensor damping).Q

lemma bench_of_score (s : SSW) {r lo side joint : ℝ} {hr : r ∈ Icc 0 (1/4 : ℝ)}
    (h : Certified r lo hr) (hlo : 0 < lo) (hs : side ≤ lo / 2) (hj : joint ≤ lo / 512) :
    Benchmark r side joint := by
  intro p hp hpr
  obtain ⟨h₁,h₂⟩ := numeric_rate s hp hr hpr hlo h
  exact ⟨hs.trans h₁,hj.trans h₂⟩

theorem benchmarks (s : SSW) (h : TableInputs) :
    Benchmark (9/40) (0.00008049631971/2) 0.0000001572193 ∧
    Benchmark (91/400) (0.0002279795897/2) 0.0000004452726 ∧
    Benchmark (231/1000) (0.00003142222038/2) 0.00000006137152 ∧
    Benchmark (467/2000) 0.0000002265244 0.0000000008848609 := by
  exact ⟨bench_of_score s h.1 (by norm_num) le_rfl (by norm_num),
    bench_of_score s h.2.1 (by norm_num) le_rfl (by norm_num),
    bench_of_score s h.2.2.1 (by norm_num) le_rfl (by norm_num),
    bench_of_score s h.2.2.2 (by norm_num) (by norm_num) (by norm_num)⟩

open Lean in
run_cmd do
  for n in #[``TableInputs, ``Benchmark, ``bench_of_score, ``benchmarks] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
