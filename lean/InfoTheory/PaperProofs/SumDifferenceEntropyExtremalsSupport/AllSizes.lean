import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Affine
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Record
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


theorem finite_infimum (s : Bool) :
    IsGLB {r : ℝ | ∃ P : GroupPMF ℤ, P.HasFiniteSupport ∧ 0 < increment s P ∧
      increment (!s) P / increment s P = r} (opposite s) := by
  constructor
  · rintro _ ⟨P,hp,hd,rfl⟩
    exact (le_div_iff₀ hd).mpr (opposite_le (P.hasFiniteEntropy_of_finite_support hp) s)
  intro v hv
  by_contra! h
  obtain ⟨P,hp,hd,he⟩ := approx_ratio s h
  have h₀ : v ≤ increment (!s) P / increment s P := hv ⟨P,hp,hd,rfl⟩
  exact he.not_ge (by rw [mul_comm]; exact (le_div_iff₀ hd).mp h₀)

theorem Achieves.all_sizes {s : Bool} {V W : ℝ} (h : Achieves s V W) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, Nonempty (Witness s N (ε N) V W) := by
  let good (N k : ℕ) := Nonempty (Witness s N (tol k) V W)
  let m (N : ℕ) := Nat.findGreatest (good N) N
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b,h _ (tol_pos b)] with N hn hb
    exact Nat.le_findGreatest (P := good N) hn hb
  refine ⟨tol ∘ m,tol_zero.comp hm,?_⟩
  filter_upwards [h _ (tol_pos 0)] with N hn
  exact Nat.findGreatest_spec (P := good N) (Nat.zero_le N) hn

open Lean in
run_cmd do
  for n in #[``finite_infimum, ``Achieves.all_sizes] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
