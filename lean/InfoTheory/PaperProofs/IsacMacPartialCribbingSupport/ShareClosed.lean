import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TimeBlend
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Filter Topology Set
namespace Strategy
variable {E : ℕ → Experiment} {B : ℝ}

theorem blend_mem (hc : concatenates E B)
    (hne : ∀ n, 0 < n → Nonempty (E n).K ∧ Nonempty (E n).L)
    {x y : Point} (hx : x ∈ base E) (hy : y ∈ base E)
    {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) : blend a x y ∈ operational E := by
  have nn {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ a*u+(1-a)*v :=
    add_nonneg (mul_nonneg ha.1.le hu) (mul_nonneg (sub_nonneg.mpr ha.2.le) hv)
  refine scaled_mem fun t ht => attainable_mem (broad_attains _ _ B
    (mul_nonneg ht.1.le (nn hx.1 hy.1)) (mul_nonneg ht.1.le (nn hx.2.1 hy.2.1))
    (nn hx.2.2.1 hy.2.2.1) (nn hx.2.2.2.1 hy.2.2.2.1)
    (blend_broad hc (base_attainable hx) (base_attainable hy) ha ht)) hne

theorem sharing (hc : concatenates E B)
    (hne : ∀ n, 0 < n → Nonempty (E n).K ∧ Nonempty (E n).L) :
    Convex ℝ (operational E) := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with h|h
  · subst a
    simp only [zero_add] at hab
    simpa [hab] using hy
  rcases hb.eq_or_lt with k|k
  · subst b
    simp only [add_zero] at hab
    simpa [hab] using hx
  have ht : a ∈ Set.Ioo (0:ℝ) 1 := ⟨h,by linarith⟩
  have he : a • x + b • y = blend a x y := by
    rw [show b = 1-a by linarith]
    rfl
  rw [he]
  have hs : IsClosed (operational E) := isClosed_closure
  have h₁ (u : Point) (hu : u ∈ base E) : blend a u y ∈ operational E := by
    have hv : Continuous (blend a u) := by unfold blend; fun_prop
    exact closure_minimal (s:=base E) (t:=blend a u ⁻¹' operational E)
      (fun _ hz => blend_mem hc hne hu hz ht) (hs.preimage hv) hy
  have hv : Continuous (fun u => blend a u y) := by unfold blend; fun_prop
  exact closure_minimal (s:=base E) (t:=(fun u => blend a u y) ⁻¹' operational E)
    (fun u hu => h₁ u hu) (hs.preimage hv) hx
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.blend_mem, ``Strategy.sharing] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
