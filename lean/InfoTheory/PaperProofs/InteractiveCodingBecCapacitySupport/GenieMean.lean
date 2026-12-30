import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.GenieProtocol
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.RunCount
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-- Each player's input supplies one label at each owned node of the complete tree. -/
abbrev TreeInput (T : ℕ) (owner : ℕ) :=
  (t : {t : Fin T // t.val % 2 = owner}) → (Fin t.val.val → Bool) → Bool

/-- Zero-based even depths belong to Alice. The encoder for the inactive speaker
at a depth is unused by the alternating protocol. -/
def treeProtocol (T : ℕ) : AlternatingProtocol (TreeInput T 0) (TreeInput T 1) T where
  alice t x bits := if h : t.val % 2 = 0 then x ⟨t, h⟩ bits else false
  bob t y bits := if h : t.val % 2 = 1 then y ⟨t, h⟩ bits else false

noncomputable def treeLaw (T : ℕ) : ProbDist (TreeInput T 0 × TreeInput T 1) :=
  ProbDist.uniform.prod ProbDist.uniform

private theorem average_failure {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ProbDist I)
    (bad : I → Set Ω) (hmeas : ∀ i, MeasurableSet (bad i))
    (δ : ℝ) (hδ : ∀ i, μ.real (bad i) ≤ δ) :
    (∫ ω, ∑ i, (bad i).indicator (fun _ => p.pmf i) ω ∂μ) ≤ δ := by
  classical
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator (hmeas i))]
  simp only [integral_indicator_const _ (hmeas _), smul_eq_mul]
  calc
    _ ≤ ∑ i, δ * p.pmf i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hδ i) (p.nonneg i)
    _ = δ := by rw [← Finset.mul_sum, p.sum_one, mul_one]

/-- Fixing channel and tape outcomes induces protocols with only the delivered
scheduled slots. Their average error on the uniform independent tree labels is
bounded by the original worst-case error. The world law can be any common law
for every input pair, so it includes private and public tapes and a revealed mask. -/
theorem genie_reduction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T N : ℕ}
    (fixed : Fin N → Bool) (mask : Ω → (Fin N → Bool))
    (s : Ω → OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (hfixed : ∀ ω, (s ω).schedule = fixed) (δ : ℝ)
    (hmeas : ∀ x y, MeasurableSet {ω | (s ω).outputs x y (mask ω) ≠
      ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y)})
    (hδ : ∀ x y, μ.real {ω | (s ω).outputs x y (mask ω) ≠
      ((treeProtocol T).transcript x y, (treeProtocol T).transcript x y)} ≤ δ) :
    ∃ p : (ω : Ω) → NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N (mask ω),
      (∀ ω t, (p ω).schedule t = fixed t.val) ∧
      ∃ trace : (ω : Ω) → TreeInput T 0 → TreeInput T 1 → Delivered (mask ω) → Bool,
        (∀ ω x y, (p ω).Follows x y (trace ω x y)) ∧
        (∫ ω, ∑ xy : TreeInput T 0 × TreeInput T 1,
          {ω | ((p ω).decodeAlice xy.1 (trace ω xy.1 xy.2),
              (p ω).decodeBob xy.2 (trace ω xy.1 xy.2)) ≠
            ((treeProtocol T).transcript xy.1 xy.2, (treeProtocol T).transcript xy.1 xy.2)}.indicator
              (fun _ => (treeLaw T).pmf xy) ω ∂μ) ≤ δ := by
  classical
  let trace (ω : Ω) (x : TreeInput T 0) (y : TreeInput T 1) :=
    (fixed_mask_simulation (s ω) (mask ω) x y).choose
  have htrace (ω : Ω) (x : TreeInput T 0) (y : TreeInput T 1) :=
    (fixed_mask_simulation (s ω) (mask ω) x y).choose_spec
  refine ⟨fun ω => (s ω).noiseless (mask ω), ?_, trace, fun ω x y => (htrace ω x y).1, ?_⟩
  · intro ω t
    exact congrFun (hfixed ω) t.val
  · have houtput (ω : Ω) (x : TreeInput T 0) (y : TreeInput T 1) :
        (((s ω).noiseless (mask ω)).decodeAlice x (trace ω x y),
          ((s ω).noiseless (mask ω)).decodeBob y (trace ω x y)) =
        (s ω).outputs x y (mask ω) := (htrace ω x y).2
    simp_rw [houtput]
    exact average_failure μ (treeLaw T) _ (fun xy => hmeas xy.1 xy.2) δ
      (fun xy => hδ xy.1 xy.2)

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
