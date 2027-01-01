import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Concentration
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.FreeBand

/-! Separation for the two ensembles by concentration around deterministic centers. -/
noncomputable section
open Matrix Finset Real Function MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
open Recovery (Op Hist power GroupE uniform)
open Lobatto Orbit
attribute [local instance] Recovery.compact_unitaries Recovery.group_measurable Recovery.group_borel
variable {B P m k : ℕ} {a r : ℝ} {μ ν : Law} [Nonempty (Space B P)]

theorem ensemble_test (h : Atoms μ) (h' : Atoms ν) (hμ : μ (fun _ => 1)=1)
    (hν : ν (fun _ => 1)=1) (hm₁ : μ id=1) (hm₂ : ν id=1)
    (hmatch : ∀ i : ℕ, i ≤ k → μ (fun x => x^i)=ν (fun x => x^i))
    (ha : 0 ≤ a) (hp : 0 < P) (hp' : 3*B ≤ P) (hr : r = (B:ℝ)+P)
    (hc : B*(2*(phi a 2)^2+8) ≤ (r/1000)^2/24)
    (hk : B*√(8*(1/2:ℝ)^k) < 1/12)
    {H : Op (Hist m (Space B P))} (hH : 0 ≤ H) (hH' : H ≤ 1)
    (hb : ∀ x, inRange x → haar_test H r x ∈ Set.Icc (0:ℝ) 1)
    (h0 : ∀ x, inRange x → |score P a r x-target B P a r μ| ≤ 1/1000 → haar_test H r x ≤ 5/12)
    (h1 : ∀ x, inRange x → |score P a r x-target B P a r ν| ≤ 1/1000 → 1-haar_test H r x ≤ 5/12) :
    r^2/128 < m := by
  by_contra! hm
  have hi : inRange (fun _ : Fin B => (1:ℝ)) := fun _ => by constructor <;> norm_num
  have ht : 3*(B:ℝ) ≤ P := by exact_mod_cast hp'
  have hh := frame_indistinguishable h h' hμ hν hmatch
    (by rw [hr];positivity : 0 < r) hm (by linarith) hp (by linarith) hH hH' (draws B) _ hi
  have hl := mean_error ha h hμ hm₁ hp (by omega) hr hc _ (fun x hx => (hb x hx).2) h0
  have hu := mean_error ha h' hν hm₂ hp (by omega) hr hc (fun x => 1-haar_test H r x)
    (fun x hx => by linarith [(hb x hx).1]) h1
  have he : meanLaw B ν (fun x => 1-haar_test H r x) = 1-meanLaw B ν (haar_test H r) := by
    simpa [meanLaw,product_const h' hν,sub_eq_add_neg] using
      product_linear h' (fun _ => 1) (haar_test H r) 1 (-1) (draws B) (fun _ => 1)
  rw [he] at hu
  have hd : (draws B).length=B := by simp [draws]
  rw [hd] at hh
  unfold meanLaw at hl hu
  linarith [(abs_sub_le_iff.mp hh).2]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
