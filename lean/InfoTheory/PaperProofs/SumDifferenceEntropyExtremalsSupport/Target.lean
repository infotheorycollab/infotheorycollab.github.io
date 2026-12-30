import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Construction
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Scales
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real


open scoped Classical

structure Target (s : Bool) (N : ℕ) (t V W : ℝ) where
  A : Finset ℤ
  B : Finset ℤ
  size : A.card = N
  interval : ∀ z ∈ A, 0 ≤ z ∧ (z:ℝ) ≤ 128*N^2*t^5
  inside : B ⊆ oppositeSet A s
  unique : Rare A (8/t^2) (ambiguous A s)
  typical : Rare A (8/t^2) (fun p => label (!s) p ∉ B)
  small : (B.card:ℝ) ≤ V
  full : ((oppositeSet A s).card:ℝ) ≤ W

theorem target_clean {s : Bool} {N p : ℕ} {t m V W : ℝ} (ht : 0 < t) (hm : 0 ≤ m)
    (hu : m ≤ 8*N) (C : Clean s p (m/t^2)) (hc : C.A.card = N)
    (hp : (p:ℝ) ≤ 2*(m^2*t^5))
    (hv : (C.B.card:ℝ) ≤ V) (hw : ((oppositeSet C.A s).card:ℝ) ≤ W) :
    Nonempty (Target s N t V W) := by
  have he : m/t^2 ≤ 8/t^2*C.A.card := by
    rw [hc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hu (sq_nonneg _)
  refine ⟨⟨C.A,C.B,hc,?_,C.inside,C.unique _ he,C.typical _ he,hv,hw⟩⟩
  intro z hz
  obtain ⟨hl,hr⟩ := C.interval z hz
  have h : (z:ℝ) < p := by exact_mod_cast hr
  refine ⟨hl,h.le.trans (hp.trans ?_)⟩
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hu 2)
    (by positivity : 0 ≤ t^5)]

open Lean in
run_cmd do
  for n in #[``target_clean] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
