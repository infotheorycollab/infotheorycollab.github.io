import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Curvature
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset

theorem Expansion.finite {f : ℕ → ℝ → ℝ} {q : ℝ} {a b d : ℕ → ℝ}
    (h : ∀ i, Expansion (f i) q (a i) (b i) (d i)) (s : Finset ℕ) :
    Expansion (fun x => ∑ i ∈ s, f i x) q
      (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Expansion.constant q 0
  | @insert i s hi ih => simpa only [sum_insert hi] using (h i).plus ih

def quadraticCoeff (n : ℕ) (c : ℕ → ℝ) (q : ℝ) :=
  ∑ i ∈ range (n+1), ((n.choose i:ℝ)*c i)*curv n i q

def firstCoeff (n : ℕ) (c : ℕ → ℝ) (q : ℝ) :=
  ∑ i ∈ range (n+1), ((n.choose i:ℝ)*c i)*linearCoeff n i q

variable {q : ℝ} {n : ℕ} {c : ℕ → ℝ}

theorem expect_expansion (hq : 0 < q) (hu : q < 1) (n : ℕ) (c : ℕ → ℝ) :
    Expansion (expect n c) q (expect n c q) (firstCoeff n c q) (quadraticCoeff n c q) := by
  have hh := Expansion.finite
    (fun i => (basis_expansion hq hu n i).scale ((n.choose i:ℝ)*c i)) (range (n+1))
  unfold expect
  simpa only [expect,firstCoeff,quadraticCoeff,mul_assoc] using hh

theorem correction_zero (hq : 0 < q) (hu : q < 1) (n : ℕ) (c : ℕ → ℝ) :
    correction n c (0,q) = -(q*(1-q))*quadraticCoeff n c q := by
  unfold correction quadraticCoeff
  dsimp only
  rw [fall_loss,one_pow,zero_mul,add_zero,div_one,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [gap_zero hq hu (mem_range_succ_iff.mp hi)]
  ring

theorem flat_of_expansion (hq : 0 < q) (hu : q < 1)
    {a b d : ℝ} (he : Expansion (expect n c) q 1 b d)
    (hm : ∀ x ∈ Set.Icc (0:ℝ) 1, x ≠ q → expect n c x < 1)
    (ha : -(q*(1-q))*d < a) : Flat n c a := by
  have hh := expect_expansion hq hu n c
  rw [he.at_base] at hh
  refine flat_peak ?_ hm ?_
  · intro x hx
    by_cases h : x = q
    · rw [h,he.at_base]
    exact (hm x hx h).le
  rw [correction_zero hq hu,(hh.unique he).2]
  exact ha

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.Expansion.finite, ``PPT.expect_expansion, ``PPT.correction_zero, ``PPT.flat_of_expansion] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
