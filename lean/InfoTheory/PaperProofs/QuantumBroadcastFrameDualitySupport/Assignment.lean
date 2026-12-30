import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.StdSimplex
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
namespace Assignment
open Set
open scoped Classical
variable {U V : Type} [Fintype U] [Fintype V] [Nonempty V]

def kernel (U V : Type) [Fintype V] := {p : U → V → ℝ | ∀ u, p u ∈ stdSimplex ℝ V}
def mass (p : U → V → ℝ) (g : U → V) := ∏ u, p u (g u)
def sectionLaw (g : U → V) (u : U) (v : V) : ℝ := if g u = v then 1 else 0

lemma section_mem (g : U → V) : sectionLaw g ∈ kernel U V := by
  intro u
  exact ⟨by intro v; unfold sectionLaw; split <;> norm_num,by simp [sectionLaw]⟩

lemma mass_total {p : U → V → ℝ} (hp : p ∈ kernel U V) :
    ∑ g, mass p g = 1 := by
  have h (u : U) := (hp u).2
  rw [show ∑ g, mass p g = ∏ u, ∑ v, p u v from
    (Fintype.prod_sum (κ := fun _ : U => V) p).symm]
  exact Finset.prod_eq_one fun u _ => h u

lemma decomposition {p : U → V → ℝ} (hp : p ∈ kernel U V) :
    ∑ g, mass p g • sectionLaw g = p := by
  funext u v
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  let f (a : U) (b : V) : ℝ := p a b * (if a = u then if b = v then 1 else 0 else 1)
  have he (g : U → V) : ∏ a, f a (g a) = mass p g * sectionLaw g u v := by
    unfold f mass sectionLaw
    rw [Finset.prod_mul_distrib,Finset.prod_eq_single_of_mem u (Finset.mem_univ _)
      (f := fun a => if a = u then if g a = v then (1 : ℝ) else 0 else 1)
      (fun a _ h => if_neg h),if_pos rfl]
  simp_rw [← he]
  rw [← Fintype.prod_sum (κ := fun _ : U => V) f,Finset.prod_eq_single_of_mem u
      (Finset.mem_univ _)]
  · simp [f,mul_ite]
  intro a _ h
  simpa [f,h] using (hp a).2

/-- The receiver entropy as a function of the conditional encoder, at fixed source law. -/
theorem deterministic (S : (U → V → ℝ) → ℝ) (hs : ConcaveOn ℝ (kernel U V) S)
    (p : U → V → ℝ) (hp : p ∈ kernel U V) :
    ∃ g : U → V, S (sectionLaw g) ≤ S p := by
  have hw (g : U → V) : 0 ≤ mass p g := Finset.prod_nonneg fun a _ => (hp a).1 _
  have hj := hs.le_map_sum (fun g _ => hw g) (mass_total hp)
    (fun g _ => section_mem g)
  rw [decomposition hp] at hj
  obtain ⟨g,_,hg⟩ := Finset.exists_min_image Finset.univ
    (fun g : U → V => S (sectionLaw g)) Finset.univ_nonempty
  refine ⟨g,le_trans ?_ hj⟩
  calc
    S (sectionLaw g) = ∑ j, mass p j • S (sectionLaw g) := by
      rw [← Finset.sum_smul,mass_total hp,one_smul]
    _ ≤ _ := Finset.sum_le_sum fun j h => mul_le_mul_of_nonneg_left (hg j h) (hw j)

end Assignment

open Lean in
run_cmd do
  for n in #[``Assignment.deterministic] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
