import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedProduct

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {I X : Type} [Fintype I] [Fintype X] [Nonempty X]

def Z (w : X → ℝ) (θ : ℝ) := ∑ x, exp (-θ * w x)
def law (w : X → ℝ) (θ : ℝ) (x : X) := exp (-θ*w x) / Z w θ
def mean (w : X → ℝ) (θ : ℝ) := ∑ x, law w θ x * w x
def bound (w : X → ℝ) (θ : ℝ) := ∑ x, (w x - mean w θ)^2
def ball (I : Type) [Fintype I] (w : X → ℝ) (t : ℝ) :=
  Finset.univ.filter (fun x : I → X => cost w x ≤ t)

lemma Zpos (w : X → ℝ) (θ : ℝ) : 0 < Z w θ :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

lemma total (w : X → ℝ) (θ : ℝ) : ∑ x, law w θ x = 1 := by
  unfold law
  rw [← Finset.sum_div]
  exact div_self (Zpos w θ).ne'

lemma prod_law (w : X → ℝ) (θ : ℝ) (x : I → X) :
    mass (law w θ) x = exp (-θ*cost w x - (Fintype.card I:ℝ)*log (Z w θ)) := by
  rw [exp_sub,exp_nat_mul,exp_log (Zpos w θ),cost,Finset.mul_sum,exp_sum]
  simp [mass,law,Finset.prod_div_distrib]

lemma moment_bound (w : X → ℝ) (θ : ℝ) :
    ∑ x : I → X, mass (law w θ) x * (cost w x - (Fintype.card I:ℝ)*mean w θ)^2 ≤
      (Fintype.card I:ℝ)*bound w θ := by
  let f := fun x => w x - mean w θ
  have hf : ∑ a, law w θ a * f a = 0 := by
    simp only [f,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total,one_mul]
    exact sub_self _
  have hb (x : X) : f x ^ 2 ≤ bound w θ :=
    Finset.single_le_sum (f:=fun y => (w y - mean w θ)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  simpa [cost,f,Finset.sum_sub_distrib] using variance (I:=I)
    (law w θ) f (fun _ => (div_pos (exp_pos _) (Zpos w θ)).le) (total w θ) hf hb


open Lean in
run_cmd do
  for n in #[``Zpos, ``total, ``prod_law, ``moment_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
