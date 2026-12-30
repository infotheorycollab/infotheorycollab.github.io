import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedModel

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {I X : Type} [Fintype I] [Fintype X]

def mass (μ : X → ℝ) (x : I → X) := ∏ i, μ (x i)
def cost (w : X → ℝ) (x : I → X) := ∑ i, w (x i)

lemma mass_total {μ : X → ℝ} (hu : ∑ a, μ a = 1) :
    ∑ x : I → X, mass μ x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun _ : I => μ)]
  simp [hu]

lemma mass_pos {μ : X → ℝ} (hu : ∀ a, 0 ≤ μ a) (x : I → X) : 0 ≤ mass μ x :=
  Finset.prod_nonneg (fun i _ => hu (x i))

lemma mass_prod (μ : X → ℝ) (g : I → X → ℝ) :
    (∑ x : I → X, mass μ x * ∏ i, g i (x i)) = ∏ i, ∑ a, μ a * g i a := by
  simp only [mass,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => μ a * g i a)).symm

lemma cross_zero (μ f : X → ℝ) (hf : ∑ a, μ a * f a = 0) {i j : I} (hij : i ≠ j) :
    ∑ x : I → X, mass μ x * (f (x i) * f (x j)) = 0 := by
  let g (k : I) (a : X) := (if k=i then f a else 1) * (if k=j then f a else 1)
  have hg (x : I → X) : f (x i) * f (x j) = ∏ k, g k (x k) := by
    unfold g; rw [Finset.prod_mul_distrib]; simp
  simp_rw [hg]
  rw [mass_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [g,hij] using hf)

lemma variance (μ f : X → ℝ) (hμ : ∀ a, 0 ≤ μ a) (ht : ∑ a, μ a = 1)
    (hf : ∑ a, μ a * f a = 0) {K : ℝ} (hK : ∀ a, f a ^ 2 ≤ K) :
    ∑ x : I → X, mass μ x * (cost f x)^2 ≤ (Fintype.card I:ℝ)*K := by
  have hb (i : I) : ∑ x : I → X, mass μ x * (f (x i) * f (x i)) ≤ K := by
    calc
      _ ≤ ∑ x : I → X, mass μ x * K :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
          (by rw [← sq]; exact hK _) (mass_pos hμ x))
      _ = K := by rw [← Finset.sum_mul,mass_total ht,one_mul]
  have hs (i : I) : ∑ x : I → X, mass μ x * (f (x i) * cost f x) ≤ K := by
    simp only [cost,Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_eq_single i]
    · exact hb i
    · exact fun j _ h => cross_zero μ f hf h.symm
    · simp
  have he (x : I → X) : (cost f x)^2 = ∑ i, f (x i) * cost f x := by
    rw [← Finset.sum_mul,sq]; rfl
  simp_rw [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hs i))

open Lean in
run_cmd do
  for n in #[``mass_total, ``mass_pos, ``mass_prod, ``cross_zero, ``variance] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
