import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedIncidence

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Fintype F] [Fintype V] [Fintype W]
    [Fintype (V →ₗ[F] W)]
variable {J : Type} [Fintype J]

lemma fiber_sum (w : V → J) (g : V → ℝ) (f : J → ℝ) :
    ∑ x : V, g x * f (w x) =
      ∑ j : J, (∑ x ∈ Finset.univ.filter (fun x => w x = j), g x) * f j := by
  simp_rw [Finset.sum_mul,Finset.sum_filter]
  rw [Finset.sum_comm (s:=Finset.univ (α:=J))]
  simp

lemma kernel_fibers (w : V → J) :
    ∃ L : V →ₗ[F] W, ∀ f : J → ℝ, (∀ j, 0 ≤ f j) →
      (∑ x : V, if x ≠ 0 ∧ L x = 0 then f (w x) else 0) * (Fintype.card W:ℝ) ≤
        (∑ x : V, f (w x)) * (Fintype.card J:ℝ) := by
  let S (j : J) := Finset.univ.filter (fun x => w x = j)
  let D (j : J) := (S j).filter (fun x => x ≠ 0)
  obtain ⟨L,hL⟩ := select_kernel (F:=F) (W:=W) D (by simp [D])
  refine ⟨L,fun f hf => ?_⟩
  let g (x : V) : ℝ := if x ≠ 0 ∧ L x = 0 then 1 else 0
  have hg (j : J) : ∑ x ∈ S j, g x =
      ∑ x ∈ D j, if L x = 0 then (1:ℝ) else 0 := by
    simp only [D,S,Finset.sum_filter,g,ite_and]
  have h₁ : (∑ x : V, if x ≠ 0 ∧ L x = 0 then f (w x) else 0) =
      ∑ j : J, (∑ x ∈ S j, g x) * f j := by
    simpa [g,S,ite_mul] using fiber_sum w g f
  have h₂ : ∑ x : V, f (w x) = ∑ j : J, ((S j).card:ℝ) * f j := by
    simpa [S] using fiber_sum w (fun _ => 1) f
  rw [h₁,h₂,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [hg,mul_right_comm]
  have h := (hL j).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ (S j)))) (Nat.cast_nonneg _))
  exact (mul_le_mul_of_nonneg_right h (hf j)).trans_eq (by ring)

lemma subspace_sum (B : Submodule F V) (f : V → ℝ) :
    ∑ x : B, f x = ∑ x : V, if x ∈ B then f x else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ => x.1) (fun x _ => by simp [x.2])
    (fun a b _ _ h => Subtype.ext h)
    (fun x h => ⟨⟨x,(Finset.mem_filter.mp h).2⟩,Finset.mem_univ _,rfl⟩) (fun _ _ => rfl)

lemma kernel_bound (L : V →ₗ[F] W) (B : Submodule F V) (hb : B ≤ LinearMap.ker L)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x : B, f x ≤ f 0 + ∑ x : V, if x ≠ 0 ∧ L x = 0 then f x else 0 := by
  rw [subspace_sum]
  have hzero : f 0 = ∑ x : V, if x = 0 then f x else 0 := by simp
  conv_rhs => lhs; rw [hzero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : x=0
  · subst x; simp
  by_cases he : x ∈ B
  · have hl := LinearMap.mem_ker.mp (hb he)
    simp [h,he,hl]
  · simp [h,he]; split <;> simp [hf]

open Lean in
run_cmd do
  for n in #[``fiber_sum, ``kernel_fibers, ``subspace_sum, ``kernel_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
