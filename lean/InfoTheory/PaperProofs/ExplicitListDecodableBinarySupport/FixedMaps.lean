import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedModel
import Mathlib.LinearAlgebra.Dimension.Free

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
variable {n d : ℕ}

/-- Restrict a linear map to a tuple. -/
def restrictAt (x : Fin d → V) : (V →ₗ[F] W) →ₗ[F] (Fin d → W) where
  toFun L := L ∘ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrict_surj {x : Fin d → V} (hx : LinearIndependent F x) :
    Function.Surjective (restrictAt (F:=F) (W:=W) x) := by
  let f := Finsupp.linearCombination F x
  have hf : Function.Injective f := hx
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro y
  refine ⟨(Finsupp.linearCombination F y).comp g,?_⟩
  funext i
  have h := LinearMap.congr_fun hg (Finsupp.single i 1)
  simp [f,Finsupp.linearCombination_single] at h
  change Finsupp.linearCombination F y (g (x i)) = _
  rw [h,Finsupp.linearCombination_single,one_smul]

lemma exact_subspace (A : Submodule F V) [FiniteDimensional F V]
    (hle : n ≤ Module.finrank F A) : ∃ B : Submodule F V, B ≤ A ∧ Module.finrank F B = n := by
  have h : Module.finrank F (Fin n → F) ≤ Module.finrank F A := by simpa using hle
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp h
  exact ⟨LinearMap.range (A.subtype.comp f),
    by rintro _ ⟨x,rfl⟩; exact (f x).2,
    by have hg : Function.Injective (A.subtype.comp f) := A.subtype_injective.comp hf
       rw [LinearMap.finrank_range_of_inj hg]; simp⟩

lemma kernel_subspace {k : ℕ} (hk : k ≤ n) (L : (Fin n → F) →ₗ[F] (Fin (n-k) → F)) :
    ∃ B : Submodule F (Fin n → F), B ≤ LinearMap.ker L ∧ Module.finrank F B = k := by
  apply exact_subspace
  have h₁ := LinearMap.finrank_range_add_finrank_ker L
  have h₂ := Submodule.finrank_le (LinearMap.range L)
  simp only [Module.finrank_pi,Fintype.card_fin] at h₁ h₂
  omega

lemma restriction_count [Fintype F] [Fintype V] [Fintype W]
    {x : Fin d → V} (hx : LinearIndependent F x) :
    Nat.card (LinearMap.ker (restrictAt (F:=F) (W:=W) x)) * Fintype.card W ^ d =
      Nat.card (V →ₗ[F] W) := by
  let L := restrictAt (F:=F) (W:=W) x
  have hs : Function.Surjective L := restrict_surj hx
  have h := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at h
  have hc : Nat.card (Fin d → W) = Fintype.card W ^ d := by
    simp [Nat.card_eq_fintype_card]
  rw [← hc]
  change Nat.card (LinearMap.ker L) * _ = _
  rw [Module.natCard_eq_pow_finrank (K:=F),Module.natCard_eq_pow_finrank (K:=F)
      (V:=Fin d → W),Module.natCard_eq_pow_finrank (K:=F) (V:=V →ₗ[F] W),
      mul_comm,← pow_add,h]

open Lean in
run_cmd do
  for n in #[``restrict_surj, ``exact_subspace, ``kernel_subspace, ``restriction_count] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
