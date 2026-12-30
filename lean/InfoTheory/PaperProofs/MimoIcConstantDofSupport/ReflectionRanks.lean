import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConfigurationDimensions

/-! Rank estimates for reversing the arrows at all receivers.  They apply to
arbitrary link arrays, including ones of deficient rank. -/
noncomputable section
open Module
namespace InfoTheory.PaperProofs.MimoIcConstantDof.Reflection
variable {E T F : Type} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
  [AddCommGroup T] [Module ℂ T] [Module.Finite ℂ T]
  [AddCommGroup F] [Module ℂ F] [Module.Finite ℂ F]

theorem image_rank (B : T →ₗ[ℂ] F) (S : Submodule ℂ T) :
    finrank ℂ (S.map B) + finrank ℂ (S ⊓ B.ker : Submodule ℂ T) = finrank ℂ S := by
  have h := (B.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_subtype] at h
  exact h

theorem preimage_rank (A : E →ₗ[ℂ] T) (S : Submodule ℂ T) :
    finrank ℂ (S.comap A) + finrank ℂ (A.range ⊔ S : Submodule ℂ T) =
      finrank ℂ S + finrank ℂ E := by
  have h := image_rank A (S.comap A)
  rw [Submodule.map_comap_eq, inf_eq_right.mpr (LinearMap.ker_le_comap A)] at h
  have := A.range.finrank_sup_add_finrank_inf_eq S
  have := A.finrank_range_add_finrank_ker
  omega

theorem smaller {d : ℕ} (S : Submodule ℂ T) (hd : d ≤ finrank ℂ S) :
    ∃ W : Submodule ℂ T, W ≤ S ∧ finrank ℂ W = d := by
  obtain ⟨W,_,hW⟩ := exists_larger_subspace (⊥ : Submodule ℂ S)
    (by simp [finrank_bot]) hd
  exact ⟨W.map S.subtype, Submodule.map_subtype_le _ _, (Submodule.finrank_map_subtype_eq _ _).trans hW⟩

/-- For any proposed reverse array one can choose the forward array with
kernel containing its image and of the desired dimension. -/
theorem quotient_link (A : E →ₗ[ℂ] T) (h₁ : finrank ℂ E ≤ finrank ℂ T)
    (h₂ : finrank ℂ T ≤ finrank ℂ E + finrank ℂ F) :
    ∃ B : T →ₗ[ℂ] F, ∀ S : Submodule ℂ T,
      finrank ℂ S ≤ finrank ℂ (S.comap A) + finrank ℂ (S.map B) := by
  obtain ⟨P,hAP,hP⟩ := exists_larger_subspace A.range A.finrank_range_le h₁
  obtain ⟨e,he⟩ := (finrank_le_iff_exists_linearMap (R:=ℂ) (M:=T ⧸ P) (M':=F)).mp
    (by have := P.finrank_quotient_add_finrank; omega)
  let B := e.comp P.mkQ
  have hb : B.ker = P := by
    rw [show B = e.comp P.mkQ by rfl,LinearMap.ker_comp,LinearMap.ker_eq_bot.mpr he,
      Submodule.comap_bot,Submodule.ker_mkQ]
  refine ⟨B,fun S => ?_⟩
  have hm := Submodule.finrank_mono (sup_le_sup_right hAP S)
  have hi := image_rank B S
  rw [hb,inf_comm] at hi
  have hh := P.finrank_sup_add_finrank_inf_eq S
  have hr := preimage_rank A S
  omega

/-- Conversely, a reverse link can be any injection into the forward kernel. -/
theorem kernel_link (B : T →ₗ[ℂ] F) (h : finrank ℂ E + finrank ℂ F ≤ finrank ℂ T) :
    ∃ A : E →ₗ[ℂ] T, ∀ (S : Submodule ℂ T) (U : Submodule ℂ E),
      U.map A ≤ S → finrank ℂ (S.map B) + finrank ℂ U ≤ finrank ℂ S := by
  obtain ⟨a,ha⟩ := (finrank_le_iff_exists_linearMap (R:=ℂ) (M:=E) (M':=B.ker)).mp
    (by have := B.finrank_range_add_finrank_ker; have := B.range.finrank_le; omega)
  let A := B.ker.subtype.comp a
  have ha' : Function.Injective A := B.ker.subtype_injective.comp ha
  refine ⟨A,fun S U hu => ?_⟩
  have h₁ : U.map A ≤ S ⊓ B.ker := le_inf hu (by rintro _ ⟨v,_,rfl⟩; exact (a v).property)
  have h₂ := Submodule.finrank_mono h₁
  have h₃ := image_rank A U
  rw [LinearMap.ker_eq_bot.mpr ha',inf_bot_eq,finrank_bot,add_zero] at h₃
  have h₄ := image_rank B S
  omega

open Lean in
run_cmd do
  for d in #[``image_rank,``preimage_rank,``smaller,``quotient_link,``kernel_link] do
    let extra := (← Lean.collectAxioms d).filter (· ∉ [``propext,``Classical.choice,``Quot.sound])
    unless extra.isEmpty do throwError "{d} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof.Reflection
