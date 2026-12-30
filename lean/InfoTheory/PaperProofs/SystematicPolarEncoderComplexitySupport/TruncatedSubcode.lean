import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedRate
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Inclusion and dimension of the column space of the truncated generator. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def polarGenerator {m : ℕ} (p : Word m → Prop) : Matrix (Word m) {w // p w} (ZMod 2) :=
  (upper m).submatrix id Subtype.val

theorem polarGenerator_mulVec {m : ℕ} (p : Word m → Prop) [DecidablePred p]
    (x : {w // p w} → ZMod 2) : upper m *ᵥ extendInformation x = polarGenerator p *ᵥ x := by
  classical
  funext i
  let f : Word m → ZMod 2 := fun w => upper m i w * extendInformation x w
  change (∑ w, f w) = ∑ w : {w // p w}, polarGenerator p i w * x w
  calc
    _ = ∑ w ∈ Finset.univ.filter p, f w := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : p w <;> simp [f, extendInformation, hw]
    _ = _ := by
      rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
      apply Finset.sum_congr rfl
      intro w _
      simp [f, polarGenerator, extendInformation, w.property]

theorem polarGenerator_range_mono {m : ℕ} {p q : Word m → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ w, p w → q w) :
    Set.range (polarGenerator p).mulVec ⊆ Set.range (polarGenerator q).mulVec := by
  rintro _ ⟨x, rfl⟩
  let y : {w // q w} → ZMod 2 := fun w => extendInformation x w
  refine ⟨y, ?_⟩
  rw [← polarGenerator_mulVec, ← polarGenerator_mulVec]
  congr 1
  funext w
  by_cases hw : q w
  · simp [extendInformation, y, hw]
  · have hnot : ¬p w := fun h => hw (hpq w h)
    simp [extendInformation, hw, hnot]

theorem polarGenerator_finrank {m : ℕ} (p : Word m → Prop) [DecidablePred p] :
    Module.finrank (ZMod 2) (LinearMap.range (polarGenerator p).mulVecLin) = Fintype.card {w // p w} := by
  have hinj : Function.Injective (polarGenerator p).mulVecLin := by
    intro x y hxy
    change polarGenerator p *ᵥ x = polarGenerator p *ᵥ y at hxy
    rw [← polarGenerator_mulVec, ← polarGenerator_mulVec] at hxy
    have h := congrArg (fun v => upper m *ᵥ v) hxy
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, upper_involutive, Matrix.one_mulVec, Matrix.one_mulVec] at h
    funext w
    simpa [extendInformation, w.property] using congrFun h w.val
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]

theorem truncatedCode_subset {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred p] [DecidablePred (truncatedInformation p)] :
    Set.range (polarGenerator (truncatedInformation p)).mulVec ⊆ Set.range (polarGenerator p).mulVec :=
  polarGenerator_range_mono fun _ => truncatedInformation_subset

/-- The dimension of the actual truncated code gives the printed retained rate. -/
theorem truncatedCode_rate_eq {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred (goodPrefix p)] [DecidablePred (truncatedInformation p)] :
    (Module.finrank (ZMod 2) (LinearMap.range (polarGenerator (truncatedInformation p)).mulVecLin) : ℝ) /
      2 ^ (s + t) = (Fintype.card {w // goodPrefix p w} : ℝ) / 2 ^ s := by
  rw [polarGenerator_finrank, truncatedInformation_rate]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
