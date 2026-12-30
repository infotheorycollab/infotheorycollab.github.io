import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarAffineMoves
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedSubcode

/-! Elementary upper-affine automorphisms of codes with upward information sets. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem polarGenerator_column_mem {m : ℕ} {p : Word m → Prop} [DecidablePred p]
    (v : Word m) (hv : p v) :
    (fun w => upper m w v) ∈ LinearMap.range (polarGenerator p).mulVecLin := by
  rw [Matrix.range_mulVecLin]
  exact Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩

private theorem polarGenerator_pullback {m : ℕ} {p : Word m → Prop} [DecidablePred p]
    (σ : Word m → Word m)
    (hcol : ∀ v, p v → (fun w => upper m (σ w) v) ∈ LinearMap.range (polarGenerator p).mulVecLin)
    {x : Word m → ZMod 2} (hx : x ∈ LinearMap.range (polarGenerator p).mulVecLin) :
    x ∘ σ ∈ LinearMap.range (polarGenerator p).mulVecLin := by
  let pull := LinearMap.funLeft (ZMod 2) (ZMod 2) σ
  have h : (LinearMap.range (polarGenerator p).mulVecLin).map pull ≤
      LinearMap.range (polarGenerator p).mulVecLin := by
    rw [Matrix.range_mulVecLin, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [← Matrix.range_mulVecLin]
    exact hcol v.val v.property
  exact h ⟨x, hx, rfl⟩

private theorem polarBit_raise_le {m : ℕ} (v : Word m) (i : Fin m) :
    v ≤ Function.update v i true := by
  intro j
  by_cases h : j = i
  · subst j
    simp
  · rw [Function.update_of_ne h]

/-- Translating any coordinate bit preserves the polar code spanned by an upward information set. -/
theorem polarCode_translate {m : ℕ} {p : Word m → Prop} [DecidablePred p]
    (upward : ∀ v w : Word m, v ≤ w → p v → p w) (i : Fin m)
    {x : Word m → ZMod 2} (hx : x ∈ LinearMap.range (polarGenerator p).mulVecLin) :
    x ∘ translatePolarBit i ∈ LinearMap.range (polarGenerator p).mulVecLin := by
  apply polarGenerator_pullback _ _ hx
  intro v hv
  have horig := polarGenerator_column_mem v hv
  by_cases hi : v i = true
  · convert horig using 1
    funext w
    simp [upper_translatePolarBit, hi]
  · have hraise := polarGenerator_column_mem _ (upward v _ (polarBit_raise_le v i) hv)
    have hsum := Submodule.add_mem _ horig hraise
    convert hsum using 1
    funext w
    simp [upper_translatePolarBit, hi]

/-- A rightward zero shift, together with coordinate upward closure, is enough
for each upper transvection to preserve the whole polar code. -/
theorem polarCode_transvect {m : ℕ} {p : Word m → Prop} [DecidablePred p]
    (upward : ∀ v w : Word m, v ≤ w → p v → p w)
    (shift : ∀ (v : Word m) (i j : Fin m), i < j → v i = false → v j = true →
      p v → p (Function.update (Function.update v i true) j false))
    (i j : Fin m) (hij : i < j) {x : Word m → ZMod 2}
    (hx : x ∈ LinearMap.range (polarGenerator p).mulVecLin) :
    x ∘ transvectPolarBit i j ∈ LinearMap.range (polarGenerator p).mulVecLin := by
  apply polarGenerator_pullback _ _ hx
  intro v hv
  have horig := polarGenerator_column_mem v hv
  by_cases h : v i = false ∧ v j = true
  · have hraise := polarGenerator_column_mem _ (upward v _ (polarBit_raise_le v i) hv)
    have hshift := polarGenerator_column_mem _ (shift v i j hij h.1 h.2 hv)
    have hadd := Submodule.add_mem _ (Submodule.add_mem _ horig hraise) hshift
    convert hadd using 1
    funext w
    simp [upper_transvectPolarBit, hij.ne, h]
  · convert horig using 1
    funext w
    simp [upper_transvectPolarBit, hij.ne, h]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
