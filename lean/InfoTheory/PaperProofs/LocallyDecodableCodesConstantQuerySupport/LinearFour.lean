import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.LinearRepair
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Cover

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {v : V} {P : Law (V → Bool)} {r t τ : ℝ}

lemma maskedLight (g : Fin n → V) (J : Finset (Fin n)) (h : Light g τ) :
    Light (maskedLabels g J) τ := by
  intro u hu
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) (h u hu)
  intro j hj
  have e := (mem_filter.mp hj).2
  unfold maskedLabels at e
  split at e
  · exact (hu e.symm).elim
  · exact mem_filter.mpr ⟨mem_univ _,e⟩

lemma maskedAvoids (g : Fin n → V) (J : Finset (Fin n))
    (hh : ∀ j ∉ J, g j ≠ v) (hp : ∀ j ∉ J, ∀ l ∉ J, g j + g l ≠ v) :
    Avoids v (active (maskedLabels g J)) := by
  have he : ∀ x ∈ active (maskedLabels g J), ∃ j ∉ J, g j = x := by
    intro x hx
    obtain ⟨hne,hm⟩ := mem_erase.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    unfold maskedLabels at hj
    split at hj
    · exact (hne hj.symm).elim
    · exact ⟨_,by assumption,hj⟩
  constructor
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := he x hx
    exact ⟨(mem_erase.mp hx).1,hh j hj⟩
  · intro x hx y hy
    obtain ⟨j,hj,rfl⟩ := he x hx
    obtain ⟨l,hl,rfl⟩ := he y hy
    exact hp j hj l hl

/-- Every admissible interior radius gives the finite four-query bound. -/
theorem linearFour (hn : 0 < n) (g : Fin n → Message k)
    (D : RandAdaptiveDecoder k n 4) {δ ε : ℝ} (he : ε ≤ 1/2)
    (hD : AdaptiveLDC (linearCode g) D δ (1/2+ε))
    (hr : 0 < r) (hr' : r < min δ (1/4)) (hg : psi r < 2*ε) :
    (k:ℝ) ≤ 4/((2*ε-psi r)*(min δ (1/4)-r)^2) +
      2*Real.logb 2 (2*n)/(min δ (1/4)-r) := by
  let γ := min δ (1/4)-r
  let Δ := 2*ε-psi r
  let τ := Δ*γ^2/4
  have hγ : 0 < γ := sub_pos.mpr hr'
  have hΔ : 0 < Δ := sub_pos.mpr hg
  have hτ : 0 < τ := by unfold τ; positivity
  have hd : r + γ ≤ δ := by unfold γ; linarith [min_le_left δ (1/4)]
  have h4 : r < 1/4 := hr'.trans_le (min_le_right _ _)
  by_contra! hk
  have hk' : 1/τ + 2*Real.logb 2 (2*n)/γ < (k:ℝ) := by
    rw [show 1/τ = 4/(Δ*γ^2) by unfold τ; field_simp]
    exact hk
  obtain ⟨W,i,J,_,hl,hv,hj,h1,h2⟩ := lem_linear_cover hn g hτ hγ hk'
  let u := fun j => W.mkQ (g j)
  let v := W.mkQ (Pi.single i 1)
  have hv' : v ≠ 0 := hv
  have ha : Avoids v (active (maskedLabels u J)) :=
    maskedAvoids u J h1 (fun j h l h' => h2 j l h h')
  obtain ⟨P,hp⟩ := usefulNoise hv' hr h4
  have hlow := hp.repair ha hr hγ hd hτ (maskedLight u J hl) hj (realizeQuotient g W i J) he hD
  have hup := hp.decoder hv' hr.le h4.le ha D i
  have heq : 2*τ/γ^2 = Δ/2 := by unfold τ; field_simp <;> ring
  linarith [show Δ = 2*ε-psi r from rfl]

open Lean in
run_cmd do
  for nm in #[``maskedLight, ``maskedAvoids, ``linearFour] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
