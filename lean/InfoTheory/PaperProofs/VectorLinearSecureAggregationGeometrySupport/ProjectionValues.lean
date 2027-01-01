import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ProjectionChart
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.GenericLine

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
open MvPolynomial
open scoped BigOperators Matrix IntermediateField
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {L : ℕ}
    {f : Fin 3 → Binary F} {Q : Plane F} {p : Fin 3 → F}

lemma value_C (x : F) : value (C x) = algebraMap F (RatFunc F) x := value.commutes x

lemma projective_formula (e : Equiv.Perm (Fin 3)) (hp : p (e 0) ≠ 0)
    (hf : value (f (e 0)) ≠ 0) (hu : value (difference f p e 1) ≠ 0) :
    let g := value (difference f p e 2) / value (difference f p e 1)
    let c := algebraMap F (RatFunc F) (p (e 0)) / value (f (e 0))
    ∀ i, c * value (difference f p e 1) * dir e g i + algebraMap F (RatFunc F) (p i)
      = c * value (f i) := by
  intro g c i
  have hp' := (map_ne_zero_iff _ (algebraMap F (RatFunc F)).injective).mpr hp
  obtain ⟨j,rfl⟩ := e.surjective i
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · simp [dir_zero,c,hf]
  · rw [dir_one,mul_one]
    simp only [difference,map_sub,map_mul,value_C,map_div₀,c]
    field_simp <;> ring
  · rw [dir_two,mul_assoc,show value (difference f p e 1) * g = value (difference f p e 2)
      from mul_div_cancel₀ _ hu]
    simp only [difference,map_sub,map_mul,value_C,map_div₀,c]
    field_simp <;> ring

lemma generated (e : Equiv.Perm (Fin 3)) (hp : p (e 0) ≠ 0)
    (hf : value (f (e 0)) ≠ 0) (hu : value (difference f p e 1) ≠ 0)
    (hb : Birational f) :
    let g := value (difference f p e 2) / value (difference f p e 1)
    let c := algebraMap F (RatFunc F) (p (e 0)) / value (f (e 0))
    IntermediateField.adjoin F⟮g⟯ ({c * value (difference f p e 1)} : Set (RatFunc F)) = ⊤ := by
  intro g c
  let x := c * value (difference f p e 1)
  let A := IntermediateField.adjoin F⟮g⟯ ({x} : Set (RatFunc F))
  let B := A.restrictScalars F
  have hg : g ∈ B := A.algebraMap_mem ⟨g,IntermediateField.mem_adjoin_simple_self F g⟩
  have hx : x ∈ B := IntermediateField.mem_adjoin_simple_self F⟮g⟯ x
  have htop : ⊤ ≤ B := by
    have hn : f (e 0) ≠ 0 := fun h => hf (by rw [h,map_zero])
    rw [← hb _ hn,IntermediateField.adjoin_le_iff]
    rintro _ ⟨i,rfl⟩
    have hd : dir e g i ∈ B := by
      unfold dir;split
      · exact B.zero_mem
      split
      · exact B.one_mem
      exact hg
    have he : x * dir e g i + algebraMap F (RatFunc F) (p i) = c * value (f i) :=
      projective_formula e hp hf hu i
    have hm := B.add_mem (B.mul_mem hx hd) (B.algebraMap_mem (p i))
    rw [he] at hm
    have hh := B.div_mem hm (B.algebraMap_mem (p (e 0)))
    have hp' := (map_ne_zero_iff _ (algebraMap F (RatFunc F)).injective).mpr hp
    change value (f i) / value (f (e 0)) ∈ B
    convert hh using 1
    unfold c;field_simp
  exact top_unique fun y hy => htop (show y ∈ (⊤ : IntermediateField F (RatFunc F)) from trivial)

lemma line_root (e : Equiv.Perm (Fin 3)) (hp : p (e 0) ≠ 0)
    (hf : value (f (e 0)) ≠ 0) (hu : value (difference f p e 1) ≠ 0)
    (hQ : Defines f Q L) :
    let g := value (difference f p e 2) / value (difference f p e 1)
    let c := algebraMap F (RatFunc F) (p (e 0)) / value (f (e 0))
    ∀ z : F⟮g⟯, z.val = g →
      Polynomial.aeval (c * value (difference f p e 1)) (line Q p (dir e z)) = 0 := by
  intro g c z hz
  rw [line_eval]
  have he : (fun i => c * value (difference f p e 1) * algebraMap F⟮g⟯ (RatFunc F) (dir e z i)
      + algebraMap F (RatFunc F) (p i)) = c • (fun i => value (f i)) := by
    funext i
    have hd : algebraMap F⟮g⟯ (RatFunc F) (dir e z i) = dir e g i := by
      unfold dir
      split_ifs <;> simp [hz]
    rw [hd]
    exact projective_formula e hp hf hu i
  rw [he]
  have hv := congrArg value ((hQ.2.2 Q).mpr (dvd_refl Q))
  rw [comp_aeval_apply,map_zero] at hv
  rw [aeval_def,eval₂_eq_eval_map] at hv ⊢
  rw [(hQ.2.1.map (algebraMap F (RatFunc F))).eval_smul,hv,mul_zero]

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
