import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Quotient

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {V W : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

lemma twiceZero (x : V) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x]
  change (0 : ZMod 2) • x = 0
  simp

lemma sumZero {x y : V} : x + y = 0 ↔ x = y := by
  rw [← twiceZero y]
  exact add_right_cancel_iff

/-- Over the binary field an independent set has no nonempty vanishing subsum. -/
def Independent (S : Finset V) :=
  ∀ T ⊆ S, T.Nonempty → (∑ x ∈ T, x) ≠ 0

lemma Independent.linear {S : Finset V} (h : Independent S) :
    LinearIndepOn (ZMod 2) id (S : Set V) := by
  rw [LinearIndepOn,Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hne
  let T := univ.filter fun j : ↥S => c j ≠ 0
  let f : ↥S → V := fun j => j.1
  apply h (T.image f)
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact j.2
  · exact ⟨f i,mem_image_of_mem f (mem_filter.mpr ⟨mem_univ i,hne⟩)⟩
  · rw [sum_image (Subtype.val_injective.injOn)]
    convert hc using 1
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    rcases zmod2_cases (c j) with e|e <;> simp [e,f]

lemma Independent.extend {S : Finset V} (h : Independent S) (f : V → W) :
    ∃ L : V →ₗ[ZMod 2] W, ∀ u ∈ S, L u = f u := by
  let B := Module.Basis.extend h.linear
  refine ⟨B.constr (ZMod 2) (fun x => f x.1), ?_⟩
  intro u hu
  have hm := h.linear.subset_extend (Set.subset_univ _) (show u ∈ (S : Set V) from hu)
  calc
    _ = B.constr (ZMod 2) (fun x => f x.1) (B ⟨u,hm⟩) := by simp [B]
    _ = _ := by rw [Module.Basis.constr_basis]

def FreeAt (v : V) (S : Finset V) :=
  ∀ T ⊆ S, T.Nonempty → (∑ x ∈ T, x) ≠ 0 ∧ (∑ x ∈ T, x) ≠ v

variable {v : V} {S T : Finset V}

lemma FreeAt.mono (h : FreeAt v S) (ht : T ⊆ S) : FreeAt v T :=
  fun U hu => h U (hu.trans ht)

lemma FreeAt.ne (h : FreeAt v S) {x : V} (hx : x ∈ S) : x ≠ v := by
  simpa using (h {x} (singleton_subset_iff.mpr hx) (singleton_nonempty _)).2

lemma FreeAt.independent (hv : v ≠ 0) (h : FreeAt v S) : Independent (insert v S) := by
  intro T ht hn
  by_cases hmem : v ∈ T
  · have hsub : T.erase v ⊆ S := by
      intro x hx
      exact (mem_insert.mp (ht (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    rw [← add_sum_erase _ _ hmem,Ne,sumZero]
    rcases (T.erase v).eq_empty_or_nonempty with e|e
    · simpa [e] using hv
    · exact Ne.symm (h _ hsub e).2
  · exact (h T (by
      intro x hx
      exact (mem_insert.mp (ht hx)).resolve_left (fun e => hmem (e ▸ hx))) hn).1

lemma atZero (hv : v ≠ 0) (w : W) : ∃ L : V →ₗ[ZMod 2] W, L v = w := by
  have he : FreeAt v ∅ := by
    intro T ht hn
    exact False.elim (not_nonempty_empty (hn.mono ht))
  obtain ⟨L,hL⟩ := (he.independent hv).extend (fun _ => w)
  exact ⟨L,hL v (mem_insert_self _ _)⟩

open Lean in
run_cmd do
  for nm in #[``twiceZero, ``sumZero, ``Independent.linear, ``Independent.extend, ``FreeAt.mono, ``FreeAt.ne, ``FreeAt.independent, ``atZero] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
