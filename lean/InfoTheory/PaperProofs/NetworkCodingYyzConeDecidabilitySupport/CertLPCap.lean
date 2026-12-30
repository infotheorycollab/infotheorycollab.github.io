import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Extension
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertLP
open Finset
open scoped Classical
variable {Z W : Type} [DecidableEq Z] [DecidableEq W]

variable {r : Finset Z → ℝ} {w : Z → ℝ}

def mass (w : Z → ℝ) (S : Finset Z) := ∑ z ∈ S, w z

lemma modular (w : Z → ℝ) (S T : Finset Z) :
    mass w (S ∪ T) + mass w (S ∩ T) = mass w S + mass w T :=
  sum_union_inter

lemma mass_mono (hw : ∀ z, 0 ≤ w z) {S T : Finset Z} (h : S ⊆ T) :
    mass w S ≤ mass w T :=
  sum_le_sum_of_subset_of_nonneg h (fun z _ _ => hw z)

lemma diff {S T : Finset Z} (w : Z → ℝ) (h : S ⊆ T) :
    mass w (T \ S) + mass w S = mass w T := sum_sdiff h

lemma add_bound (hr : Poly r) (X S : Finset Z)
    (hs : ∀ z ∈ S, r {z} ≤ w z) : r (X ∪ S) ≤ r X + mass w S := by
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert z S hz ih =>
    have h := ih fun y hy => hs y (mem_insert_of_mem hy)
    have ha := hr.submod (X ∪ S) {z}
    have he : X ∪ insert z S = (X ∪ S) ∪ {z} := by ext; simp
    rw [he,mass,sum_insert hz]
    unfold mass at h
    linarith only [ha,h,hr.nonneg ((X ∪ S) ∩ {z}),hs z (mem_insert_self ..)]

lemma deficit (hr : Poly r) {S T : Finset Z} (h : S ⊆ T)
    (hw : ∀ z ∈ T \ S, r {z} ≤ w z) : r T ≤ r S + mass w (T \ S) := by
  have e : S ∪ (T \ S) = T := by
    ext z
    simp only [mem_union,mem_sdiff]
    exact ⟨fun k => k.elim (@h z) And.left,fun k => or_iff_not_imp_left.mpr fun a => ⟨k,a⟩⟩
  simpa only [e] using add_bound hr S (T \ S) hw

/-- Simultaneous modular truncation of a polymatroid. -/
def cap (r : Finset Z → ℝ) (w : Z → ℝ) (S : Finset Z) :=
  S.powerset.inf' (show S.powerset.Nonempty from ⟨S,mem_powerset.mpr (Subset.refl _)⟩)
    (fun T => r T + mass w (S \ T))

lemma cap_le (r : Finset Z → ℝ) (w : Z → ℝ) {S T : Finset Z} (h : T ⊆ S) :
    cap r w S ≤ r T + mass w (S \ T) :=
  Finset.inf'_le _ (mem_powerset.mpr h)

lemma cap_choice (r : Finset Z → ℝ) (w : Z → ℝ) (S : Finset Z) :
    ∃ T ⊆ S, cap r w S = r T + mass w (S \ T) := by
  unfold cap
  obtain ⟨T,h,e⟩ := exists_mem_eq_inf'
    (show S.powerset.Nonempty from ⟨S,mem_powerset.mpr (Subset.refl _)⟩)
    (fun T => r T + mass w (S \ T))
  exact ⟨T,mem_powerset.mp h,e⟩

lemma unchanged (hr : Poly r) (S : Finset Z) (h : ∀ z ∈ S, r {z} ≤ w z) :
    cap r w S = r S := by
  apply le_antisymm
  · simpa [mass] using cap_le r w (Subset.refl S)
  obtain ⟨T,ht,e⟩ := cap_choice r w S
  rw [e]
  exact deficit hr ht (fun z hz => h z (mem_sdiff.mp hz).1)

theorem cap_poly (hr : Poly r) (hw : ∀ z, 0 ≤ w z) : Poly (cap r w) where
  empty_eq_zero := (unchanged hr ∅ (by simp)).trans hr.empty_eq_zero
  mono S T h := by
    obtain ⟨U,hu,e⟩ := cap_choice r w T
    rw [e]
    refine (cap_le r w (show S ∩ U ⊆ S from inter_subset_left)).trans
      (add_le_add (hr.mono inter_subset_right) (mass_mono hw ?_))
    intro z hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨h hz,fun he => hn (mem_inter.mpr ⟨hz,he⟩)⟩
  submod S T := by
    obtain ⟨A,ha,ea⟩ := cap_choice r w S
    obtain ⟨B,hb,eb⟩ := cap_choice r w T
    rw [ea,eb]
    have hu := union_subset_union ha hb
    have hi := inter_subset_inter ha hb
    refine (add_le_add (cap_le r w hu) (cap_le r w hi)).trans ?_
    linarith only [hr.submod A B,diff w ha,diff w hb,diff w hu,diff w hi,
      modular w S T,modular w A B]

open Lean in
run_cmd do
  for n in #[``mass, ``modular, ``mass_mono, ``diff, ``add_bound, ``deficit, ``cap, ``cap_le, ``cap_choice, ``unchanged, ``cap_poly] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertLP
end
