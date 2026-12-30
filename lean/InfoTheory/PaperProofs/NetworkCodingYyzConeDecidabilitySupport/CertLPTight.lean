import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertLPBase
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertLP
open Finset
open scoped Classical
variable {Z W : Type} [DecidableEq Z] [DecidableEq W]

open Gadget
variable {n : ℕ} [NeZero n] {g : Finset (Fin n) → ℝ}

def Safe (g : Finset (Fin n) → ℝ) (S : Finset (Label n)) :=
  ∀ z ∈ S, base g {z} ≤ weight g z

def Tight (g : Finset (Fin n) → ℝ) (S : Finset (Label n)) := rank g S = base g S

variable {S T : Finset (Label n)}

lemma safe_src (hg : Poly g) (A : Part n) : Safe g {src A} := by
  intro z hz
  rw [mem_singleton.mp hz,src_eq hg]
  exact le_rfl

lemma safe_vs (g : Finset (Fin n) → ℝ) (A : Finset (Fin n)) : Safe g (vs A) := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  simp [base,sig,points,extra,mass,weight,cost]

lemma Safe.add_src (h : Safe g S) (hg : Poly g) (A : Part n) :
    Safe g (insert (src A) S) := by
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact (src_eq hg A).le
  exact h z hz

lemma Safe.tight (h : Safe g S) (hg : Poly g) : Tight g S :=
  unchanged (base_poly hg) S h

lemma Safe.tight_insert (h : Safe g S) (hg : Poly g) (z : Label n)
    (he : base g (insert z S) ≤ base g S + weight g z) : Tight g (insert z S) := by
  by_cases hz : z ∈ S
  · rw [insert_eq_of_mem hz]
    exact h.tight hg
  exact (cap_insert (base_poly hg) S z h hz).trans (min_eq_left he)

lemma Tight.covers (h : Tight g S) (hg : Poly g)
    (hp : T.biUnion points ⊆ S.biUnion points)
    (he : T.biUnion extra ⊆ S.biUnion extra) : Gets (rank g) S T := by
  have hb : base g (S ∪ T) = base g S := by
    have e {X : Type} [DecidableEq X] (f : Label n → Finset X)
        (hf : T.biUnion f ⊆ S.biUnion f) : (S ∪ T).biUnion f = S.biUnion f := by
      have k : (S ∪ T).biUnion f = S.biUnion f ∪ T.biUnion f := by ext; simp; grind
      rw [k,union_eq_left.mpr hf]
    rw [base,base,e points hp,e extra he]
  apply gets_of_le (rank_poly hg)
  change cap (base g) (weight g) (S ∪ T) ≤ rank g S
  rw [show rank g S = base g S from h,← hb]
  simpa [mass] using cap_le (base g) (weight g) (Subset.refl (S ∪ T))

def allSources (n : ℕ) := (univ : Finset (Part n)).image src

lemma all_safe (hg : Poly g) : Safe g (allSources n) := by
  intro z hz
  obtain ⟨A,_,rfl⟩ := mem_image.mp hz
  exact (src_eq hg A).le

lemma all_points : (allSources n).biUnion points = univ := by
  ext i
  simp only [mem_biUnion,mem_univ,iff_true]
  exact ⟨src (full n),mem_image_of_mem _ (mem_univ _),by simp [src,points]⟩

lemma all_extra : (allSources n).biUnion extra = univ := by
  ext A
  simp only [mem_biUnion,mem_univ,iff_true]
  exact ⟨src A,mem_image_of_mem _ (mem_univ _),by simp [src,extra]⟩

theorem independent (hg : Poly g) : rank g (allSources n) = ∑ A : Part n, g A.val := by
  have h : rank g (allSources n) = base g (allSources n) := (all_safe hg).tight hg
  rw [h,base,all_points,all_extra,mass]
  have e (A : Part n) : free g A = g A.val - (if A = full n then g univ else 0) := by
    by_cases hA : A = full n
    · subst A; simp [free,full]
    simp [free,hA]
  simp_rw [e,sum_sub_distrib]
  simp

theorem all_get (hg : Poly g) (S : Finset (Label n)) :
    Gets (rank g) (allSources n) S :=
  ((all_safe hg).tight hg).covers hg (by rw [all_points];exact subset_univ _)
    (by rw [all_extra];exact subset_univ _)

open Lean in
run_cmd do
  for n in #[``Safe, ``Tight, ``safe_src, ``safe_vs, ``Safe.add_src, ``Safe.tight, ``Safe.tight_insert, ``Tight.covers, ``allSources, ``all_safe, ``all_points, ``all_extra, ``independent, ``all_get] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertLP
end
