import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.CommonHull
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Nested
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset
namespace Moments
variable {X : Type} [Fintype X] (A B : Layer X) {q : X → ℝ}

/-- Section of the common hull at the prescribed source law. -/
def body (p : X → ℝ) : Set Stats :=
  { y | Sum.elim p y ∈ convexHull ℝ (atoms A B) }

theorem body_compact : IsCompact (body A B q) := by
  let S := convexHull ℝ (atoms A B)
  have h : IsCompact (S ∩ {v | prior v = q}) :=
    (compact (compact_atoms A B)).inter_right (isClosed_eq cont_prior continuous_const)
  have he : body A B q = stat '' (S ∩ {v | prior v = q}) := by
    ext y
    constructor
    · intro hy
      exact ⟨Sum.elim q y,⟨hy,rfl⟩,rfl⟩
    · rintro ⟨v,⟨hv,hv'⟩,rfl⟩
      have hh : Sum.elim q (stat v) = v := by
        rw [← show prior v = q from hv']
        ext j
        cases j <;> rfl
      exact (show Sum.elim q (stat v) ∈ S by rw [hh];exact hv)
  rw [he]
  exact h.image (continuous_pi fun j => continuous_apply (Sum.inr j : X ⊕ Coord))

theorem body_convex : Convex ℝ (body A B q) := by
  intro x hx y hy a b ha hb hab
  have e : Sum.elim q (a • x + b • y) = a • Sum.elim q x + b • Sum.elim q y := by
    ext j
    cases j with
    | inl z =>
      change q z = a * q z + b * q z
      rw [← add_mul,hab,one_mul]
    | inr j => rfl
  change Sum.elim q (a • x + b • y) ∈ convexHull ℝ (atoms A B)
  rw [e]
  exact (convex_convexHull ℝ (atoms A B)) hx hy ha hb hab

def profile (t : Tree q) : Stats :=
  fun j => ∑ i, t.root.w i * row A B (t.first i) (t.second i) j

theorem body_iff {y : Stats} :
    y ∈ body A B q ↔ ∃ t : Tree q, profile A B t = y := by
  change Sum.elim q y ∈ convexHull ℝ (atoms A B) ↔ _
  rw [disjoint_sum (atom_prior A B)]
  constructor
  · rintro ⟨s,f,hf,h⟩
    choose u v he using fun i => (atom_iff A B).mp (hf i)
    refine ⟨⟨s,u,v⟩,funext fun j => ?_⟩
    exact (sum_congr rfl fun i _ => congrArg (s.w i * ·) (congrFun (he i) j)).trans (h j)
  · rintro ⟨t,rfl⟩
    exact ⟨t.root,fun i => row A B (t.first i) (t.second i),
      fun i => (atom_iff A B).mpr ⟨_,_,rfl⟩,fun _ => rfl⟩

theorem body_small {y : Stats} (hy : y ∈ body A B q) :
    ∃ t : Tree q, t.root.n ≤ Fintype.card X + 6 ∧ profile A B t = y := by
  obtain ⟨s,rfl⟩ := (body_iff A B).mp hy
  obtain ⟨u,e,hn,hr,he⟩ := s.root.preserve
    (fun i => row A B (s.first i) (s.second i))
  have hm (i) : Sum.elim (u.r i) (row A B (s.first (e i)) (s.second (e i))) ∈ atoms A B := by
    rw [hr i]
    exact (atom_iff A B).mpr ⟨_,_,rfl⟩
  choose a b h using fun i => (atom_iff A B).mp (hm i)
  refine ⟨⟨u,a,b⟩,by simpa [Coord] using hn,funext fun j => ?_⟩
  exact (sum_congr rfl fun i _ => congrArg (u.w i * ·) (congrFun (h i) j)).trans (he j)

end Moments

open Lean in
run_cmd do
  for n in #[``Moments.body_compact, ``Moments.body_convex, ``Moments.body_iff, ``Moments.body_small] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
