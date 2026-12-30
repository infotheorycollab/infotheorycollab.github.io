import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Splitting
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set
variable {X : Type} [Fintype X] {q : X → ℝ}
abbrev Functional (X : Type) := (X → ℝ) → ℝ

/-- Both private splittings have exactly the same common posterior as mean. -/
structure Tree (q : X → ℝ) where
  root : Split q
  first : ∀ i, Split (root.r i)
  second : ∀ i, Split (root.r i)

namespace Tree

def objective (s : Tree q) (H G K : Functional X) :=
  ∑ i, s.root.w i * (H (s.root.r i) + (s.first i).avg G + (s.second i).avg K)

def outer (H G K : Functional X) : Functional X :=
  fun r => H r + lowerConvexEnvelope G r + lowerConvexEnvelope K r

theorem certificate (s : Tree q) {H G K L M A : Functional X}
    (hl : ConvexOn ℝ (simplex X) L) (hm : ConvexOn ℝ (simplex X) M)
    (ha : ConvexOn ℝ (simplex X) A)
    (h₁ : ∀ r ∈ simplex X, L r ≤ G r) (h₂ : ∀ r ∈ simplex X, M r ≤ K r)
    (h₃ : ∀ r ∈ simplex X, A r ≤ H r + L r + M r) :
    A q ≤ s.objective H G K := by
  refine (s.root.jensen ha h₃).trans ?_
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    ((s.first i).jensen hl h₁)) ((s.second i).jensen hm h₂)) (s.root.weights.1 i)

theorem bounded {f : Functional X} {c : ℝ} (hf : ∀ r ∈ simplex X, c ≤ f r)
    (s : Split q) : c ≤ s.avg f := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hf _ (s.rows i)) (s.weights.1 i))
  rw [← Finset.sum_mul,s.weights.2,one_mul] at hh
  exact hh

theorem glb {f : Functional X} (hf : BddBelow (f '' simplex X)) (hq : q ∈ simplex X) :
    IsGLB (range (fun s : Split q => s.avg f)) (lowerConvexEnvelope f q) := by
  obtain ⟨c,hc⟩ := hf
  apply ConditionallyCompleteLattice.isGLB_csInf _ (range_nonempty_iff_nonempty.mpr ⟨Split.pure hq⟩)
  refine ⟨c,?_⟩
  rintro _ ⟨s,rfl⟩
  exact bounded (fun r hr => hc ⟨r,hr,rfl⟩) s

theorem near {f : Functional X} (hq : q ∈ simplex X) {ε : ℝ} (he : 0 < ε) :
    ∃ s : Split q, s.avg f < lowerConvexEnvelope f q + ε := by
  obtain ⟨_,⟨s,rfl⟩,h⟩ := exists_lt_of_csInf_lt
    (show (range (fun s : Split q => s.avg f)).Nonempty from ⟨_,Split.pure hq,rfl⟩)
    (show lowerConvexEnvelope f q < lowerConvexEnvelope f q + ε from lt_add_of_pos_right _ he)
  exact ⟨s,h⟩

theorem nested_glb {H G K : Functional X} (hq : q ∈ simplex X)
    (hh : BddBelow (H '' simplex X)) (hg : BddBelow (G '' simplex X))
    (hk : BddBelow (K '' simplex X)) :
    IsGLB (range (fun s : Tree q => s.objective H G K))
      (lowerConvexEnvelope (outer H G K) q) := by
  have hb : BddBelow (outer H G K '' simplex X) := by
    obtain ⟨x,hx⟩ := hh
    obtain ⟨y,hy⟩ := hg
    obtain ⟨z,hz⟩ := hk
    refine ⟨x+y+z,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    refine add_le_add (add_le_add (hx ⟨r,hr,rfl⟩) ?_) ?_
    · apply (glb ⟨y,hy⟩ hr (f := G)).2
      rintro _ ⟨s,rfl⟩
      exact bounded (fun p hp => hy ⟨p,hp,rfl⟩) s
    · apply (glb ⟨z,hz⟩ hr (f := K)).2
      rintro _ ⟨s,rfl⟩
      exact bounded (fun p hp => hz ⟨p,hp,rfl⟩) s
  constructor
  · rintro _ ⟨s,rfl⟩
    refine le_trans ((glb hb hq).1 (mem_range_self s.root)) ?_
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      ((glb hg (s.root.rows i)).1 ⟨s.first i,rfl⟩))
      ((glb hk (s.root.rows i)).1 ⟨s.second i,rfl⟩)) (s.root.weights.1 i)
  · intro b hb'
    apply (glb hb hq).2
    rintro _ ⟨r,rfl⟩
    change b ≤ r.avg (outer H G K)
    by_contra! h
    let ε := (b - r.avg (outer H G K))/3
    have he : 0 < ε := by unfold ε; linarith
    choose s hs using fun i => near (f := G) (r.rows i) he
    choose t ht using fun i => near (f := K) (r.rows i) he
    have h₀ : b ≤ (Tree.mk r s t).objective H G K := hb' ⟨_,rfl⟩
    have h₁ : (Tree.mk r s t).objective H G K ≤ r.avg (outer H G K) + 2*ε := by
      have hw : 2*ε = ∑ i, r.w i * (2*ε) := by rw [← Finset.sum_mul,r.weights.2,one_mul]
      unfold Split.avg
      rw [hw,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (r.weights.1 i)
      change H (r.r i) + (s i).avg G + (t i).avg K ≤ outer H G K (r.r i) + 2*ε
      unfold outer
      linarith [hs i,ht i]
    unfold ε at h₁
    linarith

end Tree

open Lean in
run_cmd do
  for n in #[``Tree.certificate, ``Tree.bounded, ``Tree.glb, ``Tree.near, ``Tree.nested_glb] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
