import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ColLocal
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]
namespace Col
variable (w : Label n → ℕ)

open Dag Expansion
variable (u : Finset (Label n) → ℝ)


lemma delivery (hu : Poly u) (hw : ∀ z, 0 < w z) (hc : ∀ z, u {z} ≤ w z)
    (hd : ∀ p, u (insert (src (target p)) (side p)) = u (side p)) :
    (system (dag w)).decoded (mapped w u) := by
  intro p hp
  obtain ⟨⟨v,i⟩,hvi,rfl⟩ := mem_image.mp hp
  have he : (dag w).dem v i = true := (mem_filter.mp hvi).2
  obtain ⟨a,rfl⟩ := (number w).surjective v
  obtain ⟨j,rfl⟩ := (frag w).surjective i
  rw [dem] at he
  change mapped w u (insert (s _ (frag w j)) (localView w a)) = mapped w u (localView w a)
  cases he with
  | source A k =>
    apply Expansion.copy
    rw [color_src]
    exact singleton_subset_iff.mpr (store_rows w (src A) ((mem_row ..).mpr rfl))
  | sink p k =>
    apply Expansion.recover w u (color w) hu hw hc (port_rows w (.inr p)) _ (hd p)
    rw [color_src]
    exact singleton_subset_iff.mpr ((mem_row ..).mpr rfl)

lemma weight_count :
    (system (dag w)).src.card = ∑ A : Part n, w (src A) := by
  rw [(counts (dag w)).1]
  simp [dag,K,Fragment,Fintype.card_sigma]

lemma independent (hu : Poly u) (hw : ∀ z, 0 < w z) (hc : ∀ z, u {z} = w z)
    (hi : u (univ.image src) = ∑ A : Part n, (w (src A):ℝ)) :
    (system (dag w)).independent (mapped w u) := by
  have hs (i) (hi' : i ∈ (system (dag w)).src) : mapped w u {i} = 1 := by
    obtain ⟨z,hz⟩ := singleton_source w hi'
    exact Expansion.unit w u _ hu hw hc hz
  unfold System.independent
  rw [sum_congr rfl hs,sum_const,nsmul_eq_mul,mul_one,weight_count,Nat.cast_sum]
  unfold mapped pulled
  rw [source_rows,exact_rows w u hu hw (fun z => (hc z).le),hi]

lemma feasible (hu : Poly u) (hw : ∀ z, 0 < w z) (hc : ∀ z, u {z} = w z)
    (hd : ∀ p, u (insert (src (target p)) (side p)) = u (side p)) :
    (system (dag w)).positiveRank (mapped w u) 1 := by
  refine ⟨delivery w u hu hw (fun z => (hc z).le) hd,zero_le_one,?_,?_⟩
  · intro i hi
    obtain ⟨z,hz⟩ := singleton_source w hi
    exact (Expansion.unit w u _ hu hw hc hz).ge
  · intro i hi
    obtain ⟨z,hz⟩ := singleton_edge w hi
    exact (Expansion.unit w u _ hu hw hc hz).le

end Col
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Col.delivery, ``Gadget.Col.weight_count, ``Gadget.Col.independent, ``Gadget.Col.feasible] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
