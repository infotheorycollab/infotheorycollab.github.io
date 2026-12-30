import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ColRead
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]
namespace Col
variable (w : Label n → ℕ)

open Dag
variable {h : Sites w → ℝ}

variable {r : ℝ}

lemma store_bound (hp : IsPolymatroid _ h)
    (hf : (system (dag w)).positiveRank h r) (l : Label n) :
    h (received w l) ≤ w l := by
  have hb (z) (hz : z ∈ received w l) : h {z} ≤ 1 := by
    obtain ⟨k,rfl⟩ := stored_input w l hz
    exact hf.2.2.2 _ (mem_compl.mpr (edge_label _ _))
  have hc : (received w l).card ≤ w l := by
    let f (k : Fin (w l)) := e (dag w) (arc w (.recv (trunk w l k) trivial))
    have hu : received w l ⊆ univ.image f := by
      intro z hz
      obtain ⟨k,hk⟩ := stored_input w l hz
      exact mem_image.mpr ⟨k,mem_univ _,hk.symm⟩
    exact (card_le_card hu).trans (card_image_le.trans_eq (by simp))
  exact (sum_bound hp _).trans ((sum_le_sum hb).trans (by simpa using hc))

lemma mass (hp : IsPolymatroid _ h) (hi : (system (dag w)).independent h)
    (hf : (system (dag w)).positiveRank h r) (A : Part n) :
    (w (src A):ℝ)*r ≤ h (sourcesOf w A) := by
  rw [source_sum hp hi (source_subset w A)]
  have hh := sum_le_sum (s:=sourcesOf w A) (fun i hi => hf.2.2.1 i (source_subset w A hi))
  rwa [sum_const,nsmul_eq_mul,source_size] at hh

lemma independence (hp : IsPolymatroid _ h) (hi : (system (dag w)).independent h)
    {A B : Part n} (hne : A ≠ B) :
    extra h (sourcesOf w A) (sourcesOf w B) = h (sourcesOf w A) := by
  rw [extra,source_sum hp hi (union_subset (source_subset w A) (source_subset w B)),
    sum_union (source_sep w hne),source_sum hp hi (source_subset w A),
    source_sum hp hi (source_subset w B),add_sub_cancel_right]

theorem rate_le (hw : ∀ z, 0 < w z) (hp : IsPolymatroid _ h)
    (hi : (system (dag w)).independent h) (hf : (system (dag w)).positiveRank h r) :
    r ≤ 1 := by
  let A := full n
  have he := read_source w hp hf.1 A (store w (src A)) (Ask.source A)
  have hh : h (sourcesOf w A) ≤ h (received w (src A)) :=
    (hp.2.1 _ _ subset_union_left).trans_eq (sub_eq_zero.mp he)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < w (src A) by exact_mod_cast hw _)
  rw [mul_one]
  exact (mass w hp hi hf A).trans (hh.trans (store_bound w hp hf _))

end Col
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Col.store_bound, ``Gadget.Col.mass, ``Gadget.Col.independence, ``Gadget.Col.rate_le] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
