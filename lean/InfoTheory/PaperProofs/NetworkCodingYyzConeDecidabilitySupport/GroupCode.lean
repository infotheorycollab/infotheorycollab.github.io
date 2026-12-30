import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupCover
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupTable

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace IC
variable {n : ℕ} (I : IC n)

/-- A code initially defined only on a dependent support extends to every
tuple by announcing a shift and a codeword for a chosen representative. -/
lemma extend {G : Type} [Fintype G] [Nonempty G]
    {X : Fin n → Type} [∀ i, Fintype (X i)] [∀ i, AddCommGroup (X i)]
    {B V : Type} [Fintype B] [Nonempty B] [Fintype V] [Nonempty V]
    (x : G → ∀ i, X i) (b : G → B) (v : G → V) (hv : Function.Surjective v)
    (hk : ∀ g h, x g = x h ↔ v g = v h)
    (hd : ∀ p ∈ I.demands, ∀ g h, b g = b h →
      (∀ i ∈ p.2, x g i = x h i) → x g p.1 = x h p.1) :
    ∃ C : I.Code, (∀ i, bits (C.X i) = bits (X i)) ∧
      bits C.B ≤ (bits (∀ i, X i) - bits V) +
        log2 (log (Fintype.card (∀ i, X i)) + 2) + bits B := by
  classical
  let S := univ.image x
  have hs : S.Nonempty := Finset.univ_nonempty.image x
  have hS : S.card = Fintype.card V := by
    let f : G → S := fun g => ⟨x g,mem_image.mpr ⟨g,mem_univ _,rfl⟩⟩
    have hf : Function.Surjective f := by
      rintro ⟨z,hz⟩
      obtain ⟨g,_,rfl⟩ := mem_image.mp hz
      exact ⟨g,rfl⟩
    rw [← Fintype.card_coe]
    exact card_transfer f v hf hv (fun g h => by rw [Subtype.ext_iff]; exact hk g h)
  let l := ShiftCover.size (Fintype.card (∀ i, X i)) S.card
  obtain ⟨a,ha⟩ := ShiftCover.cover hs
  choose j hj using ha
  have he : ∀ w, ∃ g, x g = w - a (j w) := by
    intro w
    obtain ⟨g,_,hg⟩ := mem_image.mp (hj w)
    exact ⟨g,hg⟩
  choose g hg using he
  letI : NeZero l := ⟨by unfold l ShiftCover.size; omega⟩
  let C : I.Code := {
    X := X
    B := Fin l × B
    enc := fun w => (j w,b (g w))
    valid := by
      intro p hp u w hw hs
      obtain ⟨h1,h2⟩ := Prod.mk.inj hw
      have t := hd p hp (g u) (g w) h2 (by
        intro i hi
        rw [hg,hg,Pi.sub_apply,Pi.sub_apply,h1,hs i hi])
      rw [hg,hg,Pi.sub_apply,Pi.sub_apply,h1] at t
      exact sub_left_inj.mp t }
  refine ⟨C,fun _ => rfl,?_⟩
  change bits (Fin l × B) ≤ _
  rw [bits_prod]
  refine add_le_add ?_ le_rfl
  have k := ShiftCover.overhead (card_pos.mpr hs) (card_le_univ S)
  change log2 l ≤ _ at k
  rw [hS] at k
  unfold bits
  rw [Fintype.card_fin]
  exact k

def side (A : Finset (Fin n)) := insert (Fin.last n) (lift A)

lemma finite_code (T : Cosets (n+1)) :
    ∃ C : I.Code, (∀ i, bits (C.X i) = before T.rank {i}) ∧
      bits C.B ≤ ((∑ i, before T.rank {i}) - before T.rank univ) +
        log2 ((∑ i, before T.rank {i}) * log 2 + 2) +
        (T.rank {Fin.last n} + ∑ p ∈ I.demands,
          (after T.rank (insert p.1 p.2) - after T.rank p.2)) := by
  let x (g : T.G) := fun i : Fin n => T.val i.castSucc g
  let b (g : T.G) := (T.val (Fin.last n) g,
    fun p : I.demands => T.tag (side p.val.2) p.val.1.castSucc g)
  have hk : ∀ g h, x g = x h ↔ T.view (lift univ) g = T.view (lift univ) h := by
    intro g h
    rw [T.view_eq]
    simp [lift,x,funext_iff]
  have hd : ∀ p ∈ I.demands, ∀ g h, b g = b h →
      (∀ i ∈ p.2, x g i = x h i) → x g p.1 = x h p.1 := by
    intro p hp g h e hside
    have h1 := congrArg Prod.fst e
    have h2 := congrFun (congrArg Prod.snd e) ⟨p,hp⟩
    apply (T.tag_eq (side p.2) p.1.castSucc (g:=g) (h:=h) ?_).mp h2
    apply T.view_eq.mpr
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact h1
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact hside j hj
  obtain ⟨C,hc,hu⟩ := I.extend x b (T.view (lift univ)) (T.view_onto _) hk hd
  have h1 : ∀ i : Fin n, bits (T.X i.castSucc) = before T.rank {i} := by
    intro i
    simp [before,lift,T.singleton]
  refine ⟨C,fun i => (hc i).trans (h1 i),hu.trans_eq ?_⟩
  have he : ∀ X : Type, [Fintype X] → log (Fintype.card X) = bits X * log 2 := by
    intro X _
    exact (div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm
  rw [he,bits_pi (fun i : Fin n => T.X i.castSucc),bits_prod,
    bits_pi (fun p : I.demands => T.Label (side p.val.2) p.val.1.castSucc)]
  simp_rw [h1,T.tag_bits,← T.singleton]
  rw [← Finset.sum_attach I.demands]
  congr 2
  apply sum_congr rfl
  intro p hp
  simp only [after,contract_apply,sub_sub_sub_cancel_right,lift,map_insert,side]
  rw [insert_comm]
  rfl

end IC

open Lean in
run_cmd do
  for n in #[``IC.extend, ``IC.finite_code] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
