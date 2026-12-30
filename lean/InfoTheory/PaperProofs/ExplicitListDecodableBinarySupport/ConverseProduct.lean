import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseTrial

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {M U α β : Type} [Fintype M] [Fintype U] [Nonempty M] [Nonempty U]
    (X : M → α) (hi : Function.Injective X)
include hi

lemma fst_size (w : M × U) : size (fun v : M × U => X v.1) w = (Fintype.card U:ℝ) := by
  have he : cell (fun v : M × U => X v.1) w =
      Finset.univ.image (fun u : U => (w.1,u)) := by
    ext v
    simp [hi.eq_iff,Prod.ext_iff,eq_comm]
  rw [size,he,Finset.card_image_of_injective _ (fun x y h => congrArg Prod.snd h),
    Finset.card_univ]

lemma fst_entropy :
    av (z trivObs (fun v : M × U => X v.1)) = log (Fintype.card M) := by
  have he : z trivObs (fun v : M × U => X v.1) =
      fun _ => log (Fintype.card M) := by
    funext w
    rw [z_triv,fst_size X hi,Fintype.card_prod,Nat.cast_mul,
      log_mul (by positivity) (by positivity),add_sub_cancel_right]
  rw [he,av_const]

lemma noise_entropy (Y : M × U → β) (hy : ∀ x : M, Function.Injective (fun u => Y (x,u))) :
    av (z (fun v : M × U => X v.1) Y) = log (Fintype.card U) := by
  have he : z (fun v : M × U => X v.1) Y = fun _ => log (Fintype.card U) := by
    funext w
    have hh : cell (pair (fun v : M × U => X v.1) Y) w = {w} := by
      ext v
      rw [mem_cell,Finset.mem_singleton]
      constructor
      · obtain ⟨x,u⟩ := v
        obtain ⟨y,b⟩ := w
        simp only [pair,Prod.mk.injEq,hi.eq_iff]
        rintro ⟨rfl,h⟩
        exact ⟨rfl,hy _ h⟩
      · rintro rfl; rfl
    rw [z,fst_size X hi,size,hh]
    simp
  rw [he,av_const]


open Lean in
run_cmd do
  for n in #[``fst_size, ``fst_entropy, ``noise_entropy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
