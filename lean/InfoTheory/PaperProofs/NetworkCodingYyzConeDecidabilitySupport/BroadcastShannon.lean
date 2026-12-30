import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.BroadcastRank
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Leak
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n] (w : Label n → ℕ) (hw : ∀ z, 0 < w z)

set_option maxHeartbeats 1200000
lemma lp_cut : ∀ r ∈ (Dag.system ((ic w hw).dag 1)).linearRates, r ≤ 1 := by
  rintro r ⟨h,hp,hi,ht,hf⟩
  have he := (ic w hw).common_cut 1 (orig n) (aux n) separate.symm
    (by
      intro i hi
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
      obtain ⟨s,_,rfl⟩ := mem_image.mp hl
      exact request_mem w hw (.all s)) hp hi ht hf
  have ha : (∑ i ∈ aux n, ((ic w hw).w i:ℝ)) = (bandwidth w:ℝ) := by
    simpa only [mul_one] using sum_aux (r:=1) w (fun i => ((ic w hw).w i:ℝ))
      (fun i => by rw [mul_one];rfl)
  rw [ha] at he
  have hb : (0:ℝ) < bandwidth w := by exact_mod_cast (ic w hw).hbc
  exact le_of_mul_le_mul_left (he.trans_eq (mul_one (bandwidth w:ℝ)).symm) hb

def relabel (n : ℕ) [NeZero n] :
    Fin (countLabels n) ⊕ Unit ≃ Label n ⊕ Unit :=
  Equiv.sumCongr (number n).symm (Equiv.refl _)

theorem index_shannon {g : Space n} {D : ℕ} (hg : IsPolymatroid n g)
    (hd : ∀ z, (w z:ℝ) = D * weight g z) :
    (Dag.system ((ic w hw).dag 1)).linearOptimum = 1 := by
  obtain ⟨u,hu,hi,hb,he,hdem⟩ := CertLP.masked g (poly_convert hg)
  let v := fun (A : Finset (Fin (countLabels n) ⊕ Unit)) => (D:ℝ) * u (A.image (relabel n))
  have hv : Poly v := by
    have h := CertLP.cover_poly hu (fun i => {relabel n i})
    simp only [biUnion_singleton] at h
    exact poly_scale h (Nat.cast_nonneg D)
  have ha : (IC.allMessages (n:=countLabels n)).image (relabel n) =
      (univ : Finset (Label n)).image Sum.inl := by
    rw [IC.allMessages,image_image]
    have h : (relabel n) ∘ Sum.inl = Sum.inl ∘ (number n).symm := rfl
    rw [h,← image_image,image_univ_of_surjective (number n).symm.surjective]
  have h1 : 1 ∈ (Dag.system ((ic w hw).dag 1)).linearRates := by
    apply (ic w hw).lp_one v hv
    · rintro (i|⟨⟩)
      · have hs := hi {(number n).symm i}
        rw [image_singleton,sum_singleton] at hs
        simp only [v,image_singleton]
        change (D:ℝ) * u {Sum.inl ((number n).symm i)} = w ((number n).symm i)
        rw [hs,hd]
      · simp only [v,image_singleton]
        change (D:ℝ) * u {Sum.inr ()} = bandwidth w
        rw [hb,bandwidth_eq hd]
    · unfold v
      rw [ha,hi,mul_sum]
      exact Fintype.sum_equiv (number n) _ _ (fun i => by simp [ic,hd])
    · simp only [v,ha,image_univ_of_surjective (relabel n).surjective,he,hi]
    · rintro ⟨⟨i,S⟩,hp⟩
      obtain ⟨z,A,hz,h1,h2⟩ := (request_iff w hw (i,S)).mp hp
      change number n z = i at h1
      change listed A = S at h2
      subst i S
      have hh : ((listed A).image (Sum.inl (β:=Unit))).image (relabel n) =
          A.image Sum.inl := by
        simp [listed,image_image,Function.comp_def,relabel]
      simp only [v,image_insert,hh]
      simpa [relabel] using congrArg ((D:ℝ) * ·) (hdem z A hz)
  exact (show IsGreatest (Dag.system ((ic w hw).dag 1)).linearRates 1 from
    ⟨h1,fun _ h => lp_cut w hw _ h⟩).csSup_eq

end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.lp_cut, ``Gadget.index_shannon] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
