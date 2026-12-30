import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseMean

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {I : Type} {p : ℝ}

lemma abel_step (hp : p ∈ Ioo (0:ℝ) (1/2)) (x w z : I → ℝ)
    (hx : ∀ i, x i ∈ Icc 0 (c p)) (hw : ∀ i, w i ∈ Icc (0:ℝ) 1)
    (hf : ∀ i, x i = 0 ∨ w i = f p (x i))
    (ho : ∀ i j, w i ≤ w j → x j ≤ x i)
    {m E : ℝ} (hm : 0 ≤ m) (hE : 0 ≤ E) (S : Finset I)
    (hc : ∀ i ∈ S, 0 < w i → ∀ A ⊆ S, (∀ j ∈ A, w i ≤ w j) →
      (∑ j ∈ A, z j) ≤ m*x i + E)
    {r b : ℝ} (hr : 0 ≤ r) (hb : b ∈ Icc (0:ℝ) 1)
    (hxr : ∀ i ∈ S, x i ≤ r) (hbw : ∀ i ∈ S, b ≤ w i) :
    ∃ e v, DepthSum p S.card e v ∧ e ≤ r ∧
      (∑ i ∈ S, z i * (w i-b)) ≤ m*(v-e*b)+E*(1-b) := by
  induction S using Finset.strongInductionOn generalizing b r with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨i,hi,hmin⟩ := S.exists_min_image w hS
      have hh (j : I) (hj : j ∈ S.erase i) := hmin j (Finset.mem_of_mem_erase hj)
      obtain ⟨e,v,hv,he,hz⟩ := ih (S.erase i) (Finset.erase_ssubset hi)
        (fun j hj h A ha => hc j (Finset.mem_of_mem_erase hj) h A
          (ha.trans (Finset.erase_subset _ _))) (hx i).1 (hw i)
        (fun j hj => ho _ _ (hh j hj)) hh
      have hcard : S.card = (S.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
      rw [hcard]
      refine ⟨x i,v+(x i-e)*f p (x i),hv.next he,hxr i hi,?_⟩
      have heq : (x i-e)*f p (x i) = (x i-e)*w i := by
        rcases hf i with h|h
        · rw [show e = x i by linarith [hv.nonneg],sub_self,zero_mul,zero_mul]
        · rw [h]
      rw [heq]
      have hz' : (∑ j ∈ S, z j * (w j-w i)) ≤ m*(v-e*w i)+E*(1-w i) := by
        rw [← Finset.sum_erase_add _ _ hi,sub_self,mul_zero,add_zero]
        exact hz
      have hid : (∑ j ∈ S, z j * (w j-b)) =
          (∑ j ∈ S, z j * (w j-w i)) + (∑ j ∈ S, z j)*(w i-b) := by
        rw [Finset.sum_mul,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hid]
      rcases (hw i).1.eq_or_lt with h|h
      · have hzero : b = 0 := by linarith [hbw i hi,hb.1]
        rw [← h] at hz' ⊢; rw [hzero]
        linarith
      · have hc' := hc i hi h S (Finset.Subset.refl _) hmin
        linarith [mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr (hbw i hi))]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      exact ⟨0,0,DepthSum.zero,hr,by simpa using mul_nonneg hE (sub_nonneg.mpr hb.2)⟩

open Lean in
run_cmd do
  for n in #[``abel_step] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
