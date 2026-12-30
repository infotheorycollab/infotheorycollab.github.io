import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Budget
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]

open IC
variable {w : Label n → ℕ} {hw : ∀ l, 0 < w l}
  {r : ℝ} {x : Space (countLabels n + 1)}

lemma leak_sub (hf : (ic w hw).feasible x r)
    {A : Finset (Fin (countLabels n))} (hA : A ⊆ orig n) :
    before x A - after x A ≤ (1-r)*(bandwidth w:ℝ) := by
  have hp := Known.almostEntropic_isPolymatroid hf.1
  have hm := conditioning hp (show lift A ⊆ lift (orig n) from map_subset_map.mpr hA)
    {Fin.last (countLabels n)}
  apply le_trans _ (budget hf)
  unfold extra at hm
  simp only [singleton_union] at hm
  unfold before after
  rw [contract_apply,contract_apply]
  linarith only [hm]

def sid (A : Part n) := number n (src A)

lemma sid_mem (A : Part n) : sid A ∈ orig n :=
  mem_image_of_mem _ (mem_image_of_mem _ (mem_univ A))

lemma leak_pair (hf : (ic w hw).feasible x r) {A B : Part n} (hne : A ≠ B) :
    (w (src A):ℝ)*r - (1-r)*(bandwidth w:ℝ) ≤
      extra (after x) {sid A} {sid B} := by
  have hh : sid A ≠ sid B := fun e => hne (Sum.inl.inj ((number n).injective e))
  have hp := leak_sub hf (insert_subset (sid_mem A) (singleton_subset_iff.mpr (sid_mem B)))
  have he : before x {sid A,sid B} = before x {sid A} + before x {sid B} := by
    rw [before_sum hf.1 hf.2.1,sum_insert (by simpa using hh),sum_singleton]
  have hs : (w (src A):ℝ)*r ≤ before x {sid A} := by
    simpa [ic,sid] using (hf.2.2.1 (sid A)).1
  rw [extra,singleton_union]
  linarith only [hs,hp,he,after_le hf.1 {sid B}]

lemma bandwidth_eq {g : Space n} {D : ℕ}
    (hd : ∀ l, (w l:ℝ) = D*weight g l) : (bandwidth w:ℝ) = D*total g := by
  simp [bandwidth,total,hd,weight,sig,mul_sum]

end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.leak_sub, ``Gadget.sid_mem, ``Gadget.leak_pair, ``Gadget.bandwidth_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
