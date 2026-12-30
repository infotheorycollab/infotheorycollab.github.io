import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GadgetIC
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.EelContraction
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Decoding
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]

open IC
abbrev countLabels (n : ℕ) := Fintype.card (Label n)
variable {w : Label n → ℕ} {hw : ∀ l, 0 < w l}
  {r : ℝ} {x : Space (countLabels n + 1)}

def orig (n : ℕ) := listed (univ.image (src (n:=n)))
def aux (n : ℕ) := listed (univ.image (sig (n:=n)))

lemma partition : aux n ∪ orig n = univ := by
  ext i
  obtain ⟨l,rfl⟩ := (number n).surjective i
  cases l <;> simp [aux,orig,listed,sig,src]

lemma separate : Disjoint (aux n) (orig n) := by
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hl
  simpa [orig,listed,sig,src] using hj

lemma all_recovery (hf : (ic w hw).feasible x r) :
    after x univ = after x (orig n) := by
  rw [← partition (n:=n)]
  apply after_closed hf.1
  intro e he
  obtain ⟨l,hl,rfl⟩ := mem_image.mp he
  obtain ⟨s,_,rfl⟩ := mem_image.mp hl
  exact hf.2.2.2.2 _ (request_mem w hw (.all s))

lemma sum_aux (w : Label n → ℕ) (f : Fin (countLabels n) → ℝ)
    (hf : ∀ i, (w ((number n).symm i):ℝ)*r = f i) :
    ∑ i ∈ aux n, f i = (bandwidth w:ℝ)*r := by
  unfold aux listed
  rw [sum_image (number n).injective.injOn,sum_image
    (show Function.Injective (sig (n:=n)) from Sum.inr_injective).injOn]
  simp [← hf,bandwidth,sum_mul]

lemma budget (hf : (ic w hw).feasible x r) :
    before x (orig n) - after x (orig n) ≤ (1-r)*(bandwidth w:ℝ) := by
  have ha := before_le_after hf.1 univ
  rw [all_recovery hf,hf.2.1,← partition (n:=n),sum_union separate] at ha
  have h0 := before_sum hf.1 hf.2.1 (orig n)
  have hb : x {Fin.last (countLabels n)} ≤ bandwidth w := hf.2.2.2.1
  have hc : (bandwidth w:ℝ)*r ≤ ∑ i ∈ aux n, before x {i} := by
    rw [← sum_aux (r:=r) w (fun i => (w ((number n).symm i):ℝ)*r) (fun _ => rfl)]
    exact sum_le_sum (fun i _ => (hf.2.2.1 i).1)
  linarith only [ha,hb,hc,h0]

theorem rate_le_one (hf : (ic w hw).feasible x r) : r ≤ 1 := by
  have h1 := (sub_nonneg.mpr (after_le hf.1 (orig n))).trans (budget hf)
  have h2 : (0:ℝ) < bandwidth w := by exact_mod_cast (ic w hw).hbc
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h1 h2)

end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.partition, ``Gadget.separate, ``Gadget.all_recovery, ``Gadget.sum_aux, ``Gadget.budget, ``Gadget.rate_le_one] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
