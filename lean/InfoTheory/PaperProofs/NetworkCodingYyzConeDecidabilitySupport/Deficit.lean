import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SourceLoss
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]

namespace Signals
variable {m : ℕ} {F : Signals n m} {h : Space m} {g : Space n}

theorem coloc_distance (hn : 2 ≤ n) (hg : IsPolymatroid n g) (hr : F.Readable h g)
    {r : ℝ} (h1 : r ≤ 1)
    (hs : ∀ A : Part n, g A.val*r ≤ h (F.S A))
    (hi : ∀ A B, A ≠ B → extra h (F.S A) (F.S B) = h (F.S A))
    (hc : ∀ A : Part n, h (F.Z A) ≤ g A.val)
    (hz : ∀ A, extra h (F.S A) (F.Z A) = 0) :
    coneDist g ≤ 5*((n:ℝ)-1)*g univ*(1-r) := by
  let δ := g univ * (1-r)
  have h0 : 0 ≤ g univ := hg.1 ▸ hg.2.1 _ _ (empty_subset _)
  have hd : 0 ≤ δ := mul_nonneg h0 (sub_nonneg.mpr h1)
  have hA (A : Part n) : g A.val - δ ≤ h (F.S A) := by
    have hu := mul_le_mul_of_nonneg_right (hg.2.1 _ _ (subset_univ A.val)) (sub_nonneg.mpr h1)
    unfold δ
    linarith only [hu,hs A]
  have hZ (A : Part n) : extra h (F.Z A) (F.S A) ≤ δ := by
    have ht := hz A
    unfold extra at ht ⊢
    rw [union_comm] at ht
    linarith only [ht,hc A,hA A]
  refine (paired_distance hn hg.1 hr hd hd (fun A B he => ?_) hZ).trans_eq ?_
  · rw [hi A B he]; exact hA A
  · unfold δ;ring

theorem index_distance (hn : 2 ≤ n) (hg : IsPolymatroid n g) (hr : F.Readable h g)
    {r : ℝ} (h1 : r ≤ 1) (hb : 0 ≤ total g)
    (hs : ∀ A B : Part n, A ≠ B →
      g A.val*r - (1-r)*total g ≤ extra h (F.S A) (F.S B))
    (hz : ∀ A, F.Z A = F.S A) :
    coneDist g ≤ 2*((n:ℝ)-1)*(g univ+total g)*(1-r) := by
  have h0 : 0 ≤ g univ := hg.1 ▸ hg.2.1 _ _ (empty_subset _)
  have hd := mul_nonneg (add_nonneg h0 hb) (sub_nonneg.mpr h1)
  apply (paired_distance hn hg.1 hr hd (le_refl (0:ℝ)) ?_ ?_).trans_eq
  · ring
  · intro A B he
    have hu := mul_le_mul_of_nonneg_right (hg.2.1 _ _ (subset_univ A.val)) (sub_nonneg.mpr h1)
    linarith only [hu,hs A B he]
  · intro A
    simp [hz,extra]

end Signals
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Signals.coloc_distance, ``Gadget.Signals.index_distance] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
