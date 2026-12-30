import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalBase
import Mathlib.Analysis.Convex.Jensen
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Set Structure

private lemma ham_range (t : Atom) (g : Bits → Bool) :
    expCost (law t) (fun i => ham (src i) (g i)) ∈ Icc (0:ℝ) 1 := by
  have h (i : Bits) : ham (src i) (g i) ∈ Icc (0:ℝ) 1 := by
    unfold ham
    split <;> simp
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg ((law t).nonneg i) (h i).1
  · refine le_trans (Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right ((law t).nonneg i) (h i).2) (law t).sum_one.le

/-- Transfer a lossless slice converse to the region. The central distortion
constraint forces every positive-weight slice to have zero central cost. -/
theorem aggregate (f : ℝ → ℝ) (hf : ConvexOn ℝ (Icc 0 1) f)
    (ha : AntitoneOn f (Icc 0 1)) (eg : Bool)
    (h : ∀ t : Atom, costs dHam fair t 2 = 0 → (eg = true → t ∈ fixed fair Bool Bool Bool) →
      f ((costs dHam fair t 3 + costs dHam fair t 4)/2) ≤ costs dHam fair t 5)
    {D : ℝ} (hD : D ∈ Icc 0 1) :
    ∀ x ∈ {r | ∃ u v a b, caps u v 0 a b ∈ raw dHam fair eg ∧
      (a+b)/2 ≤ D ∧ r = u+v}, f D ≤ x := by
  rintro x ⟨u,v,a,b,⟨n,w,z,⟨hw,_,hc⟩,hz⟩,hab,rfl⟩
  let d := fun i => (costs dHam fair (z i) 3 + costs dHam fair (z i) 4)/2
  have hm (i : Fin n) : d i ∈ Icc (0:ℝ) 1 := by
    have l : costs dHam fair (z i) 3 ∈ Icc (0:ℝ) 1 := ham_range (z i) fst
    have r : costs dHam fair (z i) 4 ∈ Icc (0:ℝ) 1 := ham_range (z i) snd
    unfold d
    constructor <;> linarith [l.1,r.1,l.2,r.2]
  have hcen : ∑ i, w i * costs dHam fair (z i) 2 ≤ 0 := by
    simpa [cap,caps] using hc 2
  have hl : ∑ i, w i * costs dHam fair (z i) 3 ≤ a := by
    simpa [cap,caps] using hc 3
  have hr : ∑ i, w i * costs dHam fair (z i) 4 ≤ b := by
    simpa [cap,caps] using hc 4
  have hs : ∑ i, w i * costs dHam fair (z i) 5 ≤ u+v := by
    simpa [cap,caps] using hc 5
  have hd : ∑ i, w i • d i ≤ D := by
    simp only [d,smul_eq_mul,← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib]
    linarith
  have hw' : ∀ i ∈ Finset.univ, 0 ≤ w i := fun i _ => hw.1 i
  have md := hf.1.sum_mem hw' hw.2 (fun i _ => hm i)
  refine le_trans (ha md hD hd) ((hf.map_sum_le hw' hw.2 (fun i _ => hm i)).trans
    (le_trans (Finset.sum_le_sum ?_) hs))
  intro i hi
  rw [smul_eq_mul]
  rcases (hw.1 i).eq_or_lt with he|hp
  · simp [← he]
  have hc0 (j : Fin n) : 0 ≤ costs dHam fair (z j) 2 := (ham_range (z j) ctr).1
  have hle : w i * costs dHam fair (z i) 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun j => w j * costs dHam fair (z j) 2)
      (fun j _ => mul_nonneg (hw.1 j) (hc0 j)) hi).trans hcen
  have hzero := le_antisymm (nonpos_of_mul_nonpos_right hle hp) (hc0 i)
  exact mul_le_mul_of_nonneg_left (h (z i) hzero (fun he => hz he i)) hp.le

open Lean in
run_cmd do
  for n in #[``aggregate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end
