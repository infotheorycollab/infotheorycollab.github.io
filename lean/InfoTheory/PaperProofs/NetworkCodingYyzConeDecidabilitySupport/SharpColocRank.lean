import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SharpColoc

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Sharp
open InfoTheory.Bridge
open scoped Classical

namespace Coloc

variable (o k d t r : ℕ)
local notation "Ω" => Space o k d t r

lemma independent : (ProbDist.uniform : ProbDist Ω) =
    (ProbDist.uniform : ProbDist (Small o k d)).prod
      (ProbDist.uniform : ProbDist (Large o k d t r)) := indep _ _

lemma sources :
    H (Prod.fst : Ω → _) = (o:ℝ)+k+4*d ∧
    H (Prod.snd : Ω → _) = (o:ℝ)+k+6*d+t+r := by
  constructor
  · rw [full (Prod.fst : Ω → _) (fun _ _ => rfl) (fun a => ⟨(a,0),rfl⟩) (o+k+4*d) (by
      simp only [Small,Shared,Fintype.card_prod,card_bits,← pow_add]
      congr 1; omega)]
    push_cast <;> ring
  rw [full (Prod.snd : Ω → _) (fun _ _ => rfl) (fun b => ⟨(0,b),rfl⟩) (o+k+6*d+t+r) (by
    simp only [Large,VA,Shared,Fintype.card_prod,card_bits,← pow_add]
    congr 1; omega)]
  push_cast <;> ring

lemma z_caps :
    H (z1 : Ω → _) = (o:ℝ)+k+5*d ∧
    H (zQ : Ω → _) = (o:ℝ)+k+7*d+t+r := by
  constructor
  · rw [full (z1 : Ω → _) (fun _ _ => rfl)
      (fun y => ⟨(y.1,y.2,0),rfl⟩) (o+k+5*d) (by
        simp only [Small,Shared,Fintype.card_prod,card_bits,← pow_add]
        congr 1; omega)]
    push_cast <;> ring
  rw [full (zQ : Ω → _) (fun _ _ => rfl)
    (fun y => ⟨((y.2,0),y.1),rfl⟩) (o+k+7*d+t+r) (by
      simp only [Large,VA,Shared,Fintype.card_prod,card_bits,← pow_add]
      congr 1; omega)]
  push_cast <;> ring

lemma v_caps : H (v1 : Ω → _) = (o:ℝ)+k+5*d ∧ H (v2 : Ω → _) = (o:ℝ)+2*d+t := by
  constructor
  · rw [full (v1 : Ω → _) (fun _ _ => rfl)
      (fun y => ⟨(0,0,y,0),rfl⟩) (o+k+5*d) (by
        simp only [VA,Shared,Fintype.card_prod,card_bits,← pow_add]
        congr 1; omega)]
    push_cast <;> ring
  have ha (x y : Ω) : v2 (x+y) = v2 x + v2 y := by
    simp [v2,v1,Prod.mk_add_mk,add_sub_add_comm]
  have hs : Function.Surjective (v2 : Ω → _) := by
    rintro ⟨u,a,b,v⟩
    exact ⟨((a,0),b,((u,0),0,0,0),v,0),by simp [v2,v1]⟩
  rw [full _ ha hs (o+2*d+t) (by
    simp only [Fintype.card_prod,card_bits,← pow_add]
    congr 1; omega)]
  push_cast <;> ring

lemma w_caps : H (w : Ω → _) = (o:ℝ)+k+5*d ∧
    H (wp : Ω → _) = 2*(d:ℝ)+t+r ∧ H (wpp : Ω → _) = (k:ℝ) := by
  have ha (x y : Ω) : w (x+y) = w x + w y := by
    simp [w,v1,Prod.mk_add_mk,add_sub_add_comm]
  have hs : Function.Surjective (w : Ω → _) := by
    rintro ⟨u,a,b,c⟩
    exact ⟨((0,u,a+b,c),0,(0,b,0,0),0),by simp [w,v1]⟩
  refine ⟨?_,?_,full (wpp : Ω → _) (fun _ _ => rfl)
    (fun y => ⟨(0,0,((0,y),0),0),rfl⟩) k (card_bits _)⟩
  · rw [full _ ha hs (o+k+5*d) (by
      simp only [Shared,Fintype.card_prod,card_bits,← pow_add]
      congr 1; omega)]
    push_cast <;> ring
  rw [full (wp : Ω → _) (fun _ _ => rfl)
    (fun y => ⟨(0,0,(0,0,0,y.1),y.2),rfl⟩) (2*d+t+r) (by
      simp only [Fintype.card_prod,card_bits,← pow_add,Nat.add_assoc])]
  push_cast <;> ring

theorem sharp : H (pair (v1 : Ω → _) v2) = (o:ℝ)+k+2*d+t+5*d := by
  rw [joint_eq, full (joint : Ω → _) (fun _ _ => rfl)
    (fun y => ⟨((y.2.1,0),y.2.2.1,y.1,y.2.2.2,0),rfl⟩) (o+k+2*d+t+5*d) (by
      simp only [VA,Shared,Fintype.card_prod,card_bits,← pow_add]
      congr 1; omega)]
  push_cast <;> ring

end Coloc

open Lean in
run_cmd do
  for n in #[``Coloc.independent, ``Coloc.sources, ``Coloc.z_caps, ``Coloc.v_caps, ``Coloc.w_caps, ``Coloc.sharp] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Sharp
end
