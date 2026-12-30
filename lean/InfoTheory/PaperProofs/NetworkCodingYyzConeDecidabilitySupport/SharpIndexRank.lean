import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SharpBroadcast

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Sharp
open InfoTheory.Bridge
open scoped Classical

namespace Index
variable (o k d e t r : ℕ)
local notation "Ω" => Space o k d e t r

lemma v1_cap : HC (v1 : Ω → _) = (o:ℝ)+k+2*(d+e) := by
  have ha (x y : Ω) : pair b v1 (x+y) = pair b v1 x + pair b v1 y := by
    simp [pair,add_b,v1,Prod.mk_add_mk]
  have hs : Function.Surjective (pair (b : Ω → _) v1) := by
    rintro ⟨u,a⟩
    exact ⟨((u,0),0,a,0),by simp [pair,b,v1]⟩
  rw [HC,entropy_b,full _ ha hs (o+k+2*d+3*e) (by
    simp only [VA,Common,Fintype.card_prod,card_bits,← pow_add]
    congr 1 <;> omega)]
  push_cast <;> ring

lemma v2_cap : HC (v2 : Ω → _) = (o:ℝ)+e+t := by
  have ha (x y : Ω) : pair b v2 (x+y) = pair b v2 x + pair b v2 y := by
    simp [pair,add_b,v2,v1,Prod.mk_add_mk]
  have hs : Function.Surjective (pair (b : Ω → _) v2) := by
    rintro ⟨u,a,v,f⟩
    exact ⟨((u+v,0),v,((a,0),0),f,0),by simp [pair,b,v2,v1]⟩
  rw [HC,entropy_b,full _ ha hs (o+2*e+t) (by
    simp only [Fintype.card_prod,card_bits,← pow_add]
    congr 1 <;> omega)]
  push_cast <;> ring

lemma wp_cap : HC (wp : Ω → _) = (d:ℝ)+e+t+r := by
  have ha (x y : Ω) : pair b wp (x+y) = pair b wp x + pair b wp y := by
    simp [pair,add_b,wp,v1,Prod.mk_add_mk]
  have hs : Function.Surjective (pair (b : Ω → _) wp) := by
    rintro ⟨u,a,f,l⟩
    exact ⟨((u,0),0,(0,0,a),f,l),by simp [pair,b,wp,v1]⟩
  rw [HC,entropy_b,full _ ha hs (d+2*e+t+r) (by
    simp only [Fintype.card_prod,card_bits,← pow_add]
    congr 1 <;> omega)]
  push_cast <;> ring

lemma wpp_cap : HC (wpp : Ω → _) = (k:ℝ) := by
  have ha (x y : Ω) : pair b wpp (x+y) = pair b wpp x + pair b wpp y := by
    simp [pair,add_b,wpp,v1,Prod.mk_add_mk]
  have hs : Function.Surjective (pair (b : Ω → _) wpp) := by
    rintro ⟨u,a⟩
    exact ⟨((u,0),0,((0,a),0),0),by simp [pair,b,wpp,v1]⟩
  rw [HC,entropy_b,full _ ha hs (k+e) (by
    simp only [Fintype.card_prod,card_bits,← pow_add]
    congr 1 <;> omega)]
  push_cast <;> ring

lemma w_cap : HC (w : Ω → _) = (o:ℝ)+k+2*(d+e) := by
  have ha (x y : Ω) : pair b w (x+y) = pair b w x + pair b w y := by
    simp [pair,add_b,w,add_sub_add_comm,v1,Prod.mk_add_mk]
  have hs : Function.Surjective (pair (b : Ω → _) w) := by
    rintro ⟨u,a,f,g⟩
    exact ⟨((u,a,f+g),0,(0,g,0),0),by simp [pair,b,w,v1]⟩
  rw [HC,entropy_b,full _ ha hs (o+k+2*d+3*e) (by
    simp only [Common,Fintype.card_prod,card_bits,← pow_add]
    congr 1 <;> omega)]
  push_cast <;> ring

lemma joint_cap : HC (joint : Ω → _) = (o:ℝ)+k+e+t+2*d+2*e := by
  have ha (x y : Ω) : pair b joint (x+y) = pair b joint x + pair b joint y := by
    simp [pair,add_b,joint,v1,Prod.mk_add_mk]
  have hs : Function.Surjective (pair (b : Ω → _) joint) := by
    rintro ⟨u,a,f,g⟩
    exact ⟨((u+f,0),f,a,g,0),by simp [pair,b,joint,v1]⟩
  rw [HC,entropy_b,full _ ha hs (o+k+2*d+4*e+t) (by
    simp only [VA,Common,Fintype.card_prod,card_bits,← pow_add]
    congr 1 <;> omega)]
  push_cast <;> ring

theorem sharp : HC (pair (v1 : Ω → _) v2) = (o:ℝ)+k+e+t+2*d+2*e := by
  rw [joint_eq,joint_cap]

end Index

open Lean in
run_cmd do
  for n in #[``Index.v1_cap, ``Index.v2_cap, ``Index.wp_cap, ``Index.wpp_cap, ``Index.w_cap, ``Index.joint_cap, ``Index.sharp] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Sharp
end
