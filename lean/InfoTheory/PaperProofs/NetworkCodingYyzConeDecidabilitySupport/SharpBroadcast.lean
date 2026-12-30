import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SharpIndex

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Sharp
open InfoTheory.Bridge
open scoped Classical

namespace Index
variable (o k d e t r : ℕ)
local notation "Ω" => Space o k d e t r

lemma independent : (ProbDist.uniform : ProbDist Ω) =
    (ProbDist.uniform : ProbDist (Small o k d e)).prod
      (ProbDist.uniform : ProbDist (Large o k d e t r)) := indep _ _

lemma add_b (x y : Ω) : b (x+y) = b x + b y := by simp [b,add_sub_add_comm]

lemma entropy_b : H (b : Ω → _) = (e:ℝ) := by
  apply full _ (add_b _ _ _ _ _ _) _ _ (card_bits e)
  exact fun u => ⟨((u,0),0),by simp [b]⟩

lemma sources : H (Prod.fst : Ω → _) = (o:ℝ)+k+d+2*e ∧
    H (Prod.snd : Ω → _) = (o:ℝ)+k+2*d+3*e+t+r := by
  constructor
  · rw [full (Prod.fst : Ω → _) (fun _ _ => rfl) (fun a => ⟨(a,0),rfl⟩)
      (o+k+d+2*e) (by
        simp only [Small,Common,Fintype.card_prod,card_bits,← pow_add]
        congr 1; omega)]
    push_cast <;> ring
  rw [full (Prod.snd : Ω → _) (fun _ _ => rfl) (fun a => ⟨(0,a),rfl⟩)
    (o+k+2*d+3*e+t+r) (by
      simp only [Large,VA,Common,Fintype.card_prod,card_bits,← pow_add]
      congr 1; omega)]
  push_cast <;> ring

lemma joint_sources : H (id : Ω → Ω) = H (Prod.fst : Ω → _) + H (Prod.snd : Ω → _) := by
  rw [(sources o k d e t r).1,(sources o k d e t r).2,
    full (id : Ω → Ω) (fun _ _ => rfl) Function.surjective_id
      (2*(o+k)+3*d+5*e+t+r) (by
        simp only [Space,Small,Large,VA,Common,Fintype.card_prod,card_bits,← pow_add]
        congr 1; omega)]
  push_cast <;> ring

lemma given_b : HC (Prod.fst : Ω → _) = H (Prod.fst : Ω → _) ∧
    HC (Prod.snd : Ω → _) = H (Prod.snd : Ω → _) := by
  constructor
  · have ha (x y : Ω) : pair b Prod.fst (x+y) = pair b Prod.fst x + pair b Prod.fst y := by
      simp [pair,add_b,Prod.mk_add_mk]
    have hs : Function.Surjective (pair (b : Ω → _) Prod.fst) := by
      rintro ⟨u,a⟩
      exact ⟨(a,a.1-u,0),by simp [pair,b]⟩
    rw [HC,entropy_b,full _ ha hs (o+k+d+3*e) (by
      simp only [Small,Common,Fintype.card_prod,card_bits,← pow_add]
      congr 1; omega),(sources o k d e t r).1]
    push_cast <;> ring
  have ha (x y : Ω) : pair b Prod.snd (x+y) = pair b Prod.snd x + pair b Prod.snd y := by
    simp [pair,add_b,Prod.mk_add_mk]
  have hs : Function.Surjective (pair (b : Ω → _) Prod.snd) := by
    rintro ⟨u,a⟩
    exact ⟨((u+a.1,0),a),by simp [pair,b]⟩
  rw [HC,entropy_b,full _ ha hs (o+k+2*d+4*e+t+r) (by
    simp only [Large,VA,Common,Fintype.card_prod,card_bits,← pow_add]
    congr 1; omega),(sources o k d e t r).2]
  push_cast <;> ring

/-- Mutual information of the broadcast with the pair, and conditional
mutual information of the two sources given the broadcast. -/
theorem leakage : H (b : Ω → _) + H (id : Ω → Ω) - H (pair (b : Ω → _) id) = (e:ℝ) ∧
    HC (Prod.fst : Ω → _) + HC (Prod.snd : Ω → _) - HC (id : Ω → Ω) = (e:ℝ) := by
  rw [(given_b o k d e t r).1,(given_b o k d e t r).2,HC,conditioned_all,joint_sources,entropy_b]
  constructor <;> ring

end Index

open Lean in
run_cmd do
  for n in #[``Index.independent, ``Index.sources, ``Index.given_b, ``Index.leakage] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Sharp
end
