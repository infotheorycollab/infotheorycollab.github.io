import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CloudData
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec Metric StrictLinearIipUndecidability
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α]

open System

set_option maxHeartbeats 1350000 in
theorem outer_data (h : Radial.HCG) : ∃ v : Stream, Computable v ∧
    ∀ x, Cert.Nonlocal (net x.1) → OuterData v x := by
  obtain ⟨v,hv,hs⟩ := h
  have hm : Primrec (fun z : Request × ℕ =>
      (width z.1.1-1,z.1.2.1,z.1.2.2.1,z.2+1)) := by
    have hx : Primrec (fun z : Request × ℕ => z.1) := Primrec.fst
    have hq := Primrec.snd.comp hx
    exact (Primrec.nat_sub.comp (prim_width.comp (Primrec.fst.comp hx)) (Primrec.const 1)).pair
      ((Primrec.fst.comp hq).pair ((Primrec.fst.comp (Primrec.snd.comp hq)).pair
        (Primrec.succ.comp Primrec.snd)))
  refine ⟨outside v,hv.comp hm.to_comp,fun x hd => ?_⟩
  have h' (m) : (family (outside v) x m).Nonempty ∧
      hausdorffDist (ambient x) (family (outside v) x m) < mesh m := by
    let a := width x.1-1
    have he : a+1 = width x.1 := Nat.sub_add_cancel (width_pos x.1 hd)
    obtain ⟨hn,hh⟩ := hs a x.2.1 x.2.2.1 (m+1)
    simp only [← point_eq] at hn hh
    have ht : 1/((↑(m+1:ℕ):ℝ)+1) < mesh m :=
      one_div_lt_one_div_of_lt (by positivity) (by simp)
    have hc : ∀ L : List Point, (point (a+1) '' {p | p ∈ L}).Nonempty →
        hausdorffDist (Radial.truncation (a+1) (budget x)) (point (a+1) '' {p | p ∈ L}) ≤
          1/((↑(m+1:ℕ):ℝ)+1) → (points x.1 L).Nonempty ∧
        hausdorffDist (ambient x) (points x.1 L) < mesh m := by
      rw [he]
      exact fun _ hn' hh' => ⟨hn',hh'.trans_lt ht⟩
    exact hc (outside v (x,m)) hn hh
  exact ⟨fun m => (h' m).1,fun m => (h' m).2⟩

def ClosureIdentity := ∀ g, Cert.Nonlocal (net g) → operational g = outer g

lemma target_eq (h : ClosureIdentity) (x : Request) (hd : Cert.Nonlocal (net x.1)) :
    target x = ambient x ∩ (D x.1).admissible := by
  ext y
  unfold target slice
  rw [h x.1 hd]
  exact ⟨fun hy => ⟨⟨hy.1.1,hy.2⟩,hy.1.2⟩,fun hy => ⟨⟨hy.1.1,hy.2⟩,hy.1.2⟩⟩

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.outer_data, ``Screening.target_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
