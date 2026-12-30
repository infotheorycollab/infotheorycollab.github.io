import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenUpper
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.EelIdentity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α] (g : Graph)

open Metric StrictLinearIipUndecidability

def outer : Family := fun g => (D g).outer
def box : Family := fun g => Radial.truncation (width g) (D g).sizeBound

lemma prim_size : Primrec (fun g => (D g).sizeBound) :=
  (Primrec.nat_mul.comp prim_sources prim_count).of_eq fun g => by
    rw [System.sizeBound,D,(Dag.counts (net g)).1,(Dag.counts (net g)).2,count_eq]

lemma width_pos (hd : Cert.Nonlocal (net g)) : 0 < width g := by
  obtain ⟨_,i,_⟩ := hd
  exact (Nat.zero_lt_of_lt i.isLt).trans_le (Nat.le_add_right _ _)

def ask (x : Graph × ℕ) : Radial.Request :=
  (width x.1-1,(D x.1).sizeBound,0,x.2+1)

lemma prim_ask : Primrec ask :=
  (Primrec.nat_sub.comp (prim_width.comp Primrec.fst) (Primrec.const 1)).pair
    ((prim_size.comp Primrec.fst).pair ((Primrec.const 0).pair (Primrec.succ.comp Primrec.snd)))

theorem hcg_upper (hh : Radial.HCG) : Algorithm.Upper (value outer) := by
  obtain ⟨out,ho,hs⟩ := hh
  apply upper (A:=box) (out:=fun x => out (ask x)) (ho.comp prim_ask.to_comp)
  intro g hd
  refine ⟨(D g).outer_cone,Set.Subset.refl _,stable_outer (D g),Radial.compact _ _,
    fun _ hx => hx.1,fun _ hx hb => ⟨hx.1,hb⟩,fun _ hx => ⟨hx.1.1,hx.2⟩,?_⟩
  intro k
  let a := width g - 1
  let b := (D g).sizeBound
  have hv : a + 1 = width g := Nat.sub_add_cancel (width_pos g hd)
  obtain ⟨hne,hh⟩ := hs a b 0 (k+1)
  simp only [Nat.cast_zero,zero_add,div_one,← point_eq] at hne hh
  have hlt : 1/((↑(k+1:ℕ):ℝ)+1) < System.mesh k := by
    unfold System.mesh
    exact one_div_lt_one_div_of_lt (by positivity) (by simp)
  let xs := out (ask (g,k))
  have he : ∀ l : List Point, (point (a+1) '' {p | p ∈ l}).Nonempty →
      hausdorffDist (Radial.truncation (a+1) b) (point (a+1) '' {p | p ∈ l}) ≤
        1/((↑(k+1:ℕ):ℝ)+1) →
      (point (width g) '' {p | p ∈ l}).Nonempty ∧
      hausdorffDist (box g) (point (width g) '' {p | p ∈ l}) < System.mesh k := by
    rw [hv]
    exact fun l hn h => ⟨hn,h.trans_lt hlt⟩
  exact he xs hne hh

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.prim_size, ``Screening.width_pos, ``Screening.prim_ask, ``Screening.hcg_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
