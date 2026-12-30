import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ConeNets
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec Metric StrictLinearIipUndecidability
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α]

abbrev Stream := Request × ℕ → List Point

def cloudPrefix (u : Stream) (x : Request) : ℕ → List Point :=
  Nat.rec (motive:=fun _ => List Point) [] fun i l => u (x,i) ++ l

lemma prefix_general {X Y : Type} [Primcodable X] [Primcodable Y]
    {u : X × ℕ → List Y} (hu : Computable u) :
    Computable (fun z : X × ℕ =>
      Nat.rec (motive:=fun _ => List Y) [] (fun i l => u (z.1,i) ++ l) z.2) := by
  let step (z : X × ℕ) (p : ℕ × List Y) := u (z.1,p.1) ++ p.2
  have hs : Computable₂ step :=
    Primrec.list_append.to_comp.comp (hu.comp ((Computable.fst.comp Computable.fst).pair
      (Computable.fst.comp Computable.snd))) (Computable.snd.comp Computable.snd)
  exact Computable.nat_rec (h:=step) Computable.snd (Computable.const []) hs

lemma cloudPrefix_comp {u : Stream} (hu : Computable u) :
    Computable (fun z : Request × ℕ => cloudPrefix u z.1 z.2) :=
  prefix_general hu

lemma cloudPrefix_mem (u : Stream) (x : Request) (m : ℕ) (v : Point) :
    v ∈ cloudPrefix u x m ↔ ∃ i < m, v ∈ u (x,i) := by
  induction m with
  | zero => simp [cloudPrefix]
  | succ m ih =>
    change v ∈ u (x,m) ++ cloudPrefix u x m ↔ _
    rw [List.mem_append,ih]
    constructor
    · rintro (h|⟨i,hi,hv⟩)
      · exact ⟨m,Nat.lt_succ_self _,h⟩
      exact ⟨i,by omega,hv⟩
    rintro ⟨i,hi,hv⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · exact .inl hv
    exact .inr ⟨i,hl,hv⟩

def points (g : Graph) (l : List Point) := point (width g) '' {p | p ∈ l}

lemma points_mono (u : Stream) (x : Request) :
    Monotone fun m => points x.1 (cloudPrefix u x m) := by
  intro i j hij
  apply Set.image_mono
  intro p hp
  obtain ⟨n,hn,h⟩ := (cloudPrefix_mem u x i p).mp hp
  exact (cloudPrefix_mem u x j p).mpr ⟨n,hn.trans_le hij,h⟩

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.prefix_general, ``Screening.cloudPrefix_comp, ``Screening.cloudPrefix_mem, ``Screening.points_mono] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
