import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CloudPrefix
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertInner
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SkimSound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec Metric StrictLinearIipUndecidability
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α]

open System

def budget (x : Request) := (x.2.1:ℝ)/(x.2.2.1+1:ℝ)
def ambient (x : Request) := Radial.truncation (width x.1) (budget x)
def target (x : Request) := slice x.1 (budget x)
def half (x : Request) := 2*x.2.2.2+1
def refineAt (x : Request) : Request := (x.1,x.2.1,x.2.2.1,2*half x+1)

def inside (u : Stream) (z : Request × ℕ) := cloudPrefix u (refineAt z.1) z.2
def outside (v : Radial.Request → List Point) (z : Request × ℕ) :=
  v (width z.1.1-1,z.1.2.1,z.1.2.2.1,z.2+1)

def family (u : Stream) (x : Request) (m : ℕ) := points x.1 (u (x,m))

structure InnerData (u : Stream) (x : Request) : Prop where
  sound : ∀ m, ∀ y ∈ family u x m, ∃ z ∈ target x, dist z y ≤ mesh (half x)
  dense : ∀ z ∈ target x, ∃ m, ∃ y ∈ family u x m, dist z y < mesh (half x)
  mono : Monotone (family u x)

structure OuterData (v : Stream) (x : Request) : Prop where
  nonempty : ∀ m, (family v x m).Nonempty
  error : ∀ m, hausdorffDist (ambient x) (family v x m) < mesh m

lemma inside_comp {u : Stream} (hu : Computable u) : Computable (inside u) := by
  have hh : Primrec half := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hr : Primrec refineAt := Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hh))))
  have hx : Computable (fun z : Request × ℕ => (refineAt z.1,z.2)) :=
    (hr.to_comp.comp Computable.fst).pair Computable.snd
  exact ((cloudPrefix_comp hu).comp hx).of_eq fun _ => rfl

set_option maxHeartbeats 500000 in
theorem inner_data (h : Inner) : ∃ u : Stream, Computable u ∧
    ∀ x, Cert.Nonlocal (net x.1) → InnerData u x := by
  obtain ⟨u,hu,hs⟩ := h
  refine ⟨inside u,inside_comp hu,fun x hd => ?_⟩
  obtain ⟨h₁,h₂⟩ := hs x.1 hd x.2.1 x.2.2.1 (2*half x+1)
  refine ⟨?_,?_,?_⟩
  · rintro m _ ⟨p,hp,rfl⟩
    obtain ⟨n,_,hn⟩ := (cloudPrefix_mem u (refineAt x) m p).mp hp
    obtain ⟨z,hz,hzy⟩ := h₁ n (point (width x.1) p) ⟨p,hn,rfl⟩
    exact ⟨z,hz,hzy.trans (half_lt (half x)).le⟩
  · intro z hz
    obtain ⟨n,_,⟨p,hp,rfl⟩,he⟩ := h₂ z hz
    exact ⟨n+1,point (width x.1) p,⟨p,(cloudPrefix_mem u (refineAt x) (n+1) p).mpr
      ⟨n,Nat.lt_succ_self _,hp⟩,rfl⟩,he.trans_lt (half_lt (half x))⟩
  exact points_mono u (refineAt x)

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.inside_comp, ``Screening.inner_data] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
