import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenOuter
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertRecMain
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α] (g : Graph)

open Metric StrictLinearIipUndecidability

open InfoTheory.Problems.NetworkCodingCapacityDecidability

def capacity := if Cert.Nonlocal (net g) then dagAsympCapacity (net g) else 0

theorem lower : Algorithm.Lower capacity := by
  have hc : Computable (fun x : Input => (x.1,x.2.1,x.2.2+1)) :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
      (Computable.succ.comp (Computable.snd.comp Computable.snd)))
  apply (re_preimage lower_re hc).of_eq
  rintro ⟨g,p,q⟩
  by_cases hd : Cert.Nonlocal (net g)
  · simp [hd,capacity]
  simp [hd,capacity,not_lt,show 0 ≤ (p:ℝ)/(q+1:ℝ) by positivity]

def operational : Family := fun g => (D g).yyz

def Published := ∀ g, Cert.Nonlocal (net g) → Dag.YYZ (net g)

theorem value_eq (hy : Published) : capacity = value operational := by
  funext g
  by_cases hd : Cert.Nonlocal (net g)
  · obtain ⟨_,_,p,_,_,_,hp,_,he,_⟩ := Dag.part_three hd (hy g hd)
    rw [capacity,value,if_pos hd,if_pos hd,he]
    exact hp.csSup_eq.symm
  simp [capacity,value,hd]

def cappedCone : Family := fun g => {x | x ∈ operational g ∧ x univ ≤ (D g).sizeBound}

def FixedNets := ∃ out : Graph × ℕ → List Point, Computable out ∧
  ∀ g, Cert.Nonlocal (net g) → ∀ k, (centers out g k).Nonempty ∧
    hausdorffDist (cappedCone g) (centers out g k) < System.mesh k

theorem capacity_of_fixed (hy : Published) (h : FixedNets) : Algorithm.Weak capacity := by
  obtain ⟨out,ho,hs⟩ := h
  apply Algorithm.weak_of_cuts lower
  rw [value_eq hy]
  apply upper (A:=cappedCone) ho
  intro g hd
  refine ⟨(D g).yyz_cone,(D g).yyz_subset_outer,stable_yyz (D g),?_,
    fun x hx => ((D g).yyz_subset_outer hx.1).1,fun x hx hb => ⟨hx,hb⟩,
    fun x hx => hx.1.1,hs g hd⟩
  exact (Radial.compact (width g) (D g).sizeBound).of_isClosed_subset
    ((D g).yyz_cone.closed.inter (isClosed_le (continuous_apply univ) continuous_const))
    (fun _ hx => ⟨((D g).yyz_subset_outer hx.1).1,hx.2⟩)

theorem equality_capacity (he : capacity = value outer) (h : Radial.HCG) :
    Algorithm.Weak capacity :=
  Algorithm.weak_of_cuts lower (he.symm ▸ hcg_upper h)

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.lower, ``Screening.value_eq, ``Screening.capacity_of_fixed, ``Screening.equality_capacity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
