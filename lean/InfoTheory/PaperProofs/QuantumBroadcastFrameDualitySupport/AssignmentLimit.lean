import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.LiftBinary
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.LiftSquare
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.BinaryWitness
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.WordScore
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.BB84

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Matrix Filter Measured Set Real
open scoped Classical Matrix Topology

namespace Spectral.Family
variable {I U D : Type} [Fintype U] [Fintype D] [DecidableEq D]
    [Fintype I] [Nonempty I] [Nonempty U] (A : Family U I D)

lemma lift_one [DecidableEq U] {v : U → I → D → ℂ} (hv : A.Pure v) :
    Lift.gamma (columns v) 1 = sSup A.achievable / log 2 := by
  rw [Lift.one]
  have hm : IsGreatest {x | ∃ (f : U → I) (p : U → ℝ), p ∈ stdSimplex ℝ U ∧
      (negS (weighted (columns v f) p) - energy p) / log 2 = x}
      (sSup A.achievable / log 2) := by
    constructor
    · obtain ⟨f,p,hp,he⟩ := A.maximum.1
      refine ⟨f,p,hp,?_⟩
      rw [← A.state_columns hv,← he]
      rfl
    rintro _ ⟨f,p,hp,rfl⟩
    rw [← A.state_columns hv]
    exact div_le_div_of_nonneg_right (A.maximum.2 ⟨f,p,hp,rfl⟩) (log_nonneg (by norm_num))
  exact hm.csSup_eq

end Spectral.Family

namespace CQ
open Spectral
variable {I V : Type} {d : ℕ} [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]
variable (N : Channel (I × V) I d)

def products (n : ℕ) (v : I → V → Fin d → ℂ) (u : Fin n → I) (g : Fin n → V)
    (i : Fin n → Fin d) := ∏ j, v (u j) (g j) (i j)

set_option maxHeartbeats 800000 in
theorem block_lift (hf : N.f = Prod.fst) {v : I → V → Fin d → ℂ} (hv : (family N).Pure v)
    (n : ℕ) (hc : Spectral.Lift.Cited (Fin n → I)) :
    let B := Family.columns (products n v)
    MonotoneOn (Lift.gamma B) (Ici 1) ∧
    Tendsto (Lift.gamma B) (𝓝[>] 1) (𝓝 (Γ N n)) ∧
    ∀ a : ℝ, 1 < a → Γ N n ≤ Lift.gamma B a ∧
      IsGreatest (Lift.traces B a) (sSup (Lift.traces B a)) ∧
      Lift.gamma B a = Lift.transform a (sSup (Lift.traces B a)) := by
  let B := Family.columns (products n v)
  have h : (wordFamily N n).Pure (products n v) := word_pure N hv n
  have hu : ∀ g, Lift.UnitColumns (B g) := (wordFamily N n).unit_columns h
  have h₁ : Γ N n = Lift.gamma B 1 :=
    (gamma_block N hf n).trans ((wordFamily N n).lift_one h).symm
  obtain ⟨hm,he⟩ := Lift.limit B hu hc
  rw [h₁]
  exact ⟨hm,he,fun a ha => ⟨hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha.le) ha.le,Lift.trace_max B hu ha⟩⟩

theorem Bases.binary_renyi (u : Bases (Fin 2) 2) (hm : u.MUB)
    (hc : Lift.ALT) {a : ℝ} (ha : 1 < a) :
    Lift.gamma (Family.columns u.vec) a =
      1 - Lift.binaryRenyi a (cos (π/8)^2) (sin (π/8)^2) := by
  have hp : (family u.channel).Pure u.vec := fun _ _ _ _ => rfl
  apply Lift.binary _ _ hc ha
  intro g
  refine ⟨(family u.channel).unit_columns hp g,?_⟩
  change Family.cross u.vec g = (1:ℂ) / 2
  rw [u.cross_eq]
  simpa [one_div] using hm 0 1 (by decide) (g 0) (g 1)

end CQ

namespace BB84
open Spectral

set_option maxHeartbeats 800000 in
theorem square (n : ℕ) :
    Lift.gamma (columns (I:=Fin n)) 2 = (n:ℝ)*log (3/2)/log 2 :=
  Lift.square (columns (I:=Fin n)) (fun g i j => matrix g i j)

end BB84

open Lean in
run_cmd do
  for n in #[``Spectral.Family.lift_one,``CQ.block_lift,``CQ.Bases.binary_renyi,``BB84.square] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
