import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupDagPack
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupCompact

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

open InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
namespace IC
variable {n : ℕ} (I : IC n) (c : ℕ)

lemma dag_nonlocal (hd : I.demands.Nonempty) :
    ∃ v i, (I.dag c).dem v i = true ∧ (I.dag c).src i ≠ v := by
  obtain ⟨p,hp⟩ := hd
  let r : I.demands := ⟨p,hp⟩
  let a : I.Fragment := ⟨p.1,⟨0,I.pos p.1⟩⟩
  refine ⟨I.number c (I.sink c r),I.frag a,(I.dem c _ _).mpr (.ask r _),?_⟩
  rw [I.src]
  exact fun e => by cases (I.number c).injective e

lemma outer_bound (hd : I.demands.Nonempty) (r : ℝ) (hr : r ∈ I.outerRates) : r ≤ I.bc := by
  obtain ⟨p,_⟩ := hd
  obtain ⟨_,_,_,_,hw,_⟩ := hr
  exact le_of_mul_le_mul_left ((hw p.1).1.trans (hw p.1).2) (by exact_mod_cast I.pos p.1)

lemma outer_le_bc (hd : I.demands.Nonempty) : I.outer ≤ I.bc :=
  csSup_le ⟨_,I.zero_to_outer I.zero_mem⟩ (I.outer_bound hd)

theorem dag_lower (hd : I.demands.Nonempty) (hc : I.outer ≤ c)
    (d : Density (n+1)) : I.outer ≤ dagZeroErrorCapacity (I.dag c) := by
  have hb : BddAbove I.outerRates := ⟨_,I.outer_bound hd⟩
  have hm := I.outer_attained hb
  have hz : 0 ≤ I.outer := le_csSup hb (I.zero_to_outer I.zero_mem)
  have hf := I.achieved d ⟨hz,hm⟩
  have hn := I.dag_nonlocal c hd
  have hp := (well_posed (I.dag c) hn).2.2.1
  by_contra! h
  obtain ⟨R,hr,hr'⟩ := exists_between h
  have hw := I.dag_achievable hf (hp.trans hr.le) hr' (hr'.le.trans hc)
  have hu : BddAbove {r | IsZeroErrorAchievable (I.dag c) r} :=
    (bddAbove_achievable _ hn).mono (fun _ h => zeroError_implies_asymp _ h)
  exact hr.not_ge (le_csSup hu hw)

theorem dag_equal (hd : I.demands.Nonempty) (hc : I.outer ≤ c)
    (d : Density (n+1)) (hu : dagAsympCapacity (I.dag c) ≤ I.outer) :
    dagZeroErrorCapacity (I.dag c) = I.outer ∧ dagAsympCapacity (I.dag c) = I.outer := by
  have hz := dagZeroErrorCapacity_le_dagAsympCapacity _ (I.dag_nonlocal c hd)
  have hl := I.dag_lower c hd hc d
  exact ⟨le_antisymm (hz.trans hu) hl,le_antisymm hu (hl.trans hz)⟩

end IC

open Lean in
run_cmd do
  for n in #[``IC.outer_le_bc, ``IC.dag_lower, ``IC.dag_equal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
