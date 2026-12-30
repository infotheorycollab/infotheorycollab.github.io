import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertInnerDense
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertInner
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.DiscreteCutoffs
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
open CertRec Finset StrictLinearIipUndecidability
open Real Filter Topology
open scoped Classical
variable {n k : ℕ} {D : System n} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

namespace Samples
open InfoTheory.Bridge Cutoff

def value : (n : ℕ) → Cutoff.Table → Space n
  | 0, _ => 0
  | a+1,t => laws.score (a,t)

lemma value_entropic (t : Cutoff.Table) (hn : 0 < n) : IsEntropicVector n (value n t) := by
  cases n with
  | zero => omega
  | succ a => exact entropic_of_rows ProbDist.uniform (rows (a,t))

lemma uniform_rename [Nonempty X] [Nonempty Y] (e : X ≃ Y) :
    ProbDist.uniform.map e = ProbDist.uniform := by
  apply prob_ext
  intro y
  simp [ProbDist.map,ProbDist.uniform,e.apply_eq_iff_eq_symm_apply,Fintype.card_congr e]

lemma as_rows {Y : Type} [Fintype Y] [Nonempty Y] (f : Y → Fin n → Fin k) :
    ∃ d, ∃ r : Fin (d+1) → Fin n → Fin k,
      subsetEntropyVec (ProbDist.uniform.map f) = lawVector (Nat.succ_pos d) r := by
  have hp : Fintype.card Y = Fintype.card Y - 1 + 1 :=
    (Nat.sub_add_cancel Fintype.card_pos).symm
  let e := (Fintype.equivFin Y).trans (finCongr hp)
  refine ⟨_,f ∘ e.symm,?_⟩
  have he : ProbDist.uniform.map f = ProbDist.uniform.map (f ∘ e.symm) := by
    rw [← map_comp_eq,uniform_rename]
  rw [he]
  funext S
  rw [subsetEntropyVec,map_comp_eq]
  rfl

lemma present {x : Space n} (hx : x ∈ tables D) (hn : 0 < n) :
    ∃ t : Cutoff.Table, value n t = x := by
  obtain ⟨_,k,P,⟨Y,hY,he,f,rfl⟩,rfl⟩ := hx
  obtain ⟨d,r,hr⟩ := as_rows f
  rw [hr]
  cases n with
  | zero => omega
  | succ a =>
    cases k with
    | zero => exact Fin.elim0 (r 0 0)
    | succ b =>
      obtain ⟨xs,_,hs⟩ := rows_on_table (N:=d+b+1) (by omega) (by omega) r
      refine ⟨(d,b,xs),?_⟩
      change laws.value (Nat.succ_pos d) (rows (a,d,b,xs)) = _
      rw [hs]
      rfl

def count (n : ℕ) (t : Cutoff.Table) (S : Finset (Fin n)) : ℕ :=
  laws.B (n-1,t) ((address n).symm S).val

def base (n : ℕ) (t : Cutoff.Table) := laws.A (n-1,t)

lemma count_pos (t : Cutoff.Table) (S : Finset (Fin n)) :
    0 < count n t S := laws.posB _ _

lemma count_log (t : Cutoff.Table) (S : Finset (Fin n)) (hn : 0 < n) :
    laws.scale (n-1,t) * value n t S = Real.log (base n t) - Real.log (count n t S) := by
  obtain _|a := n
  · omega
  obtain ⟨m,rfl⟩ := (address (a+1)).surjective S
  rw [count,Equiv.symm_apply_apply]
  exact laws.identity (a,t) m.val
end Samples

open Lean in
run_cmd do
  for n in #[``Samples.value, ``Samples.value_entropic, ``Samples.uniform_rename, ``Samples.as_rows, ``Samples.present, ``Samples.count, ``Samples.base, ``Samples.count_pos, ``Samples.count_log] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
end
