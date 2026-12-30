import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureClosure
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
open Real Set Filter Topology

open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical
variable {Ω X A B C : Type} [Fintype Ω] [Fintype X] [Fintype A] [Fintype B] [Fintype C]

variable {U V K D E : Type} [Fintype U] [Fintype V] [Fintype K] [Fintype D] [Fintype E]

open InfoTheory.Bridge
structure Sample (t : Slice X A B C) where
  Ω : Type
  [fo : Fintype Ω]
  p : ProbDist Ω
  out : Ω → Symbols X A B C
  map_eq : p.map out = law t

attribute [instance] Sample.fo

namespace Sample
variable {t : Slice X A B C} (s : Sample t)

abbrev x := src ∘ s.out
abbrev a := fst ∘ s.out
abbrev b := snd ∘ s.out
abbrev c := ctr ∘ s.out
abbrev y := Prod.snd ∘ s.out

lemma entropy (f : Symbols X A B C → U) :
    H s.p (f ∘ s.out) = H (law t) f := by
  unfold H;rw [← s.map_eq,map_comp_eq]

lemma conditional (f : Symbols X A B C → U) :
    given s.p s.x (f ∘ s.out) = given (law t) src f := by
  exact congrArg₂ (· - ·) (s.entropy (pair src f)) (s.entropy f)

lemma paired : mi s.p s.a s.b = mi (law t) fst snd := by
  exact congrArg₂ (· - ·) (s.entropy fst)
    (congrArg₂ (· - ·) (s.entropy (pair fst snd)) (s.entropy snd))

def source (t : Slice X A B C) : Sample t where
  Ω := Symbols X A B C
  p := law t
  out := id
  map_eq := by
    have he (p q : ProbDist (Symbols X A B C)) (h : ∀ i, p.pmf i = q.pmf i) : p = q := by
      cases p;cases q;congr;exact funext h
    apply he
    intro i
    simp only [ProbDist.map,id_eq]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h; simp [h]
    · simp

end Sample

structure Decoder (t : Slice X A B C) where
  s : Sample t
  U : Type
  V : Type
  K : Type
  [fu : Fintype U]
  [fv : Fintype V]
  [fk : Fintype K]
  u : s.Ω → U
  v : s.Ω → V
  k : s.Ω → K

attribute [instance] Decoder.fu Decoder.fv Decoder.fk

namespace Decoder
variable {t : Slice X A B C} (m : Decoder t)

abbrev joint (i : m.s.Ω) := (m.u i,m.v i,m.k i)
def markov := Outputs m.s.x m.u m.v m.k m.s.a m.s.b m.s.c m.s.p
def deterministic := determines m.u m.s.a ∧ determines m.v m.s.b ∧
  determines (pair m.u m.v) m.s.c ∧ determines (pair m.u m.v) m.k

def left := given m.s.p m.s.x m.u
def right := given m.s.p m.s.x m.v
def total := mi m.s.p m.u m.v - given m.s.p m.s.x m.joint

lemma improved (h : m.markov) :
    m.left ≤ given (law t) src fst ∧ m.right ≤ given (law t) src snd ∧
    mi (law t) fst snd - given (law t) src Prod.snd ≤ m.total := by
  obtain ⟨ha,hb,hc,hd⟩ := data_processing _ _ _ _ _ _ _ _ h
  exact ⟨ha.trans_eq (m.s.conditional fst),hb.trans_eq (m.s.conditional snd),
    sub_le_sub (m.s.paired.symm.le.trans hc) (hd.trans_eq (m.s.conditional Prod.snd))⟩

lemma zero_given (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) (h : determines b a) :
    given P a b = 0 := by
  apply sub_eq_zero.mpr
  apply H_eq
  intro i j
  exact ⟨fun e => congrArg Prod.snd e,fun e => Prod.ext (h i j e) e⟩

lemma det_markov (h : m.deterministic) : m.markov := by
  obtain ⟨ha,hb,hc,_⟩ := h
  unfold markov Outputs
  refine ⟨(zero_given _ _ _ ha).trans (zero_given _ _ _ ?_).symm,
    (zero_given _ _ _ hb).trans (zero_given _ _ _ ?_).symm,
    (zero_given _ _ _ ?_).trans (zero_given _ _ _ ?_).symm⟩
  · intro i j e; apply ha;exact congrArg (fun z => z.2.1) e
  · intro i j e; apply hb;exact congrArg (fun z => z.2.2.1) e
  · intro i j e;apply hc;exact congrArg (fun z => (z.1,z.2.1)) e
  · intro i j e;apply hc;exact congrArg (fun z => (z.2.1,z.2.2.1)) e

end Decoder

open Lean in
run_cmd do
  for n in #[``Sample.conditional, ``Decoder.improved, ``Decoder.det_markov] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
end
