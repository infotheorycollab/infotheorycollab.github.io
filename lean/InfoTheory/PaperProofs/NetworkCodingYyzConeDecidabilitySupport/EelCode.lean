import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.EelUpper
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupLimit

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace System

variable {n : ℕ} (D : System n) (T : Cosets n) (A : Fin n → Type)
    [∀ i, Fintype (A i)] [∀ i, AddCommGroup (A i)]

abbrev Alphabet (i : Fin n) := T.X i × A i
abbrev Extra := ∀ e : D.edges, Alphabet T A e
abbrev Trial := T.G × D.Extra T A

def symbols (z : D.Trial T A) (i : Fin n) : Alphabet T A i :=
  if hi : i ∈ D.edges then z.2 ⟨i,hi⟩ else (T.val i z.1,0)

def mask (z : D.Trial T A) : D.Extra T A :=
  fun i => z.2 i - (T.val i z.1,0)

def supportView (z : D.Trial T A) := (T.view D.src z.1,z.2)

lemma view_surj : Function.Surjective (D.supportView T A) := by
  rintro ⟨v,x⟩
  obtain ⟨g,rfl⟩ := T.view_onto _ v
  exact ⟨(g,x),rfl⟩

lemma symbol_ker (z w : D.Trial T A) :
    D.symbols T A z = D.symbols T A w ↔ D.supportView T A z = D.supportView T A w := by
  unfold supportView
  rw [Prod.mk.injEq,T.view_eq]
  constructor
  · intro h
    constructor
    · intro i hi
      have hh := congrFun h i
      simpa [symbols,edges,hi] using hh
    funext i
    have hh := congrFun h i.val
    simpa only [symbols,dif_pos i.property] using hh
  rintro ⟨hs,he⟩
  funext i
  by_cases hi : i ∈ D.edges
  · simp [symbols,hi,he]
  simp [symbols,hi,hs i (by simpa [edges] using hi)]

lemma recover (z w : D.Trial T A) (hm : D.mask T A z = D.mask T A w) (i : Fin n) :
    D.symbols T A z i = D.symbols T A w i ↔ T.val i z.1 = T.val i w.1 := by
  by_cases hi : i ∈ D.edges
  · have hb := congrFun hm ⟨i,hi⟩
    change z.2 ⟨i,hi⟩ - (T.val i z.1,0) = w.2 ⟨i,hi⟩ - (T.val i w.1,0) at hb
    rw [symbols,symbols,dif_pos hi,dif_pos hi]
    constructor
    · intro h
      rw [h] at hb
      have ht := congrArg (fun a => w.2 ⟨i,hi⟩ - a) hb
      simpa using ht
    intro h
    rw [h] at hb
    exact sub_left_inj.mp hb
  simp [symbols,hi]

def answer (I : IC n) (z : D.Trial T A) :=
  (D.mask T A z, fun p : I.demands => T.tag p.val.2 p.val.1 z.1)

lemma answer_valid (I : IC n) (p : Fin n × Finset (Fin n)) (hp : p ∈ I.demands)
    (z w : D.Trial T A) (he : D.answer T A I z = D.answer T A I w)
    (hs : ∀ i ∈ p.2, D.symbols T A z i = D.symbols T A w i) :
    D.symbols T A z p.1 = D.symbols T A w p.1 := by
  have hm := congrArg Prod.fst he
  have ht := congrFun (congrArg Prod.snd he) ⟨p,hp⟩
  have hv : T.view p.2 z.1 = T.view p.2 w.1 :=
    T.view_eq.mpr fun i hi => (D.recover T A z w hm i).mp (hs i hi)
  exact (D.recover T A z w hm _).mpr ((T.tag_eq _ _ hv).mp ht)

lemma extra_bits : bits (D.Extra T A) = ∑ i ∈ D.edges, bits (Alphabet T A i) := by
  rw [bits_pi]
  exact sum_attach D.edges (fun i => bits (Alphabet T A i))

def correction (I : IC n) (h : Space n) :=
  ∑ p ∈ I.demands, (h (insert p.1 p.2) - h p.2)

def totalBits := ∑ i, bits (Alphabet T A i)

/-- Independent masked edge messages plus one common shift and a list
of conditional labels for every receiver. This builds a zero-error code
directly, before taking any cone limits. -/
lemma direct_code (I : IC n) :
    ∃ C : I.Code, (∀ i, bits (C.X i) = T.rank {i} + bits (A i)) ∧
      bits C.B ≤ (totalBits T A - T.rank D.src) +
        log2 (totalBits T A * log 2 + 2) + correction I T.rank := by
  obtain ⟨C,hC,hb⟩ := I.extend (D.symbols T A) (D.answer T A I) (D.supportView T A)
    (D.view_surj T A) (D.symbol_ker T A) (D.answer_valid T A I)
  have eq : bits (∀ i, Alphabet T A i) = totalBits T A := bits_pi _
  have el : log (Fintype.card (∀ i, Alphabet T A i)) = totalBits T A * log 2 := by
    rw [←eq]
    exact (div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm
  refine ⟨C,fun i => by rw [hC,T.singleton]; exact bits_prod _ _,hb.trans_eq ?_⟩
  have htag : bits (∀ p : I.demands, T.Label p.val.2 p.val.1) = correction I T.rank := by
    rw [bits_pi]
    simp_rw [T.tag_bits]
    exact sum_attach I.demands (fun p => T.rank (insert p.1 p.2) - T.rank p.2)
  rw [eq,el,bits_prod,bits_prod,htag]
  change totalBits T A - (T.rank D.src + bits (D.Extra T A)) + _ + _ = _
  ring

end System

open Lean in
run_cmd do
  for n in #[``System.direct_code] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
