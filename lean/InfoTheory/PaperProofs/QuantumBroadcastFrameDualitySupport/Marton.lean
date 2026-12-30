import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.SumBound

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace CQ
variable {L X Y : Type} {d : ℕ} [Fintype L] [Fintype Y]

inductive Register : Wire L → Prop where
  | basic {A : Type} [Fintype A] (f : L → A) : Register (label f)
  | pair {a b : Wire L} : Register a → Register b → Register (a.pair b)

def cmi (p : ProbDist L) (u v w : Wire L) :=
  cond p v w - cond p v (w.pair u)

def MartonRate (p : ProbDist L) (a b u v w : Wire L) (r : Rate) : Prop :=
  0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 ≤ info p (w.pair u) a ∧ r.2 ≤ info p (w.pair v) b ∧
  r.1 + r.2 ≤ min (info p w a) (info p w b) +
    cmi p u a w + cmi p v b w - cmi p u v w

variable (N : Channel X Y d)

def marton : Set Rate := closure {r : Rate | ∃ (A : Type) (inst : Fintype A)
  (p : ProbDist A) (x : Input A X) (u v w : Wire A),
  Register u ∧ Register v ∧ Register w ∧ MartonRate p (first N x) (second N x) u v w r}

/-- Classical conditional entropy is nonnegative. Conditioning on a common
classical register gives a common ensemble of posterior laws. -/
structure RegisterLaws (p : ProbDist L) : Prop where
  nonneg : ∀ a b : Wire L, Register a → Register b → 0 ≤ cond p a b
  tagging : ∀ q : Wire L, Register q →
    ∃ (w : ProbDist L) (r : L → ProbDist L), ∀ a : Wire L,
      cond p a q = ∑ j, w.pmf j * S (r j) a

variable (p : ProbDist L)

lemma cmi_symm (h : EntropyLaws p) (u v w : Wire L) :
    cmi p u v w = cmi p v u w := by
  unfold cmi cond
  linarith only [h.assoc w u v,h.assoc w v u,h.perm w u v]

lemma difference (h : EntropyLaws p) (k : RegisterLaws p) (u v w a : Wire L)
    (hu : Register u) (hv : Register v) (hw : Register w) (ha : Register a) :
    cmi p u a w - cmi p u v w ≤ cond p a (w.pair v) := by
  have he := cmi_symm p h u a (w.pair v)
  have hn := k.nonneg a ((w.pair v).pair u) ha (.pair (.pair hw hv) hu)
  have hd := h.drop (w.pair a) v u
  have hp : cond p u ((w.pair a).pair v) = cond p u ((w.pair v).pair a) := by
    unfold cond
    rw [h.exchange w a v u,← h.assoc w a v,← h.assoc w v a,h.perm w a v]
  rw [hp] at hd
  rw [cmi_symm p h u a w,cmi_symm p h u v w]
  unfold cmi at he ⊢
  linarith

lemma marton_cut (h : EntropyLaws p) (k : RegisterLaws p) (x : Input L X)
    (u v w : Wire L) (hu : Register u) (hv : Register v) (hw : Register w)
    (r : Rate) (hr : MartonRate p (first N x) (second N x) u v w r) :
    r.1 + r.2 ≤ S p (second N x) + cond p (first N x) (w.pair v) -
      cond p (second N x) (w.pair v) := by
  have ht := hr.2.2.2.2
  have hmin := min_le_right (info p w (first N x)) (info p w (second N x))
  have hd := difference p h k u v w (first N x) hu hv hw (.basic _)
  simp only [info,cmi] at ht hmin hd
  linarith

variable [nx : Nonempty X]
include nx

theorem marton_upper (h : RegularInputs N)
    (k : ∀ (A : Type) [Fintype A] (p : ProbDist A), RegisterLaws p)
    {C : ℝ} (hc : C ∈ upperBounds (outputs N)) :
    marton N ⊆ {r : Rate | r.1+r.2 ≤ C + Γ N 1} := by
  apply closure_minimal _ (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  rintro r ⟨A,inst,priorLaw,x,u,v,w,hu,hv,hw,hr⟩
  have he := marton_cut N priorLaw (h.entropy _ priorLaw) (k _ priorLaw) x u v w hu hv hw r hr
  obtain ⟨a,b,ht⟩ := (k A priorLaw).tagging (w.pair v) (.pair hw hv)
  have hb (j : A) : S (b j) (first N x) - S (b j) (second N x) ≤ Γ N 1 := by
    apply le_csSup (bounded N h 1)
    exact ⟨A,inst,b j,[x],rfl,by simp [score,block,(h.entropy A (b j)).right]⟩
  have hb' := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (hb j) (a.nonneg j)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,a.sum_one,one_mul] at hb'
  rw [ht,ht] at he
  have h₀ := hc (show S priorLaw (second N x) ∈ outputs N from ⟨A,inst,priorLaw,x,rfl⟩)
  change r.1+r.2 ≤ _
  linarith

end CQ

open Lean in
run_cmd do
  for n in #[``CQ.marton_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
