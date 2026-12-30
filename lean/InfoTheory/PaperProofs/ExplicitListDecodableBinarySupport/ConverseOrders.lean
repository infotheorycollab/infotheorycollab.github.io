import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseInstantiate

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




abbrev Orders (s : ℕ) := Equiv.Perm (Fin s)

def reorder {s N q : ℕ} (π₀ : Orders s) (x : ArrayRows s N q) := x ∘ π₀

/-- Lengths and menu parameters at one blocklength. -/
structure Instance (s : ℕ) where
  m : ℕ
  N : ℕ
  q : ℕ
  P : Plan s m N q

variable {s : ℕ} (D : Instance s)

def sameCosts (Q : Plan s D.m D.N D.q) :=
  Q.A = D.P.A ∧ Q.L = D.P.L ∧
    (∑ j, log (Q.ell j)) = ∑ j, log (D.P.ell j)

/-- K messages fully covered in fixed or message-dependent order.
The tables themselves may depend on the order, but its choice is fixed
before the corruption is specified. We do not require an injective encoder. -/
def represents (p : ℝ) (K : ℕ) :=
  ∃ (X : Fin K → ArrayRows s D.N D.q) (Z : Fin K → Word D.N D.m)
    (order : Fin K → Orders s) (Q : Orders s → Plan s D.m D.N D.q),
    Function.Injective X ∧ (∀ a, sameCosts D (Q a)) ∧
    ∀ w, covered (Q (order w)) p (reorder (order w) (X w)) (Z w)

lemma fixed_order {K : ℕ} {p : ℝ}
    (X : Fin K → ArrayRows s D.N D.q) (Z : Fin K → Word D.N D.m)
    (hX : Function.Injective X) (h : ∀ w, covered D.P p (X w) (Z w)) :
    represents D p K :=
  ⟨X,Z,fun _ => Equiv.refl _,fun _ => D.P,hX,fun _ => ⟨rfl,rfl,rfl⟩,h⟩

lemma largest {K : ℕ} (o : Fin K → Orders s) :
    ∃ a, K ≤ Fintype.card (Orders s) * Fintype.card {x // o x = a} := by
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_max_image (fun a => Fintype.card {x // o x = a})
    Finset.univ_nonempty
  refine ⟨a,?_⟩
  have hh := Finset.sum_le_sum (s:=Finset.univ) ha
  rw [← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv o),
    Fintype.card_fin,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hh
  exact hh

theorem order_bound {p ε C τ k : ℝ} {T : Type} [Fintype T] (G : Grid T p ε)
    (hv : ∀ t, D.m*log 2 - noiseLog G D.m t ≤ D.m*log 2*(G.pt t+ε))
    (he : 0 ≤ ε) (ht : 0 < τ) (hc : 0 ≤ C) (hq : log D.q ≤ C*D.m) (hk : 0 < k)
    {K : ℕ} (hK : 0 < K) (h : represents D p K) :
    log K ≤ log (Fintype.card (Orders s)) + finiteCost D.P p ε C τ k (Fintype.card T) := by
  obtain ⟨X,Z,o,Q,hX,hQ,hh⟩ := h
  obtain ⟨a,ha⟩ := largest o
  let M := {x // o x = a}
  have hM : 0 < Fintype.card M := Nat.pos_of_ne_zero (by
    intro e
    change K ≤ _ * Fintype.card M at ha
    rw [e,mul_zero] at ha
    omega)
  have : Nonempty M := Fintype.card_pos_iff.mp hM
  let Y := fun w : M => reorder a (X w.1)
  have hy : Function.Injective Y := by
    intro x y e
    apply Subtype.ext
    apply hX
    funext i
    simpa [Y,reorder] using congrFun e (a.symm i)
  have hcov (w : M) : covered (Q a) p (Y w) (Z w.1) := by
    simpa [Y,w.2] using hh w.1
  have hb := count_covered G Y (fun w => Z w.1) (Q a) hy hv he ht hc hq hk hcov
  obtain ⟨hA,hL,hl⟩ := hQ a
  unfold finiteCost at hb ⊢
  rw [hA,hL,hl] at hb
  have h' : (K:ℝ) ≤ Fintype.card (Orders s)*(Fintype.card M:ℝ) := by exact_mod_cast ha
  have hd := log_le_log (by positivity) h'
  rw [log_mul (by positivity) (by positivity)] at hd
  exact hd.trans (add_le_add_right hb _)


open Lean in
run_cmd do
  for n in #[``fixed_order, ``largest, ``order_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
