import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Evolve
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {I J B E : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype E]
  [DecidableEq I] [DecidableEq J] [DecidableEq B] [DecidableEq E]
variable {m : ℕ} (M : Matrix I Bit ℂ) (b : I → B) (e : I → E)

def value (p q : Fin m → Bool) :=
  coh (route (evolve M m) (seen b p) (seen e q))

lemma value_zero (p q : Fin 0 → Bool) : value M b e p q = coh (route M b e) := by
  change coh (route (M.submatrix (keyZero I).symm id) (seen b p) (seen e q)) = _
  rw [route_index]
  apply route_coh <;> intro i j <;> simp [seen_eq,keyZero]

lemma seen_yes {p : Fin (m+1) → Bool} (hp : p 0 = true) (i j : (I × Keys m) × Label) :
    (seen b p ∘ keyStep I m) i = (seen b p ∘ keyStep I m) j ↔
      (seen b (Fin.tail p) i.1,i.2) = (seen b (Fin.tail p) j.1,j.2) := by
  simp only [seen_step,hp,true_implies,Prod.mk.injEq]

lemma seen_no {p : Fin (m+1) → Bool} (hp : p 0 = false) (i j : (I × Keys m) × Label) :
    (seen b p ∘ keyStep I m) i = (seen b p ∘ keyStep I m) j ↔
      seen b (Fin.tail p) i.1 = seen b (Fin.tail p) j.1 := by
  rw [seen_step]; simp [hp]

lemma value_step (hp : Pure M) (hi : Function.Injective fun i => (b i,e i))
    {p q : Fin (m+1) → Bool} (h : ∀ k, p k = true ∨ q k = true) :
    value M b e p q =
      if p 0 then if q 0 then value M b e (Fin.tail p) (Fin.tail q) else S (mixed 2)
      else -S (mixed 2) := by
  have ht := seen_inj b e (p:=Fin.tail p) (q:=Fin.tail q) hi (fun i => h i.succ)
  rw [value,evolve,route_index]
  cases u : p 0 <;> cases v : q 0 <;> simp only [ite_true,ite_false,Bool.false_eq_true]
  · simpa [u,v] using h 0
  · refine Eq.trans ?_ (lost_coh _ _ _ (evolve_pure M hp m) ht)
    exact route_coh _ (seen_no b u) (seen_yes e v)
  · refine Eq.trans ?_ (won_coh _ _ _ (evolve_pure M hp m) ht)
    exact route_coh _ (seen_yes b u) (seen_no e v)
  · refine Eq.trans ?_ (cross_coh (evolve M m) (seen b (Fin.tail p)) (seen e (Fin.tail q)))
    exact route_coh _ (seen_yes b u) (seen_yes e v)

variable {C D : Type} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]
  (c : I → C) (d : I → D)

lemma value_pair (hp : Pure M) (hi : Function.Injective fun i => (b i,e i))
    (hj : Function.Injective fun i => (c i,d i))
    {p q : Fin m → Bool} (h : ∀ k, p k = true ∨ q k = true) :
    value M b e p q + value M c d q p =
      if ∀ k, p k = true ∧ q k = true then coh (route M b e) + coh (route M c d) else 0 := by
  induction m with
  | zero => simp [value_zero]
  | succ n ih =>
    have hx := ih (p:=Fin.tail p) (q:=Fin.tail q) (fun i => h i.succ)
    rw [value_step M b e hp hi h,value_step M c d hp hj (fun k => (h k).symm)]
    simp only [Fin.forall_fin_succ]
    have hz := h 0
    cases u : p 0 <;> cases v : q 0 <;> simp [u,v] at hz ⊢
    exact hx


open Lean in
run_cmd do
  for n in #[``value, ``value_zero, ``seen_yes, ``seen_no, ``value_step, ``value_pair] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
