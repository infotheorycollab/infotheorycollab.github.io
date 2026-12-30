import InfoTheory.PaperProofs.StationarySecretKeySupport.Model

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

/-! Exchange one untouched coordinate with the next independent draw.
The laws may have zero atoms. No division by a probability is used. -/

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem pd_inhabited (p : ProbDist A) : Nonempty A := by
  by_contra h
  have : IsEmpty A := not_nonempty_iff.mp h
  have t := p.sum_one
  simp at t

theorem realize {V X Y : Type} [Nonempty Y] (f : V → X) (g : V → Y) (h : Knows f g) :
    ∃ a : X → Y, ∀ v, a (f v) = g v := by
  classical
  refine ⟨fun x => if e : ∃ v, f v = x then g e.choose else Classical.arbitrary Y, fun v => ?_⟩
  have e : ∃ w, f w = f v := ⟨v,rfl⟩
  simp only [e, ↓reduceDIte]
  exact h _ _ e.choose_spec

structure Exchange (p : ProbDist A) (q : ProbDist B) where
  run : A × B → A × B
  undo : Function.Involutive run
  weight : ∀ x, p.pmf (run x).1 * q.pmf (run x).2 = p.pmf x.1 * q.pmf x.2

variable {p : ProbDist A} {q : ProbDist B} {r : ProbDist C} {s : ProbDist D}

theorem exchange_law (e : Exchange p q) :
    (p.prod q).map (Prod.fst ∘ e.run) = p := by
  classical
  trans (p.prod q).map Prod.fst
  · apply pd_ext
    intro a
    simp only [ProbDist.map, ProbDist.prod]
    refine Fintype.sum_equiv (Equiv.mk e.run e.run e.undo e.undo) _ _ ?_
    intro x
    change (if (e.run x).1 = a then _ else _) =
      (if (e.run x).1 = a then p.pmf (e.run x).1 * q.pmf (e.run x).2 else _)
    rw [e.weight]
  · exact push_fst _ _

def idle (p : ProbDist A) (q : ProbDist B) : Exchange p q :=
  ⟨id,fun _ => rfl,fun _ => rfl⟩

def exchange (p : ProbDist A) : Exchange p p :=
  ⟨Prod.swap,fun _ => rfl,fun _ => mul_comm _ _⟩

def exProd (e : Exchange p q) (g : Exchange r s) : Exchange (p.prod r) (q.prod s) where
  run x := let u := e.run (x.1.1,x.2.1)
           let v := g.run (x.1.2,x.2.2)
           ((u.1,v.1),(u.2,v.2))
  undo := by
    rintro ⟨⟨a,c⟩,b,d⟩
    simp only [Prod.mk.eta,e.undo _,g.undo _]
  weight := by
    rintro ⟨⟨a,c⟩,b,d⟩
    simp only [ProbDist.prod]
    rw [mul_mul_mul_comm,e.weight,g.weight,mul_mul_mul_comm]

def exLeft (e : Exchange p q) (r : ProbDist C) : Exchange (p.prod r) q where
  run x := ((e.run (x.1.1,x.2) |>.1, x.1.2),(e.run (x.1.1,x.2)).2)
  undo := by
    rintro ⟨⟨a,c⟩,b⟩
    simp only [Prod.mk.eta,e.undo _]
  weight := by
    rintro ⟨⟨a,c⟩,b⟩
    simp only [ProbDist.prod]
    rw [mul_right_comm,e.weight,mul_right_comm]

def exRight (p : ProbDist A) (e : Exchange r q) : Exchange (p.prod r) q where
  run x := ((x.1.1,(e.run (x.1.2,x.2)).1),(e.run (x.1.2,x.2)).2)
  undo := by
    rintro ⟨⟨a,c⟩,b⟩
    simp only [Prod.mk.eta,e.undo _]
  weight := by
    rintro ⟨⟨a,c⟩,b⟩
    simp only [ProbDist.prod]
    rw [mul_assoc,e.weight,mul_assoc]

def exInput (e : Exchange p q) (s : ProbDist D) : Exchange p (q.prod s) where
  run x := ((e.run (x.1,x.2.1)).1,(e.run (x.1,x.2.1)).2,x.2.2)
  undo := by
    rintro ⟨a,b,d⟩
    simp only [Prod.mk.eta,e.undo _]
  weight := by
    rintro ⟨a,b,d⟩
    simp only [ProbDist.prod]
    rw [← mul_assoc,e.weight,mul_assoc]

def exIndex {n : ℕ} (j : Fin n) (e : Exchange p q) : Exchange (iidDist p n) q where
  run x := (Function.update x.1 j (e.run (x.1 j,x.2)).1,(e.run (x.1 j,x.2)).2)
  undo := by
    rintro ⟨a,b⟩
    simp only [Function.update_self,Prod.mk.eta,e.undo _,Function.update_idem,
      Function.update_eq_self]
  weight := by
    rintro ⟨a,b⟩
    simp only [iidDist]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i => p.pmf (a i)) (Finset.mem_univ j),
      Function.update_self,mul_right_comm,e.weight,mul_right_comm]
    congr 2
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

run_cmd do
  for result in #[``pd_inhabited,
      ``realize,
      ``exchange_law] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
