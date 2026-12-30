import InfoTheory.Bridge.CoverThomas
import InfoTheory.Known.EntropyRegion

/-!
# Entropy calculus for finite paths

All entropies are those of the repository's finite distributions, in bits.
The last lemma compares two pasts after adjoining an independent innovation.
It does not assume a Markov identity or any entropy inequality about the path.
-/

open InfoTheory InfoTheory.Bridge InfoTheory.Known.MapEntropy
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

variable {Ω A B C D U : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype U]

def pair (x : Ω → A) (y : Ω → B) : Ω → A × B := fun w => (x w, y w)
scoped infixr:62 " ⊙ " => pair

def H (p : ProbDist Ω) (x : Ω → A) : ℝ := shannonEntropy (p.map x)

def HC (p : ProbDist Ω) (x : Ω → A) (y : Ω → B) : ℝ :=
  H p (x ⊙ y) - H p y

/-- `y` is determined by `x`. No positivity of individual atoms is needed. -/
def Knows (x : Ω → A) (y : Ω → B) : Prop := ∀ w v, x w = x v → y w = y v

omit [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] in
theorem Knows.trans {x : Ω → A} {y : Ω → B} {z : Ω → C}
    (h : Knows x y) (g : Knows y z) : Knows x z :=
  fun w v e => g w v (h w v e)

theorem H_eq (p : ProbDist Ω) {x : Ω → A} {y : Ω → B}
    (h : ∀ w v, x w = x v ↔ y w = y v) : H p x = H p y :=
  (entropy_map_eq_of_ker p h).symm

theorem HC_nonneg (p : ProbDist Ω) (x : Ω → A) (y : Ω → B) :
    0 ≤ HC p x y :=
  sub_nonneg.mpr (entropy_map_le_of_factor p fun _ _ e => congrArg Prod.snd e)

theorem HC_zero (p : ProbDist Ω) {x : Ω → A} {y : Ω → B} (h : Knows y x) :
    HC p x y = 0 := by
  apply sub_eq_zero.mpr
  apply H_eq
  exact fun w v => ⟨fun e => congrArg Prod.snd e, fun e => Prod.ext (h w v e) e⟩

theorem HC_chain (p : ProbDist Ω) (x : Ω → A) (y : Ω → B) (z : Ω → C) :
    HC p (x ⊙ y) z = HC p x (y ⊙ z) + HC p y z := by
  have t : H p ((x ⊙ y) ⊙ z) = H p (x ⊙ y ⊙ z) := by
    apply H_eq
    intro w v
    simp only [pair, Prod.mk.injEq, and_assoc]
  unfold HC
  rw [t]
  ring

theorem HC_more (p : ProbDist Ω) (x : Ω → A) (y : Ω → B) (z : Ω → C) :
    HC p x (y ⊙ z) ≤ HC p x z := by
  have t := condMutualInfo_nonneg (p.map (x ⊙ y ⊙ z))
  simp only [condMutualInfo, map_comp_eq] at t
  change 0 ≤ H p (x ⊙ z) + H p (y ⊙ z) - H p (x ⊙ y ⊙ z) - H p z at t
  unfold HC
  linarith only [t]

theorem HC_mono (p : ProbDist Ω) (x : Ω → A) {y : Ω → B} {z : Ω → C}
    (h : Knows y z) : HC p x y ≤ HC p x z := by
  refine le_trans (le_of_eq ?_) (HC_more p x y z)
  unfold HC
  congr 1
  · apply H_eq
    intro w v
    simp only [pair, Prod.mk.injEq]
    exact ⟨fun e => ⟨e.1, e.2, h w v e.2⟩, fun e => ⟨e.1, e.2.1⟩⟩
  · apply H_eq
    intro w v
    simp only [pair, Prod.mk.injEq]
    exact ⟨fun e => ⟨e, h w v e⟩, And.left⟩

theorem HC_cost (p : ProbDist Ω) (x : Ω → A) (y : Ω → B) (z : Ω → C) :
    HC p x z - HC p y z ≤ HC p x (y ⊙ z) := by
  have h : H p (x ⊙ z) ≤ H p ((x ⊙ y) ⊙ z) :=
    entropy_map_le_of_factor p fun _ _ e =>
      congrArg (fun r : (A × B) × C => (r.1.1, r.2)) e
  have c := HC_chain p x y z
  unfold HC at *
  linarith only [h, c]

theorem H_transport (p : ProbDist Ω) (f : Ω → A) (x : A → B) :
    H p (x ∘ f) = H (p.map f) x := by
  unfold H
  rw [map_comp_eq]

theorem HC_transport (p : ProbDist Ω) (f : Ω → A) (x : A → B) (y : A → C) :
    HC p (x ∘ f) (y ∘ f) = HC (p.map f) x y := by
  unfold HC
  rw [← H_transport, ← H_transport]
  rfl

theorem pd_ext {p q : ProbDist Ω} (h : ∀ x, p.pmf x = q.pmf x) : p = q := by
  cases p
  cases q
  congr
  exact funext h

theorem map_ident (p : ProbDist Ω) : p.map id = p := by
  classical
  apply pd_ext
  intro w
  simp [ProbDist.map]

theorem push_fst (p : ProbDist Ω) (q : ProbDist U) : (p.prod q).map Prod.fst = p := by
  classical
  apply pd_ext
  intro w
  simp [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type, ← Finset.mul_sum, q.sum_one]

theorem push_fresh (p : ProbDist Ω) (q : ProbDist U) (x : Ω → A) :
    (p.prod q).map (fun w => (x w.1, w.2)) = (p.map x).prod q := by
  classical
  apply pd_ext
  rintro ⟨a, u⟩
  simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type, Prod.mk.injEq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : x w = a <;> simp [h]

def liftPast (x : Ω → A) : Ω × U → A := x ∘ Prod.fst

theorem H_old (p : ProbDist Ω) (q : ProbDist U) (x : Ω → A) :
    H (p.prod q) (liftPast x) = H p x := by
  rw [liftPast, H_transport, push_fst]

theorem HC_old (p : ProbDist Ω) (q : ProbDist U) (x : Ω → A) (y : Ω → B) :
    HC (p.prod q) (liftPast x) (liftPast y) = HC p x y := by
  rw [liftPast, liftPast, HC_transport, push_fst]

theorem H_fresh (p : ProbDist Ω) (q : ProbDist U) (x : Ω → A) :
    H (p.prod q) (liftPast x ⊙ Prod.snd) = H p x + shannonEntropy q := by
  unfold H
  rw [show (liftPast (U := U) x ⊙ Prod.snd) = (fun w : Ω × U => (x w.1, w.2)) from rfl,
    push_fresh, shannonEntropy_prod]

/-- A deterministic output `f(s,u)` loses the conditional entropy of discarded input.
Here `b` may contain both past observations and past key symbols. -/
theorem step_balance (p : ProbDist Ω) (q : ProbDist U) (s : Ω → A) (b : Ω → B)
    (f : A × U → C) :
    H (p.prod q) ((f ∘ (liftPast s ⊙ Prod.snd)) ⊙ liftPast b) - H p (s ⊙ b) =
      shannonEntropy q - HC (p.prod q) (liftPast s ⊙ Prod.snd)
        ((f ∘ (liftPast s ⊙ Prod.snd)) ⊙ liftPast b) := by
  let w : Ω × U → A × U := liftPast s ⊙ Prod.snd
  have e : H (p.prod q) (w ⊙ (f ∘ w) ⊙ liftPast b) =
      H (p.prod q) (liftPast (s ⊙ b) ⊙ Prod.snd) := by
    apply H_eq
    intro i j
    change (w i, f (w i), b i.1) = (w j, f (w j), b j.1) ↔
      ((s i.1, b i.1), i.2) = ((s j.1, b j.1), j.2)
    simp only [Prod.mk.injEq]
    have t : w i = w j ↔ s i.1 = s j.1 ∧ i.2 = j.2 := by
      simp only [w, pair, liftPast, Function.comp_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨h, _, g⟩
      exact ⟨⟨(t.mp h).1, g⟩, (t.mp h).2⟩
    · rintro ⟨⟨h, g⟩, k⟩
      exact ⟨t.mpr ⟨h,k⟩, congrArg f (t.mpr ⟨h,k⟩), g⟩
  rw [H_fresh] at e
  unfold HC
  rw [e]
  ring

/-- Comparing two pasts. Enlarging the conditioning history only decreases the
uncertainty about the discarded input. No mixing assumption is used. -/
theorem step_comparison (p : ProbDist Ω) (q : ProbDist U) (s : Ω → A)
    {b : Ω → B} {e : Ω → D} (h : Knows b e) (f : A × U → C) :
    H (p.prod q) ((f ∘ (liftPast s ⊙ Prod.snd)) ⊙ liftPast e) - H p (s ⊙ e) ≤
    H (p.prod q) ((f ∘ (liftPast s ⊙ Prod.snd)) ⊙ liftPast b) - H p (s ⊙ b) := by
  rw [step_balance, step_balance]
  apply sub_le_sub_left
  apply HC_mono
  intro i j u
  simp only [pair, Prod.mk.injEq, liftPast, Function.comp_apply] at u ⊢
  exact ⟨u.1, h i.1 j.1 u.2⟩

run_cmd do
  for result in #[``Knows.trans,
      ``H_eq,
      ``HC_nonneg,
      ``HC_zero,
      ``HC_chain,
      ``HC_more,
      ``HC_mono,
      ``HC_cost,
      ``H_transport,
      ``HC_transport,
      ``pd_ext,
      ``map_ident,
      ``push_fst,
      ``push_fresh,
      ``H_old,
      ``HC_old,
      ``H_fresh,
      ``step_balance,
      ``step_comparison] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
