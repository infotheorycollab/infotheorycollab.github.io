import InfoTheory.PaperProofs.StationarySecretKeySupport.Run
import InfoTheory.Bridge.ChannelCoding

/-!
# Uniform random phase

A phase can be averaged out of conditional entropy when it is already
recoverable from the conditioning data. These identities also cover zero atoms.
-/

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

variable {I W U A B C : Type} [Fintype I] [Fintype W] [Fintype U] [Fintype A]
  [Fintype B] [Fintype C]

def slice (f : I × W → A) (i : I) : W → A := fun w => f (i,w)

theorem tagged_mass (q : ProbDist I) (p : ProbDist W) (x : I × W → A) (i : I) (a : A) :
    ((q.prod p).map (Prod.fst ⊙ x)).pmf (i,a) = q.pmf i * (p.map (slice x i)).pmf a := by
  classical
  simp only [ProbDist.map, ProbDist.prod, pair, Prod.mk.injEq, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp only [slice, true_and, ← mul_ite_zero, ← Finset.mul_sum, eq_self]
    rfl
  · intro j _ h
    simp [h]
  · simp

theorem tagged_H (q : ProbDist I) (p : ProbDist W) (x : I × W → A) :
    H (q.prod p) (Prod.fst ⊙ x) =
      shannonEntropy q + ∑ i, q.pmf i * H p (slice x i) := by
  unfold H shannonEntropy
  rw [Fintype.sum_prod_type]
  simp_rw [tagged_mass, negPLogP_mul (q.nonneg _) ((p.map _).nonneg _),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, (p.map _).sum_one, one_mul]
  exact add_comm _ _

theorem tagged_HC (q : ProbDist I) (p : ProbDist W) (x : I × W → A) {y : I × W → B}
    (h : Knows y Prod.fst) :
    HC (q.prod p) x y = ∑ i, q.pmf i * HC p (slice x i) (slice y i) := by
  have e : H (q.prod p) y = H (q.prod p) (Prod.fst ⊙ y) :=
    H_eq _ fun i j => ⟨fun g => Prod.ext (h i j g) g, fun g => congrArg Prod.snd g⟩
  have f : H (q.prod p) (x ⊙ y) = H (q.prod p) (Prod.fst ⊙ x ⊙ y) :=
    H_eq _ fun i j => ⟨fun g => Prod.ext (h i j (congrArg Prod.snd g)) g,
      fun g => congrArg Prod.snd g⟩
  unfold HC
  rw [e, f, tagged_H, tagged_H, add_sub_add_left_eq_sub]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rfl

theorem shift_law [Nonempty I] (p : ProbDist W) (r : ProbDist U)
    (f : I × W → A) (g : I × U → A) (σ : Equiv.Perm I)
    (step : ∀ i, p.map (slice f i) = r.map (slice g (σ i))) :
    ((ProbDist.uniform (α := I)).prod p).map f =
      ((ProbDist.uniform (α := I)).prod r).map g := by
  classical
  apply pd_ext
  intro a
  simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type, ProbDist.uniform]
  refine Fintype.sum_equiv σ _ _ ?_
  intro i
  have e := congrArg (fun d => d.pmf a) (step i)
  simp only [ProbDist.map, slice] at e
  simp_rw [← mul_ite_zero, ← Finset.mul_sum]
  exact congrArg (fun z => 1 / (Fintype.card I : ℝ) * z) e

theorem HC_independent (p : ProbDist W) (q : ProbDist U) (x : W → A) (y : W → B) :
    HC (p.prod q) (liftPast x) (liftPast y ⊙ Prod.snd) = HC p x y := by
  have t := HC_chain (p.prod q) (liftPast x) (liftPast y) Prod.snd
  unfold HC at *
  change H (p.prod q) (liftPast (x ⊙ y) ⊙ Prod.snd) - _ = _ at t
  rw [H_fresh, H_fresh] at t
  rw [H_fresh]
  linarith only [t]

theorem HC_swap (p : ProbDist W) (x : W → A) (y : W → B) (z : W → C) :
    HC p (x ⊙ y) z = HC p y (x ⊙ z) + HC p x z := by
  rw [← HC_chain]
  unfold HC
  congr 1
  apply H_eq
  intro i j
  simp only [pair, Prod.mk.injEq, and_comm]

theorem HC_split (p : ProbDist W) (x : W → A) (y : W → B) (z : W → C) :
    HC p (x ⊙ y) z - HC p x z = HC p y (x ⊙ z) := by
  rw [HC_swap, add_sub_cancel_right]

theorem HC_two_ways (p : ProbDist W) (x : W → A) {y : W → B} {z : W → C}
    (h : Knows y z) (g : Knows z y ∨ Knows z x) : HC p x y = HC p x z := by
  apply le_antisymm (HC_mono _ _ h)
  rcases g with t | t
  · exact HC_mono _ _ t
  · rw [HC_zero _ t]
    exact HC_nonneg _ _ _

/-- Rebracket a fresh independent draw so the phase is outermost. -/
theorem rebracket (q : ProbDist I) (p : ProbDist W) (u : ProbDist U) :
    (q.prod (p.prod u)).map (fun r => ((r.1,r.2.1),r.2.2)) = (q.prod p).prod u := by
  classical
  apply pd_ext
  rintro ⟨⟨i,w⟩,z⟩
  simp [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type, and_assoc, ite_and, mul_assoc]

theorem push_phase (q : ProbDist I) (p : ProbDist W) (u : ProbDist U) (f : I × W → A) :
    (q.prod (p.prod u)).map (fun r => (f (r.1,r.2.1),r.2.2)) =
      ((q.prod p).map f).prod u := by
  rw [← push_fresh, ← rebracket, map_comp_eq]
  rfl

theorem phase_sum [Nonempty I] (p : ProbDist W) (x : I × W → A) {y : I × W → B}
    (h : Knows y Prod.fst) :
    (Fintype.card I : ℝ) * HC (ProbDist.uniform.prod p) x y =
      ∑ i, HC p (slice x i) (slice y i) := by
  rw [tagged_HC _ _ _ h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [ProbDist.uniform, hn]

run_cmd do
  for result in #[``tagged_mass,
      ``tagged_H,
      ``tagged_HC,
      ``shift_law,
      ``HC_independent,
      ``HC_swap,
      ``HC_split,
      ``HC_two_ways,
      ``rebracket,
      ``push_phase,
      ``phase_sum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
