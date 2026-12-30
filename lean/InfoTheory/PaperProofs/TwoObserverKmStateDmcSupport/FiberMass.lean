import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Projection

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open Finset
namespace Nested
variable {G K : Type} [Fintype G] [Fintype K]

def mass (p : G → ℝ) (a : G → K) (k : K) := ∑ x, if a x = k then p x else 0

lemma sum_mass (p : G → ℝ) (a : G → K) : ∑ k, mass p a k = ∑ x, p x := by
  unfold mass
  rw [sum_comm]
  simp

def collision (p : G → ℝ) (a : G → K) :=
  Fintype.card K * ∑ k, mass p a k ^ 2

lemma expand (p : G → ℝ) (a : G → K) :
    collision p a = ∑ x, ∑ y, p x * p y *
      ((if a x = a y then (1:ℝ) else 0) * Fintype.card K) := by
  have hs : (∑ k, mass p a k ^ 2) = ∑ x, p x * mass p a (a x) := by
    simp_rw [sq]
    conv_lhs => arg 2; ext; lhs; unfold mass
    simp_rw [sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  rw [collision,hs,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mass,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : a i = a j
  · simp [h];ring
  simp [h,Ne.symm h]

variable {F L : Type} [Field F] [AddCommGroup G] [Module F G]
  [AddCommGroup K] [Module F K] [Fintype L] [AddCommGroup L] [Module F L]
  [Fintype (Checks F G K L)]

theorem collision_bound (p : G → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hf : ∀ i, p i * (Fintype.card K - 1 : ℝ) ≤ δ) :
    (∑ A : Checks F G K L, collision p (pre A)) ≤
      Fintype.card (Checks F G K L) * (1+δ) := by
  let m : ℝ := Fintype.card (Checks F G K L)
  have hm : 0 ≤ m := by unfold m;positivity
  simp_rw [expand]
  rw [sum_comm]
  have h (x : G) :
      (∑ A : Checks F G K L, ∑ y, p x * p y *
        ((if pre A x = pre A y then (1:ℝ) else 0) * Fintype.card K)) ≤
        p x * (m*(1+δ)) := by
    rw [sum_comm]
    have he (y : G) : (∑ A : Checks F G K L, p x * p y *
        ((if pre A x = pre A y then (1:ℝ) else 0) * Fintype.card K)) =
        p x * m * (p y + if x=y then p x * (Fintype.card K-1:ℝ) else 0) := by
      rw [← mul_sum,← sum_mul]
      by_cases ht : x=y
      · subst y
        simp [m];ring
      rw [prefix_collision ht,ite_eq_right ht]
      unfold m
      ring
    simp_rw [he]
    rw [← mul_sum,sum_add_distrib]
    simp only [sum_ite_eq,mem_univ,ite_true]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add hs (hf x)) (mul_nonneg (hp x) hm)
  refine (sum_le_sum (s:=univ) fun x _ => h x).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by positivity) hs

end Nested

open Lean in
run_cmd do
  for n in #[``Nested.sum_mass, ``Nested.collision_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
