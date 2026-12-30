import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.LowerRad

/-!
# Independent copies and sign symmetrisation
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X : Type*} [Fintype X]

/-- Law of a pair of independent draws. -/
def P2 (P : X → ℝ) : X × X → ℝ := fun p => P p.1 * P p.2

theorem P2_nonneg (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (p : X × X) : 0 ≤ P2 P p :=
  mul_nonneg (hP _) (hP _)

theorem P2_sum (P : X → ℝ) (hP1 : ∑ x, P x = 1) : ∑ p, P2 P p = 1 := by
  unfold P2
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hP1, mul_one, hP1]

/-- Expectation over a pair of independent codebooks. -/
theorem iidExp_pair (P : X → ℝ) (M : ℕ) (F : (Fin M → X) → (Fin M → X) → ℝ) :
    iidExp (P2 P) M (fun d => F (fun i => (d i).1) (fun i => (d i).2)) =
      ∑ a : Fin M → X, ∑ b : Fin M → X, (∏ i, P (a i)) * (∏ i, P (b i)) * F a b := by
  unfold iidExp
  rw [← (Equiv.arrowProdEquivProdArrow (Fin M) (fun _ => X) (fun _ => X)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow_symm_apply, P2, Finset.prod_mul_distrib]

theorem iidExp_pair_fst (P : X → ℝ) (hP1 : ∑ x, P x = 1) (M : ℕ) (F : (Fin M → X) → ℝ) :
    iidExp (P2 P) M (fun d => F (fun i => (d i).1)) = iidExp P M F := by
  have := iidExp_pair P M (fun a _ => F a)
  rw [this]
  unfold iidExp
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := iidExp_one P hP1 M
  calc ∑ b : Fin M → X, (∏ i, P (a i)) * (∏ i, P (b i)) * F a
      = (∏ i, P (a i)) * F a * ∑ b : Fin M → X, ∏ i, P (b i) := by
        rw [Finset.mul_sum]; congr 1; ext b; ring
    _ = _ := by rw [h1, mul_one]

theorem iidExp_pair_snd (P : X → ℝ) (hP1 : ∑ x, P x = 1) (M : ℕ) (F : (Fin M → X) → ℝ) :
    iidExp (P2 P) M (fun d => F (fun i => (d i).2)) = iidExp P M F := by
  have := iidExp_pair P M (fun _ b => F b)
  rw [this, Finset.sum_comm]
  unfold iidExp
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 := iidExp_one P hP1 M
  calc ∑ a : Fin M → X, (∏ i, P (a i)) * (∏ i, P (b i)) * F b
      = (∏ i, P (b i)) * F b * ∑ a : Fin M → X, ∏ i, P (a i) := by
        rw [Finset.mul_sum]; congr 1; ext a; ring
    _ = _ := by rw [h1, mul_one]

/-- Fubini for two independent i.i.d. expectations. -/
theorem iidExp_comm {Z W : Type*} [Fintype Z] [Fintype W] (Q : Z → ℝ) (R : W → ℝ) (N M : ℕ)
    (F : (Fin N → Z) → (Fin M → W) → ℝ) :
    iidExp Q N (fun e => iidExp R M (fun c => F e c)) =
      iidExp R M (fun c => iidExp Q N (fun e => F e c)) := by
  unfold iidExp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  ring

/-- Coordinatewise swap according to signs. -/
def swapBy {M : ℕ} (ε : Fin M → Bool) (d : Fin M → X × X) : Fin M → X × X :=
  fun i => if ε i then d i else (d i).swap

theorem swapBy_invol {M : ℕ} (ε : Fin M → Bool) : Function.Involutive (swapBy (X := X) ε) := by
  intro d; funext i; simp only [swapBy]; split_ifs <;> simp

theorem iidExp_swapBy (P : X → ℝ) {M : ℕ} (ε : Fin M → Bool) (F : (Fin M → X × X) → ℝ) :
    iidExp (P2 P) M (fun d => F (swapBy ε d)) = iidExp (P2 P) M F := by
  unfold iidExp
  refine Fintype.sum_equiv (swapBy_invol ε).toPerm _ _ fun d => ?_
  simp only [Function.Involutive.coe_toPerm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [swapBy, P2]
  split_ifs <;> simp [mul_comm]

/-- Sign symmetrisation of a sum of antisymmetric increments. -/
theorem iidExp_rademacher (P : X → ℝ) {M : ℕ} {Y : Type*} (φ : X × X → Y → ℝ)
    (hφ : ∀ p y, φ p.swap y = -φ p y) (F : (Fin M → Y → ℝ) → ℝ) :
    iidExp (P2 P) M (fun d => F (fun i => φ (d i))) =
      iidExp (P2 P) M (fun d => iidExp half M (fun ε => F (fun i y => sgn (ε i) * φ (d i) y))) := by
  have h : ∀ ε : Fin M → Bool, iidExp (P2 P) M (fun d => F (fun i => φ (d i))) =
      iidExp (P2 P) M (fun d => F (fun i y => sgn (ε i) * φ (d i) y)) := by
    intro ε
    rw [← iidExp_swapBy P ε]
    congr 1; funext d; congr 1; funext i y
    simp only [swapBy, sgn]
    split_ifs <;> simp [hφ]
  calc iidExp (P2 P) M (fun d => F (fun i => φ (d i)))
      = iidExp half M (fun _ => iidExp (P2 P) M (fun d => F (fun i => φ (d i)))) :=
        (iidExp_const half half_sum M _).symm
    _ = iidExp half M (fun ε => iidExp (P2 P) M
          (fun d => F (fun i y => sgn (ε i) * φ (d i) y))) := by
        congr 1; funext ε; exact h ε
    _ = _ := iidExp_comm half (P2 P) M M (fun ε d => F (fun i y => sgn (ε i) * φ (d i) y))

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
