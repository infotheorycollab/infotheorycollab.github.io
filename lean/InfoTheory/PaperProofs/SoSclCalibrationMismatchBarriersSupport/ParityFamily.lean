module
public import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ErasurePaths
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! At the sole prune preceding the parity constraint, the two halves of
the channel input are a free binary vector and its translate by a constant.
Fourier expansion at the all-ones character isolates the exact correction. -/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Parity

open scoped Classical
variable {I : Type*} [Fintype I]

def sign (b : Bool) : ℝ := if b then -1 else 1

def total (w : I → Bool → ℝ) := ∑ x : I → Bool, ∏ i, w i (x i)

def valid (w : I → Bool → ℝ) :=
  ∑ x : I → Bool, if (∏ i, sign (x i)) = 1 then ∏ i, w i (x i) else 0

theorem sign_cases (x : I → Bool) : (∏ i, sign (x i)) = 1 ∨ (∏ i, sign (x i)) = -1 := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [Finset.prod_insert h]
    rcases ih with ih | ih <;> cases hx : x a <;> simp [sign] at ih ⊢ <;> simp [ih]

theorem parity (w : I → Bool → ℝ) :
    2*valid w = total w + ∏ i, (w i false - w i true) := by
  have h : (∏ i, (w i false - w i true)) =
      ∑ x : I → Bool, ∏ i, sign (x i)*w i (x i) := by
    rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (fun i b => sign b*w i b)]
    apply Finset.prod_congr rfl
    intro i _
    simp [sign, sub_eq_add_neg, add_comm]
  rw [h, total, valid, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib]
  rcases sign_cases x with h|h <;> simp [h, two_mul, show (-1:ℝ) ≠ 1 by norm_num]

theorem exact_iff (w : I → Bool → ℝ) :
    valid w = total w/2 ↔ ∃ i, w i false = w i true := by
  have h : (∏ i, (w i false - w i true)) = 0 ↔ ∃ i, w i false = w i true := by
    simp [Finset.prod_eq_zero_iff, sub_eq_zero]
  rw [← h]
  constructor <;> intro hh <;> linarith [parity w]

theorem total_eq (w : I → Bool → ℝ) :
    total w = ∏ i, (w i true + w i false) := by
  unfold total
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) w]
  simp

def bsc (p : ℝ) (y x : Bool) := if y = x then 1-p else p

def pair (p : ℝ) (y z : I → Bool) (b : Bool) (i : I) (x : Bool) :=
  bsc p (y i) (b ^^ x) * bsc p (z i) x

omit [Fintype I] in
theorem matched (p : ℝ) (y z : I → Bool) (b : Bool) (i : I)
    (h : (y i ^^ z i) = b) :
    pair p y z b i true + pair p y z b i false = (1-p)^2+p^2 ∧
    pair p y z (!b) i true + pair p y z (!b) i false = 2*p*(1-p) := by
  subst b
  unfold pair bsc
  cases y i <;> cases z i <;> simp <;> constructor <;> ring

omit [Fintype I] in
theorem mismatch (p : ℝ) (y z : I → Bool) (b : Bool) (i : I)
    (h : (y i ^^ z i) ≠ b) :
    pair p y z b i false = pair p y z b i true := by
  unfold pair bsc
  cases b <;> cases hy : y i <;> cases hz : z i <;> simp [hy,hz,mul_comm] at h ⊢

theorem bsc_exact [Nonempty I] {p : ℝ} (hp : 0 < p) (hu : p < 1/2)
    (y z : I → Bool) (b : Bool)
    (pruned : total (pair p y z b) ≤ total (pair p y z (!b))) :
    valid (pair p y z b) = total (pair p y z b)/2 := by
  rw [exact_iff]
  by_cases h : ∃ i, (y i ^^ z i) ≠ b
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, mismatch p y z b i hi⟩
  push Not at h
  exfalso
  rw [total_eq, total_eq] at pruned
  simp_rw [fun i => (matched p y z b i (h i)).1,
    fun i => (matched p y z b i (h i)).2, Finset.prod_const, Finset.card_univ] at pruned
  have h1 : 2*p*(1-p) < (1-p)^2+p^2 := by
    nlinarith [sq_pos_of_pos (show 0 < 1-2*p by linarith)]
  exact (not_le.mpr (pow_lt_pow_left₀ h1
    (by have : 0 < 1-p := by linarith
        positivity) Fintype.card_ne_zero)) pruned

/-- The erasure pattern revealing exactly the first half forces every
coordinate in the second half. Both branch weights are one before the common
output factor. The forced parity is even for either branch at even M. -/
def erased (b : Bool) (_ : I) (x : Bool) : ℝ := if x = b then 1 else 0

theorem erasure_total (b : Bool) : total (erased (I := I) b) = 1 := by
  cases b <;> simp [total_eq, erased]

theorem erasure_valid (he : Even (Fintype.card I)) (b : Bool) :
    valid (erased (I := I) b) = 1 := by
  have h := parity (erased (I := I) b)
  rw [erasure_total] at h
  cases b <;> simp [erased, he.neg_one_pow] at h <;> linarith

theorem unequal_pairs (w : I → Bool → ℝ) (h : ∀ i, w i false ≠ w i true) :
    valid w ≠ total w/2 := fun eq => (exact_iff w).mp eq |>.elim h

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Parity
