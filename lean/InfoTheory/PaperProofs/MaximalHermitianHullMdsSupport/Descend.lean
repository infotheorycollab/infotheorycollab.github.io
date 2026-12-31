module
public import Mathlib.Algebra.Field.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Elliptic
variable {F K : Type*} [Field F] [Field K] {n : ℕ}
variable (A : ℕ → ℕ → F)

def ratio (i j : ℕ) := A (i+1) (j+1) / A i j

/-- Descent of projective translation to row and column weights. -/
theorem descend (hn : ∀ i j, A i j ≠ 0)
    (σ : F →+* K) (a b : ℕ → K) (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (he : ∀ i j, σ (A (i+1) (j+1))*b j = a i * σ (A i j)) :
    ∃ x y : ℕ → F, (∀ i, x i ≠ 0) ∧ (∀ j, y j ≠ 0) ∧
      ∀ i j, A (i+1) (j+1)*y j = x i*A i j := by
  have hr : ∀ i j, σ (ratio A i j) = a i / b j := by
    intro i j
    rw [ratio,map_div₀,div_eq_div_iff (show σ (A i j) ≠ 0 from fun h => hn i j (σ.injective (h.trans (map_zero σ).symm))) (hb _)]
    exact he i j
  have hne : ∀ i j, ratio A i j ≠ 0 := fun i j => div_ne_zero (hn _ _) (hn _ _)
  refine ⟨fun i => ratio A i 0,fun j => ratio A 0 0 / ratio A 0 j,
    fun _ => hne _ _,fun _ => div_ne_zero (hne _ _) (hne _ _),?_⟩
  intro i j
  apply σ.injective
  rw [map_mul,map_div₀,hr,hr,map_mul,hr]
  have hh := he i j
  field_simp [ha,hb]
  exact hh

def cumulative (x : ℕ → F) : ℕ → F
  | 0 => 1
  | i+1 => cumulative x i * x i

theorem cumulative_ne {x : ℕ → F} (hx : ∀ i, x i ≠ 0) (i : ℕ) : cumulative x i ≠ 0 := by
  induction i with
  | zero => exact one_ne_zero
  | succ i ih => exact mul_ne_zero ih (hx i)

/-- Entrywise right constacyclic commutation, including the two wrap edges. -/
def Commutes (n : ℕ) (γ : F) (B : ℕ → ℕ → F) :=
  (∀ i j, i+1 < n → j+1 < n → B (i+1) (j+1) = B i j) ∧
  (∀ i, i+1 < n → B (i+1) 0 = γ * B i (n-1)) ∧
  (∀ j, j+1 < n → γ * B 0 (j+1) = B (n-1) j) ∧
  B 0 0 = B (n-1) (n-1)

theorem gauge (hn : 0 < n) (h0 : A 0 0 ≠ 0) (hu : ∀ i, A i n = A i 0)
    (hv : ∀ j, A n j = A 0 j)
    {x y : ℕ → F} (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0)
    (he : ∀ i j, A (i+1) (j+1)*y j = x i*A i j) :
    ∃ r s : ℕ → F, (∀ i, r i ≠ 0) ∧ (∀ j, s j ≠ 0) ∧
      ∃ γ : F, γ ≠ 0 ∧ Commutes n γ (fun i j => r i*A i j*s j) := by
  let r := fun i => (cumulative x i)⁻¹
  let s := cumulative y
  let B := fun i j => r i * A i j * s j
  have hr : ∀ i, r i ≠ 0 := fun _ => inv_ne_zero (cumulative_ne hx _)
  have hs : ∀ i, s i ≠ 0 := cumulative_ne hy
  have hh : ∀ i j, B (i+1) (j+1) = B i j := by
    intro i j
    unfold B r s
    rw [cumulative,cumulative]
    field_simp [cumulative_ne hx,hx]
    linear_combination (cumulative y j) * he i j
  have hd : ∀ i, B i i = A 0 0 := by
    intro i
    induction i with
    | zero => simp [B,r,s,cumulative]
    | succ i ih => exact (hh i i).trans ih
  have hys : r n * s n = 1 := by
    have h := hd n
    unfold B at h
    rw [hu,hv] at h
    apply mul_right_cancel₀ h0
    rw [one_mul,mul_right_comm]
    exact h
  refine ⟨r,s,hr,hs,r n,hr n,fun i j _ _ => hh i j,?_,?_,(hd 0).trans (hd _).symm⟩
  · intro i _
    have h := hh i (n-1)
    rw [Nat.sub_add_cancel hn] at h
    change B (i+1) 0 = r n*B i (n-1)
    rw [← h]
    unfold B
    rw [hu,show s 0 = 1 from rfl]
    conv_lhs => rw [← hys]
    ring
  · intro j _
    have h := hh (n-1) j
    rw [Nat.sub_add_cancel hn] at h
    change r n*B 0 (j+1) = B (n-1) j
    rw [← h]
    unfold B
    rw [hv,show r 0 = 1 by simp [r,cumulative]]
    ring

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Elliptic
