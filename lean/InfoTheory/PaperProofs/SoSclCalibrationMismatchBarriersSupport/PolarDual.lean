module
public import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ErasurePaths
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Reversal duality for the half-erasure polar information set. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Polar
open scoped Classical

abbrev Bit := ZMod 2
abbrev Index (m : ℕ) := Fin m → Bool
abbrev Word (m : ℕ) := Index m → Bit
variable {m : ℕ}

def rev (a : Index m) : Index m := fun j => !(a j)
def flip (x : Word m) : Word m := fun j => x (rev j)

@[simp] theorem rev_rev (a : Index m) : rev (rev a) = a := by
  funext j; simp [rev]

@[simp] theorem flip_flip (x : Word m) : flip (flip x) = x := by
  funext j; simp [flip]

def kernel (a x : Bool) : Bit := if a || !x then 1 else 0

def G (a x : Index m) : Bit := ∏ j, kernel (a j) (x j)

def dot (x y : Word m) := ∑ j, x j * y j

theorem orthogonal (a b : Index m) :
    dot (G a) (flip (G b)) = if rev a = b then 1 else 0 := by
  have h (p q : Bool) :
      (∑ x : Bool, kernel p x * kernel q (!x)) = if (!p) = q then 1 else 0 := by
    cases p <;> cases q <;> decide
  simp only [dot, G, flip, rev, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => Bool)
    (fun i x => kernel (a i) x * kernel (b i) (!x))]
  simp_rw [h]
  split
  · rename_i he
    subst b
    simp [rev]
  rename_i hn
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

def encode (u : Word m) : Word m := fun x => ∑ a, u a * G a x

theorem involution (u : Word m) : encode (encode u) = u := by
  have h (p q : Bool) :
      (∑ x : Bool, kernel p x * kernel x q) = if p = q then 1 else 0 := by
    cases p <;> cases q <;> decide
  have hh (a b : Index m) : (∑ x, G a x * G x b) = if a = b then 1 else 0 := by
    simp only [G, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin m => Bool)
      (fun i x => kernel (a i) x * kernel x (b i))]
    simp_rw [h]
    split
    · rename_i he; subst b; simp
    rename_i hn
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  funext b
  simp only [encode, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hh]
  simp

theorem pairing (u v : Word m) :
    dot (encode u) (flip (encode v)) = ∑ a, u a * v (rev a) := by
  have h (a : Index m) : dot (G a) (flip (encode v)) = v (rev a) := by
    unfold dot
    simp only [flip, encode, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h' (b j : Index m) : G a j * (v b * G b (rev j)) = v b * (G a j * G b (rev j)) := by ring
    simp_rw [h', ← Finset.mul_sum]
    change (∑ b, v b * dot (G a) (flip (G b))) = _
    simp [orthogonal]
  conv_lhs =>
    unfold dot
    arg 2
    ext j
    lhs
    unfold encode
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  change (∑ a, u a * dot (G a) (flip (encode v))) = _
  simp_rw [h]

def good (a : Index m) := BEC.Z (List.ofFn a) (1/2) < 1/2

theorem rev_good (hm : 0 < m) (a : Index m) : good (rev a) ↔ ¬good a := by
  have hz : BEC.Z (List.ofFn a) (1/2) ≠ 1/2 := by
    cases m with
    | zero => omega
    | succ m => rw [List.ofFn_succ]; exact BEC.no_half _ _
  have h := BEC.complement (List.ofFn a) (1/2)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num, List.map_ofFn] at h
  unfold good
  change BEC.Z (List.ofFn (Bool.not ∘ a)) (1/2) < 1/2 ↔ _
  rw [h]
  rcases lt_or_gt_of_ne hz with hz|hz <;> constructor <;> intro hi <;> linarith

def code (m : ℕ) : Set (Word m) := {x | ∀ i, ¬ good i → encode x i = 0}
def dual (S : Set (Word m)) : Set (Word m) := {x | ∀ u ∈ S, dot u x = 0}

theorem duality (hm : 0 < m) : dual (code m) = flip '' (code m) := by
  ext x
  constructor
  · intro hx
    refine ⟨flip x, ?_, flip_flip _⟩
    intro i hi
    have h := (rev_good hm i).mpr hi
    let u : Word m := fun a => if a = rev i then 1 else 0
    have hu : encode u ∈ code m := by
      intro j hj
      rw [involution]
      exact ite_eq_right (show j ≠ rev i from fun he => hj (he.symm ▸ h))
    have hp := pairing u (encode (flip x))
    rw [involution, flip_flip, hx _ hu] at hp
    simpa [u] using hp.symm
  rintro ⟨y, hy, rfl⟩ u hu
  have hp := pairing (encode u) (encode y)
  rw [involution, involution] at hp
  rw [hp]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : good i
  · rw [hy _ (by rw [rev_good hm]; exact not_not.mpr h), mul_zero]
  rw [hu i h, zero_mul]

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Polar
