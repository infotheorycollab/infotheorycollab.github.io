module

public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Lattice
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite

open Finset Real
open scoped Classical

variable {α : Type*} [Fintype α] {P Y : α → ℝ} {a ρ D : ℝ} {q : ℕ}

/-- Unit-period indicator of the residue represented by u. -/
def mark (u v : ℝ) : ℝ := if ∃ l : ℤ, v-u = l then 1 else 0

theorem mark_nonneg (u v : ℝ) : 0 ≤ mark u v := by unfold mark; split <;> norm_num

def meanScore (P Y : α → ℝ) (n : ℕ) (g : ℝ → ℝ) :=
  ∑ x, joint P n x * g (total Y n x)

theorem mark_mix (hs : ∑ x, P x = 1) (hq : 0 < q) (hy : Lattice Y q a)
    (hρ : 0 ≤ ρ) (hr : Contract P Y q ρ) (n : ℕ) (u : ℝ)
    (hu : ∃ z : ℤ, q*(u-origin q n a) = (z:ℝ)) :
    |meanScore P Y n (mark u) - 1/q| ≤ ρ^n := by
  have h := kernel_error hs hq hρ hr n u
  have he (x : Fin n → α) :
      ∑ m ∈ range q, mode m (total Y n x-u) = mark u (total Y n x) * q := by
    have hv : ∃ z : ℤ, q*(total Y n x-u) = (z:ℝ) := by
      obtain ⟨j,hj⟩ := lattice_joint hq hy n x
      obtain ⟨k,hk⟩ := hu
      refine ⟨j-k,?_⟩
      rw [Int.cast_sub]
      linarith
    unfold mark
    split
    · next h => rw [one_mul]; exact (orthogonal hq hv).1 h
    · next h => rw [zero_mul]; exact (orthogonal hq hv).2 h
  simp_rw [he, ← mul_assoc, ← sum_mul] at h
  have hq' : 0 < (q:ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hq').mp
  have heq : (q:ℝ) * (meanScore P Y n (mark u) - 1/q) =
      meanScore P Y n (mark u)*q - 1 := by
    rw [mul_sub,mul_div_cancel₀ _ hq'.ne',mul_comm]
  change |meanScore P Y n (mark u)*q - 1| ≤ _ at h
  rw [← heq, abs_mul, abs_of_pos hq'] at h
  exact h

theorem split_score (P Y : α → ℝ) (m n : ℕ) (f : ℝ → ℝ) :
    meanScore P Y (m+n) f =
      ∑ x, joint P m x * meanScore P Y n (fun z => f (total Y m x + z)) := by
  let e : ((Fin m → α) × (Fin n → α)) ≃ (Fin (m+n) → α) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun z => (fun i => z (Fin.castAdd n i), fun i => z (Fin.natAdd m i))
      left_inv := by rintro ⟨x,y⟩; simp
      right_inv := by
        intro z
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp }
  unfold meanScore
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  change joint P (m+n) (Fin.append x y) * f (total Y (m+n) (Fin.append x y)) = _
  unfold joint total
  rw [Fin.prod_univ_add, Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,mul_assoc]

omit [Fintype α] in
theorem word_spread (hd : ∀ x y, Y x - Y y ≤ D) (n : ℕ) (x y : Fin n → α) :
    total Y n x - total Y n y ≤ n*D := by
  unfold total
  rw [← sum_sub_distrib]
  exact (sum_le_sum (s := univ) (fun i _ => hd (x i) (y i))).trans_eq (by simp)

theorem mass_compare {β : Type*} [Fintype β] {p r f g : β → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hr : ∀ x, 0 ≤ r x)
    (h : ∀ x y, f x ≤ g y) :
    (∑ x, p x * f x) * (∑ y, p y * r y) ≤ ∑ y, p y * (r y * g y) := by
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc (p y) (r y) (g y), mul_comm _ (g y)]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hp y) (hr y))
  calc
    _ ≤ ∑ x, p x * g y := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x y) (hp x)
    _ = _ := by rw [← sum_mul,hs,one_mul]

theorem mass_compare' {β : Type*} [Fintype β] {p r f g : β → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hr : ∀ x, 0 ≤ r x)
    (h : ∀ x y, f x ≤ g y) :
    (∑ x, p x * (r x * f x)) ≤ (∑ y, p y * g y) * (∑ x, p x * r x) := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc, mul_comm _ (f x)]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hp x) (hr x))
  calc
    _ = ∑ y, p y * f x := by rw [← sum_mul,hs,one_mul]
    _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h x y) (hp y)

set_option maxHeartbeats 800000 in
/-- Uniform transfer of any nonnegative monotone score to every residue.
The scalar comparisons are for the original sample size. Resampling the
last n symbols changes the sum by at most n times the alphabet spread. -/
theorem transfer (hp : ∀ i, 0 < P i) (hs : ∑ i, P i = 1)
    (hq : 0 < q) (hy : Lattice Y q a) (hρ : 0 ≤ ρ) (hr : Contract P Y q ρ)
    (hd : ∀ x y, Y x - Y y ≤ D) (m n : ℕ)
    (u : ℝ) (hu : ∃ z : ℤ, q*(u-origin q (m+n) a) = (z:ℝ))
    (f : ℝ → ℝ) (hf : ∀ z, 0 ≤ f z) (hm : Monotone f) :
    meanScore P Y (m+n) (fun s => f (s-n*D)) * (1/q-ρ^n) ≤
      meanScore P Y (m+n) (fun s => mark u s * f s) ∧
    meanScore P Y (m+n) (fun s => mark u s * f s) ≤
      meanScore P Y (m+n) (fun s => f (s+n*D)) * (1/q+ρ^n) := by
  have step (x : Fin m → α) :
      let v := total Y m x
      let r := fun y => mark u (v + total Y n y)
      let s := fun y => v + total Y n y
      (∑ y, joint P n y * f (s y - n*D)) * (1/q-ρ^n) ≤
        (∑ y, joint P n y * (r y * f (s y))) ∧
      (∑ y, joint P n y * (r y * f (s y))) ≤
        (∑ y, joint P n y * f (s y + n*D)) * (1/q+ρ^n) := by
    intro v r s
    have hshift : ∃ z : ℤ, q*(u-v-origin q n a) = (z:ℝ) := by
      obtain ⟨k,hk⟩ := hu
      obtain ⟨l,hl⟩ := lattice_joint hq hy m x
      refine ⟨k-l + ⌊q*m*a⌋ + ⌊q*n*a⌋ - ⌊q*(m+n:ℕ)*a⌋,?_⟩
      have hq' : (q:ℝ) ≠ 0 := by positivity
      unfold origin at hk hl ⊢
      simp only [Int.fract, mul_sub, mul_div_cancel₀ _ hq'] at hk hl ⊢
      unfold v
      push_cast at *
      linarith
    have hx : |(∑ y, joint P n y * r y) - 1/q| ≤ ρ^n := by
      have he (z : ℝ) : mark (u-v) z = mark u (v+z) := by
        unfold mark
        rw [show z-(u-v) = v+z-u by ring]
      simpa only [meanScore,he] using mark_mix hs hq hy hρ hr n (u-v) hshift
    have hpos : ∀ y, 0 ≤ joint P n y := fun y => (joint_pos hp n y).le
    have hnon : ∀ y, 0 ≤ r y := fun _ => mark_nonneg _ _
    have h₁ := abs_le.mp hx
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_left
        (show 1/(q:ℝ)-ρ^n ≤ ∑ y, joint P n y * r y by linarith)
        (sum_nonneg fun y _ => mul_nonneg (hpos y) (hf _))) ?_
      exact mass_compare hpos (joint_sum hs n) hnon
        (fun x y => hm (by unfold s; linarith [word_spread hd n x y]))
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (show ∑ y, joint P n y * r y ≤ 1/(q:ℝ)+ρ^n by linarith)
        (sum_nonneg fun y _ => mul_nonneg (hpos y) (hf _)))
      exact mass_compare' hpos (joint_sum hs n) hnon
        (fun x y => hm (by unfold s; linarith [word_spread hd n x y]))
  simp only [split_score P Y m n, sum_mul, mul_assoc]
  exact ⟨sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (step x).1 (joint_pos hp _ _).le,
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (step x).2 (joint_pos hp _ _).le⟩

/-- A fractional choice on a tied level is allowed to depend on the whole
word. Its contribution to the excess beyond the threshold is identically
zero. We bound its probability by scores of *unconditioned* sums. -/
theorem tied_tail (hp : ∀ i, 0 < P i) (hs : ∑ i, P i = 1)
    (hq : 0 < q) (hy : Lattice Y q a) (hρ : 0 ≤ ρ) (hr : Contract P Y q ρ)
    (hd : ∀ x y, Y x - Y y ≤ D) (m n : ℕ)
    (u : ℝ) (hu : ∃ z : ℤ, q*(u-origin q (m+n) a) = (z:ℝ))
    (T c : ℝ) (w : (Fin (m+n) → α) → ℝ)
    (hw : ∀ x, (if T < total Y (m+n) x then (1:ℝ) else 0) ≤ w x ∧
      w x ≤ (if T ≤ total Y (m+n) x then 1 else 0)) :
    let S := total Y (m+n)
    let μ := joint P (m+n)
    let A := ∑ x, μ x * (mark u (S x) * w x)
    let J := ∑ x, μ x * (mark u (S x) * (w x * (S x - c)))
    meanScore P Y (m+n) (fun s => if T < s-n*D then 1 else 0) * (1/q-ρ^n) ≤ A ∧
    A ≤ meanScore P Y (m+n) (fun s => if T ≤ s+n*D then 1 else 0) * (1/q+ρ^n) ∧
    0 ≤ J - (T-c)*A ∧ J - (T-c)*A ≤
      meanScore P Y (m+n) (fun s => max (s+n*D-T) 0) * (1/q+ρ^n) := by
  intro S μ A J
  have tr := transfer hp hs hq hy hρ hr hd m n u hu
  have h₁ := (tr (fun s => if T < s then 1 else 0)
    (by intro z; split <;> norm_num)
    (by intro x y h; dsimp only; split_ifs <;> norm_num; linarith)).1
  have h₂ := (tr (fun s => if T ≤ s then 1 else 0)
    (by intro z; split <;> norm_num)
    (by intro x y h; dsimp only; split_ifs <;> norm_num; linarith)).2
  have h₃ := (tr (fun s => max (s-T) 0) (fun _ => le_max_right _ _)
    (fun _ _ h => max_le_max (sub_le_sub_right h _) le_rfl)).2
  have hμ (x) : 0 ≤ μ x := (joint_pos hp _ _).le
  have hex : J - (T-c)*A = meanScore P Y (m+n) (fun s => mark u s * max (s-T) 0) := by
    unfold J A meanScore
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    have he : w x * (S x - T) = max (S x - T) 0 := by
      have h : (if T < S x then (1:ℝ) else 0) ≤ w x ∧
          w x ≤ (if T ≤ S x then 1 else 0) := hw x
      rcases lt_trichotomy (S x) T with hl | he | hg
      · simp [hl.not_ge,hl.not_gt] at h
        rw [le_antisymm h.2 h.1,zero_mul,max_eq_right (by linarith)]
      · simp [he]
      · simp [hg,hg.le] at h
        rw [le_antisymm h.2 h.1,one_mul,max_eq_left (by linarith)]
    change μ x * _ - _ = μ x * (mark u (S x) * max (S x-T) 0)
    rw [← he]
    ring
  rw [hex]
  refine ⟨h₁.trans ?_, le_trans ?_ h₂, ?_,h₃⟩
  · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hw x).1 (mark_nonneg _ _)) (hμ x)
  · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hw x).2 (mark_nonneg _ _)) (hμ x)
  · exact sum_nonneg fun x _ => mul_nonneg (hμ x)
      (mul_nonneg (mark_nonneg _ _) (le_max_right _ _))

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
