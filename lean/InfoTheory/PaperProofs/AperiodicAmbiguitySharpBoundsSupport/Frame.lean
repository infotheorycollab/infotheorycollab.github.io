module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Peaks

/-! The frame lower bound in ordered coordinates, retaining *all* permutations
of a word. This realizes the symmetric-tensor diagonal without normalization. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset
open scoped ComplexConjugate

variable {A B D I : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype I]

theorem swap_four {R : Type} [AddCommMonoid R] (f : A → B → D → I → R) :
    (∑ a, ∑ b, ∑ d, ∑ i, f a b d i) = ∑ d, ∑ i, ∑ a, ∑ b, f a b d i := by
  rw [sum_comm_cycle]
  exact sum_congr rfl fun _ _ => sum_comm_cycle

def dot (u v : D → ℂ) := ∑ d, u d * conj (v d)

theorem frame (u : A → D → ℂ) (w : A → ℝ) :
    ∑ a, ∑ b, w a * w b * ‖dot (u a) (u b)‖ ^ 2 =
    ∑ d, ∑ e, ‖∑ a, (w a : ℂ) * (u a d * conj (u a e))‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    ← Complex.mul_conj', dot, map_sum, map_mul, starRingEnd_self_apply, Complex.conj_ofReal,
    sum_mul, mul_sum]
  rw [swap_four]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

variable {r : ℕ}

def tensor (r : ℕ) (u : D → ℂ) (x : Fin r → D) := ∏ i, u (x i)

theorem dot_tensor (r : ℕ) (u v : D → ℂ) :
    dot (tensor r u) (tensor r v) = dot u v ^ r := by
  unfold dot tensor
  simp only [map_prod, ← prod_mul_distrib]
  simpa using (Fintype.prod_sum (fun (_ : Fin r) (d : D) => u d * conj (v d))).symm

def Same (x y : Fin r → D) : Prop := ∃ σ : Equiv.Perm (Fin r), y = x ∘ σ

open scoped Classical in
def pairCount (r : ℕ) (D : Type) [Fintype D] :=
  ∑ x : Fin r → D, ∑ y : Fin r → D, if Same x y then (1 : ℝ) else 0

def P (r m : ℕ) := pairCount r (Fin m)

open scoped Classical in
theorem diagonal (r : ℕ) (u : A → D → ℂ) (w : A → ℝ) :
    (∑ a, ∑ b, w a * w b *
      ∑ x : Fin r → D, ∑ y : Fin r → D,
        if Same x y then ‖tensor r (u a) x‖^2 * ‖tensor r (u b) x‖^2 else 0) ≤
    ∑ a, ∑ b, w a * w b * ‖dot (u a) (u b)‖ ^ (2*r) := by
  classical
  have hp (a b : A) : ‖dot (u a) (u b)‖ ^ (2*r) =
      ‖dot (tensor r (u a)) (tensor r (u b))‖^2 := by
    rw [dot_tensor, norm_pow, ← pow_mul, Nat.mul_comm]
  simp only [hp, mul_sum]
  conv_rhs =>
    rw [frame (fun a => tensor r (u a))]
  rw [swap_four]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases h : Same x y
  · obtain ⟨σ, hy⟩ := h
    have he (a : A) : tensor r (u a) y = tensor r (u a) x := by
      rw [hy]
      exact Equiv.prod_comp σ (fun i => u a (x i))
    have hm : Same x y := ⟨σ, hy⟩
    simp only [hm, ite_true, he, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    simp only [sq, sum_mul, mul_sum]
    exact le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring)
  · simp only [h, ite_false, mul_zero, sum_const_zero]
    exact sq_nonneg _

theorem inject_sum {f : D → ℝ} {g : A → ℝ} (e : A → D) (he : Function.Injective e)
    (hf : ∀ d, 0 ≤ f d) (hle : ∀ a, g a ≤ f (e a)) :
    ∑ a, g a ≤ ∑ d, f d := by
  classical
  calc
    _ ≤ ∑ a, f (e a) := sum_le_sum fun a _ => hle a
    _ = ∑ d ∈ univ.image e, f d := (sum_image he.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun d _ _ => hf d

open scoped Classical in
theorem common (r m : ℕ) (u v : D → ℂ) (e : Fin m → D) (he : Function.Injective e)
    (hu : ∀ i, ‖u (e i)‖ = 1) (hv : ∀ i, ‖v (e i)‖ = 1) :
    P r m ≤ ∑ x : Fin r → D, ∑ y : Fin r → D,
        if Same x y then ‖tensor r u x‖^2 * ‖tensor r v x‖^2 else 0 := by
  let f := fun x : Fin r → Fin m => e ∘ x
  have hf : Function.Injective f := by
    intro x y h
    exact funext fun i => he (congrFun h i)
  unfold P pairCount
  refine inject_sum f hf (fun x => sum_nonneg fun y _ => ?_) fun x => ?_
  · split <;> positivity
  refine inject_sum f hf (fun y => ?_) fun y => ?_
  · split <;> positivity
  by_cases h : Same x y
  · have h' : Same (f x) (f y) := by
      obtain ⟨σ, rfl⟩ := h
      exact ⟨σ, rfl⟩
    rw [ite_eq_left h, ite_eq_left h']
    simp [tensor, norm_prod, f, hu, hv]
  · rw [ite_eq_right h]
    split <;> positivity

theorem frame_lower (r : ℕ) (u : A → D → ℂ) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (m : A → A → ℕ)
    (h : ∀ a b, ∃ e : Fin (m a b) → D, Function.Injective e ∧
      (∀ i, ‖u a (e i)‖ = 1) ∧ (∀ i, ‖u b (e i)‖ = 1)) :
    ∑ a, ∑ b, w a * w b * P r (m a b) ≤
    ∑ a, ∑ b, w a * w b * ‖dot (u a) (u b)‖ ^ (2*r) := by
  apply le_trans _ (diagonal r u w)
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  obtain ⟨e, he, hu, hv⟩ := h a b
  exact mul_le_mul_of_nonneg_left (common r _ _ _ e he hu hv) (mul_nonneg (hw a) (hw b))

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
