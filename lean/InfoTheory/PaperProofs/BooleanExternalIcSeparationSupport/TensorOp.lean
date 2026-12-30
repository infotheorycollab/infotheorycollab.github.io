import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Tensor kernel operators on uniform finite product spaces. Averaging, coordinate
differences and the gadget all act through product kernels, so every operator identity
reduces to a one-coordinate identity. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

noncomputable section

/-- Expectation under the uniform law. -/
def mean {α : Type*} [Fintype α] (F : α → ℝ) : ℝ := (∑ a, F a) / (Fintype.card α : ℝ)

section Mean

variable {α β : Type*} [Fintype α] [Fintype β]

theorem mean_add (F G : α → ℝ) : mean (fun a => F a + G a) = mean F + mean G := by
  simp [mean, Finset.sum_add_distrib, add_div]

theorem mean_sub (F G : α → ℝ) : mean (fun a => F a - G a) = mean F - mean G := by
  simp [mean, Finset.sum_sub_distrib, sub_div]

theorem mean_mul_left (c : ℝ) (F : α → ℝ) : mean (fun a => c * F a) = c * mean F := by
  simp [mean, ← Finset.mul_sum, mul_div_assoc]

theorem mean_mul_right (c : ℝ) (F : α → ℝ) : mean (fun a => F a * c) = mean F * c := by
  simp only [mean, ← Finset.sum_mul]
  ring

theorem mean_sum {σ : Type*} (s : Finset σ) (F : σ → α → ℝ) :
    mean (fun a => ∑ i ∈ s, F i a) = ∑ i ∈ s, mean (F i) := by
  simp only [mean]
  rw [Finset.sum_comm, Finset.sum_div]

theorem mean_comm (F : α → β → ℝ) :
    mean (fun a => mean (fun b => F a b)) = mean (fun b => mean (fun a => F a b)) := by
  simp only [mean, ← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

theorem mean_const [Nonempty α] (c : ℝ) : mean (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem mean_nonneg {F : α → ℝ} (h : ∀ a, 0 ≤ F a) : 0 ≤ mean F :=
  div_nonneg (Finset.sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)

theorem mean_mono {F G : α → ℝ} (h : ∀ a, F a ≤ G a) : mean F ≤ mean G :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

theorem mean_equiv (e : α ≃ β) (F : β → ℝ) : mean (fun a => F (e a)) = mean F := by
  simp only [mean, Equiv.sum_comp e F, Fintype.card_congr e]

theorem mean_prod_type (F : α × β → ℝ) :
    mean F = mean (fun a => mean (fun b => F (a, b))) := by
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div, Nat.cast_mul]
  rw [div_div, mul_comm]

theorem mean_pi {n Ω : Type*} [Fintype n] [DecidableEq n] [Fintype Ω] (φ : n → Ω → ℝ) :
    mean (fun w : n → Ω => ∏ i, φ i (w i)) = ∏ i, mean (φ i) := by
  simp only [mean, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.prod_sum, Fintype.card_fun, Nat.cast_pow]

end Mean

section Forms

variable {α : Type*} [Fintype α]

/-- Uniform `L²` inner product. -/
def l2Inner (F G : α → ℝ) : ℝ := mean (fun a => F a * G a)

/-- Squared uniform `L²` norm. -/
def normSq (F : α → ℝ) : ℝ := l2Inner F F

/-- Uniform `L²` norm. -/
def l2Norm (F : α → ℝ) : ℝ := Real.sqrt (normSq F)

theorem l2Inner_comm (F G : α → ℝ) : l2Inner F G = l2Inner G F := by
  simp only [l2Inner, mul_comm]

theorem normSq_nonneg (F : α → ℝ) : 0 ≤ normSq F := mean_nonneg fun _ => mul_self_nonneg _

theorem l2Norm_nonneg (F : α → ℝ) : 0 ≤ l2Norm F := Real.sqrt_nonneg _

theorem l2Norm_sq (F : α → ℝ) : l2Norm F ^ 2 = normSq F := Real.sq_sqrt (normSq_nonneg F)

theorem l2Inner_sum_left {σ : Type*} (s : Finset σ) (F : σ → α → ℝ) (G : α → ℝ) :
    l2Inner (fun a => ∑ i ∈ s, F i a) G = ∑ i ∈ s, l2Inner (F i) G := by
  simp only [l2Inner, Finset.sum_mul, mean_sum]

theorem l2Inner_sum_right {σ : Type*} (s : Finset σ) (F : α → ℝ) (G : σ → α → ℝ) :
    l2Inner F (fun a => ∑ i ∈ s, G i a) = ∑ i ∈ s, l2Inner F (G i) := by
  simp only [l2Inner, Finset.mul_sum, mean_sum]

theorem l2Inner_smul_right (c : ℝ) (F G : α → ℝ) :
    l2Inner F (fun a => c * G a) = c * l2Inner F G := by
  simp only [l2Inner, ← mean_mul_left]
  congr 1
  funext a
  ring

theorem l2Inner_smul_left (c : ℝ) (F G : α → ℝ) :
    l2Inner (fun a => c * F a) G = c * l2Inner F G := by
  rw [l2Inner_comm, l2Inner_smul_right, l2Inner_comm]

theorem normSq_smul (c : ℝ) (F : α → ℝ) : normSq (fun a => c * F a) = c ^ 2 * normSq F := by
  unfold normSq
  rw [l2Inner_smul_left, l2Inner_smul_right]
  ring

theorem l2Inner_sq_le (F G : α → ℝ) : l2Inner F G ^ 2 ≤ normSq F * normSq G := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F G
  have hc : (0 : ℝ) ≤ ((Fintype.card α : ℝ) ^ 2)⁻¹ := by positivity
  have h2 := mul_le_mul_of_nonneg_right h hc
  simp only [normSq, l2Inner, mean]
  simp only [pow_two] at h2 ⊢
  calc _ = (∑ i, F i * G i) * (∑ i, F i * G i) * ((Fintype.card α : ℝ) * Fintype.card α)⁻¹ := by
        rw [div_mul_div_comm, div_eq_mul_inv]
    _ ≤ _ := h2
    _ = _ := by rw [div_mul_div_comm, div_eq_mul_inv]

theorem abs_l2Inner_le (F G : α → ℝ) : |l2Inner F G| ≤ l2Norm F * l2Norm G := by
  unfold l2Norm
  rw [← Real.sqrt_mul (normSq_nonneg F), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (l2Inner_sq_le F G)

end Forms

section Kernels

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [Fintype Ω]

/-- Composition of one-coordinate kernels with respect to the uniform law. -/
def kComp (k l : Ω → Ω → ℝ) : Ω → Ω → ℝ := fun a b => mean (fun c => k a c * l c b)

/-- The operator with product kernel `∏ i, k i (u i) (w i)`. -/
def tensorOp (k : n → Ω → Ω → ℝ) (F : (n → Ω) → ℝ) : (n → Ω) → ℝ :=
  fun u => mean (fun w => (∏ i, k i (u i) (w i)) * F w)

theorem tensorOp_comp (k l : n → Ω → Ω → ℝ) (F : (n → Ω) → ℝ) :
    tensorOp k (tensorOp l F) = tensorOp (fun i => kComp (k i) (l i)) F := by
  funext u
  simp only [tensorOp, kComp, ← mean_mul_left]
  rw [mean_comm]
  congr 1
  funext v
  rw [← mean_pi (fun i c => k i (u i) c * l i c (v i)), ← mean_mul_right]
  congr 1
  funext w
  rw [Finset.prod_mul_distrib]
  ring

theorem tensorOp_adjoint (k : n → Ω → Ω → ℝ) (F G : (n → Ω) → ℝ) :
    l2Inner (tensorOp k F) G = l2Inner F (tensorOp (fun i a b => k i b a) G) := by
  simp only [l2Inner, tensorOp, ← mean_mul_left, ← mean_mul_right]
  rw [mean_comm]
  congr 1
  funext w
  congr 1
  funext u
  ring

theorem tensorOp_smul (c : ℝ) (k : n → Ω → Ω → ℝ) (F : (n → Ω) → ℝ) :
    tensorOp k (fun w => c * F w) = fun u => c * tensorOp k F u := by
  funext u
  simp only [tensorOp, ← mean_mul_left]
  congr 1
  funext w
  ring

/-- A product function is mapped to the product of its one-coordinate images. -/
theorem tensorOp_prod (k : n → Ω → Ω → ℝ) (φ : n → Ω → ℝ) :
    tensorOp k (fun w => ∏ i, φ i (w i)) =
      fun u => ∏ i, mean (fun c => k i (u i) c * φ i c) := by
  funext u
  rw [← mean_pi (fun i c => k i (u i) c * φ i c)]
  simp only [tensorOp, Finset.prod_mul_distrib]

variable [DecidableEq Ω]

/-- Kernel of the identity operator. -/
def idKernel : Ω → Ω → ℝ := fun a b => if a = b then (Fintype.card Ω : ℝ) else 0

/-- Kernel of the zero-mean difference operator `I - E`. -/
def diffKernel : Ω → Ω → ℝ := fun a b => idKernel a b - 1

/-- Kernel of the averaging operator. -/
def avgKernel : Ω → Ω → ℝ := fun _ _ => 1

theorem idKernel_symm (a b : Ω) : idKernel a b = idKernel b a := by simp [idKernel, eq_comm]

theorem diffKernel_symm (a b : Ω) : diffKernel a b = diffKernel b a := by
  simp only [diffKernel, idKernel_symm]

theorem mean_idKernel_mul (a : Ω) (φ : Ω → ℝ) : mean (fun c => idKernel a c * φ c) = φ a := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by
    have : Nonempty Ω := ⟨a⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [mean, idKernel, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  field_simp

theorem mean_mul_idKernel (b : Ω) (φ : Ω → ℝ) : mean (fun c => φ c * idKernel c b) = φ b := by
  simp only [mul_comm (φ _), idKernel_symm _ b, mean_idKernel_mul]

theorem kComp_id_left (k : Ω → Ω → ℝ) : kComp idKernel k = k := by
  funext a b
  exact mean_idKernel_mul a (fun c => k c b)

theorem kComp_id_right (k : Ω → Ω → ℝ) : kComp k idKernel = k := by
  funext a b
  exact mean_mul_idKernel b (fun c => k a c)

theorem kComp_diff_left (k : Ω → Ω → ℝ) :
    kComp diffKernel k = fun a b => k a b - mean (fun c => k c b) := by
  funext a b
  simp only [kComp, diffKernel, sub_mul, one_mul, mean_sub, mean_idKernel_mul]

theorem kComp_diff_right (k : Ω → Ω → ℝ) :
    kComp k diffKernel = fun a b => k a b - mean (fun c => k a c) := by
  funext a b
  simp only [kComp, diffKernel, mul_sub, mul_one, mean_sub, mean_mul_idKernel]

theorem mean_idKernel_col (b : Ω) : mean (fun c => idKernel c b) = 1 := by
  simpa using mean_mul_idKernel b (fun _ => 1)

theorem mean_diffKernel_col (b : Ω) : mean (fun c => diffKernel c b) = 0 := by
  have : Nonempty Ω := ⟨b⟩
  simp only [diffKernel, mean_sub, mean_idKernel_col, mean_const, sub_self]

theorem kComp_diff_diff : kComp (diffKernel (Ω := Ω)) diffKernel = diffKernel := by
  rw [kComp_diff_left]
  funext a b
  rw [mean_diffKernel_col, sub_zero]

theorem kComp_diff_avg : kComp (diffKernel (Ω := Ω)) avgKernel = fun _ _ => 0 := by
  rw [kComp_diff_left]
  funext a b
  have : Nonempty Ω := ⟨a⟩
  simp only [avgKernel, mean_const, sub_self]

theorem kComp_avg_diff : kComp avgKernel (diffKernel (Ω := Ω)) = fun _ _ => 0 := by
  rw [kComp_diff_right]
  funext a b
  have : Nonempty Ω := ⟨a⟩
  simp only [avgKernel, mean_const, sub_self]

theorem kComp_avg_avg : kComp (avgKernel (Ω := Ω)) avgKernel = avgKernel := by
  funext a b
  have : Nonempty Ω := ⟨a⟩
  simp only [kComp, avgKernel, mul_one, mean_const]

theorem tensorOp_id (F : (n → Ω) → ℝ) : tensorOp (fun _ => idKernel) F = F := by
  funext u
  have h : ∀ w : n → Ω, (∏ i, idKernel (u i) (w i)) =
      if u = w then (Fintype.card (n → Ω) : ℝ) else 0 := by
    intro w
    by_cases hw : u = w
    · subst hw
      simp [idKernel]
    · rw [ite_eq_right hw]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [idKernel, hi])
  simp only [tensorOp, h]
  exact mean_idKernel_mul (Ω := n → Ω) u F

/-- The one-coordinate kernels selecting the Efron--Stein component on `S`. -/
def esKernel (S : Finset n) (i : n) : Ω → Ω → ℝ := if i ∈ S then diffKernel else avgKernel

/-- The Efron--Stein component on `S` for the uniform law, in kernel form. -/
def esComp (S : Finset n) (F : (n → Ω) → ℝ) : (n → Ω) → ℝ := tensorOp (esKernel S) F

theorem esKernel_symm (S : Finset n) (i : n) (a b : Ω) : esKernel S i a b = esKernel S i b a := by
  unfold esKernel
  split_ifs
  · exact diffKernel_symm a b
  · rfl

theorem prod_esKernel (S : Finset n) (u w : n → Ω) :
    (∏ i, esKernel S i (u i) (w i)) = ∏ i ∈ S, diffKernel (u i) (w i) := by
  have h (i : n) : esKernel S i (u i) (w i) = if i ∈ S then diffKernel (u i) (w i) else 1 := by
    unfold esKernel avgKernel
    split_ifs <;> rfl
  simp only [h, Finset.prod_ite_mem, Finset.univ_inter]

/-- The Efron--Stein components add up to the function. -/
theorem esComp_sum (F : (n → Ω) → ℝ) (u : n → Ω) :
    (∑ S : Finset n, esComp S F u) = F u := by
  conv_rhs => rw [← tensorOp_id F]
  simp only [esComp, tensorOp, prod_esKernel]
  rw [← mean_sum]
  congr 1
  funext w
  rw [← Finset.sum_mul]
  congr 1
  have h := Finset.prod_add (fun i => diffKernel (u i) (w i)) (fun _ => (1 : ℝ)) Finset.univ
  simp only [diffKernel, sub_add_cancel, Finset.prod_const_one, mul_one,
    Finset.powerset_univ] at h
  exact h.symm

theorem esComp_adjoint (S : Finset n) (F G : (n → Ω) → ℝ) :
    l2Inner (esComp S F) G = l2Inner F (esComp S G) := by
  unfold esComp
  rw [tensorOp_adjoint]
  congr 2
  funext i a b
  exact esKernel_symm S i b a

theorem esComp_comp_self (S : Finset n) (F : (n → Ω) → ℝ) :
    esComp S (esComp S F) = esComp S F := by
  unfold esComp
  rw [tensorOp_comp]
  congr 1
  funext i
  unfold esKernel
  split_ifs
  · exact kComp_diff_diff
  · exact kComp_avg_avg

theorem tensorOp_eq_zero (k : n → Ω → Ω → ℝ) (i : n) (h : k i = fun _ _ => 0)
    (F : (n → Ω) → ℝ) : tensorOp k F = fun _ => 0 := by
  funext u
  have hp (w : n → Ω) : (∏ j, k j (u j) (w j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h])
  simp [tensorOp, hp, mean]

theorem esComp_comp_ne {S T : Finset n} (hST : S ≠ T) (F : (n → Ω) → ℝ) :
    esComp S (esComp T F) = fun _ => 0 := by
  unfold esComp
  rw [tensorOp_comp]
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
    by_contra! h
    exact hST (Finset.ext h)
  refine tensorOp_eq_zero _ i ?_ F
  unfold esKernel
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
  · exact absurd (iff_of_true hS hT) hi
  · simp only [hS, hT, ↓reduceIte, kComp_diff_avg]
  · simp only [hS, hT, ↓reduceIte, kComp_avg_diff]
  · exact absurd (iff_of_false hS hT) hi

theorem esComp_orthogonal {S T : Finset n} (hST : S ≠ T) (F G : (n → Ω) → ℝ) :
    l2Inner (esComp S F) (esComp T G) = 0 := by
  rw [esComp_adjoint, esComp_comp_ne hST]
  simp [l2Inner, mean]

theorem normSq_esComp (S : Finset n) (F : (n → Ω) → ℝ) :
    normSq (esComp S F) = l2Inner F (esComp S F) := by
  unfold normSq
  rw [esComp_adjoint, esComp_comp_self]

/-- Parseval's identity for the Efron--Stein decomposition. -/
theorem parseval (F : (n → Ω) → ℝ) : normSq F = ∑ S : Finset n, normSq (esComp S F) := by
  simp only [normSq_esComp]
  rw [← l2Inner_sum_right]
  simp only [esComp_sum]
  rfl

theorem normSq_sum_esComp (𝒮 : Finset (Finset n)) (F : (n → Ω) → ℝ) :
    normSq (fun u => ∑ S ∈ 𝒮, esComp S F u) = ∑ S ∈ 𝒮, normSq (esComp S F) := by
  unfold normSq
  rw [l2Inner_sum_left]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [l2Inner_sum_right, Finset.sum_eq_single S]
  · intro T _ hT
    exact esComp_orthogonal (Ne.symm hT) F F
  · exact fun h => absurd hS h

theorem esComp_empty (F : (n → Ω) → ℝ) : esComp ∅ F = fun _ => mean F := by
  funext u
  simp [esComp, tensorOp, prod_esKernel]

end Kernels

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
