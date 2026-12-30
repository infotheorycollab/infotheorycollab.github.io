module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Cosecant
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Phases

/-! Completion with real frequencies, centered at the nearest rational grid point. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset Real AddChar
open Complex (I)
variable {p M d : ℕ} [NeZero p]

def offset : Option (Fin d ⊕ Fin d) → ℤ
  | none => 0
  | some (.inl i) => (i.val : ℤ)+1
  | some (.inr i) => -((i.val : ℤ)+1)

def centered (hp : p = 2*d+1) (a : ℤ) : Option (Fin d ⊕ Fin d) ≃ ZMod p :=
  Equiv.ofBijective (fun i => ((a + offset i : ℤ) : ZMod p)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp [ZMod.card,hp]; omega⟩
    intro i j he
    have hb (u : Option (Fin d ⊕ Fin d)) :
        0 ≤ offset u + d ∧ offset u + d < p := by
      rcases u with _|⟨x|x⟩ <;> simp only [offset] <;> omega
    have hh : ((offset i+d : ℤ) : ZMod p) = ((offset j+d : ℤ) : ZMod p) := by
      simp only [Int.cast_add, add_right_inj] at he
      simp only [Int.cast_add, he]
    rw [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt (hb i).1 (hb i).2,
      Int.emod_eq_of_lt (hb j).1 (hb j).2, add_left_inj] at hh
    rcases i with _|⟨x|x⟩ <;> rcases j with _|⟨y|y⟩ <;>
      simp only [offset,Option.some.injEq,Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff] at * <;>
      omega)

def kernel (M : ℕ) (z : Circle) (h : ZMod p) :=
  ∑ i : Fin M, ((z : ℂ)*ZMod.stdAddChar (-h))^i.val

theorem nearby (z : Circle) (hp : p = 2*d+1) (j : Fin d) (s : ℤ)
    (hs : s = j.val+1 ∨ s = -((j.val : ℤ)+1)) :
    let a := round ((z : ℂ).arg*p/(2*π))
    ‖kernel M z ((a+s : ℤ) : ZMod p)‖ ≤ 1 / sin (π*(j.val+1/2)/p) := by
  let y := (z : ℂ).arg*p/(2*π)
  let a := round y
  let x := π*(y-(a:ℝ)-s)/p
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have he : (z : ℂ) * ZMod.stdAddChar (-((a+s : ℤ) : ZMod p)) = Complex.exp ((2*x : ℝ)*I) := by
    rw [← Int.cast_neg,ZMod.stdAddChar_apply,ZMod.toCircle_intCast]
    have hz := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [Circle.norm_coe,Complex.ofReal_one,one_mul] at hz
    refine Eq.trans (congrArg (fun w => w * Complex.exp _) hz.symm) ?_
    rw [← Complex.exp_add]
    congr 1
    unfold x y
    push_cast
    have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    field_simp
    ring
  have h1 : |y - (a:ℝ)| ≤ 1/2 := abs_sub_round y
  have h2 := abs_le.mp h1
  have h3 : (j.val : ℝ)+1/2 ≤ |y-(a:ℝ)-s| ∧ |y-(a:ℝ)-s| ≤ (j.val : ℝ)+3/2 := by
    rcases hs with rfl|rfl <;> push_cast <;> rw [le_abs,abs_le] <;> constructor
    · right; linarith
    · constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.val]
    · left; linarith
    · constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have hx : |x| = π * |y-(a:ℝ)-s|/p := by
    unfold x; rw [abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos hp0]
  have hu : |x| ≤ π/2 := by
    rw [hx,div_le_iff₀ hp0]
    have hj : 2*(j.val : ℝ)+3 ≤ p := by exact_mod_cast (show 2*j.val+3 ≤ p by omega)
    nlinarith [pi_pos,h3.2]
  have hl : π*(j.val+1/2)/p ≤ |x| := by rw [hx]; gcongr; exact h3.1
  have ht : 0 < π*(j.val+1/2)/p := by positivity
  have hv := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hu hl
  dsimp only
  rw [le_div_iff₀ (sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos]))]
  refine le_trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) ?_
  change ‖kernel M z ((a+s : ℤ) : ZMod p)‖ * sin |x| ≤ 1
  unfold kernel
  simp_rw [he]
  exact geometric_bound M x

theorem kernel_sum (z : Circle) (hp : p = 2*d+1) (hd : 1 ≤ d) (hm : M ≤ p) :
    ∑ h : ZMod p, ‖kernel M z h‖ ≤ p * burden p := by
  let a := round ((z : ℂ).arg*p/(2*π))
  let e := centered hp a
  rw [← Equiv.sum_comp e (fun h => ‖kernel M z h‖), Fintype.sum_option, Fintype.sum_sum_type]
  apply le_trans _ (cosecant_sum d hd (by exact_mod_cast hp : (p : ℝ) = 2*d+1))
  rw [two_mul]
  refine add_le_add ?_ (add_le_add (sum_le_sum fun i _ => ?_) (sum_le_sum fun i _ => ?_))
  · unfold kernel
    refine (norm_sum_le _ _).trans ?_
    simp [ZMod.stdAddChar_apply,hm]
  · exact nearby z hp i _ (Or.inl rfl)
  · exact nearby z hp i _ (Or.inr rfl)

def complete (a b h : ZMod p) :=
  ∑ n : ZMod p, ZMod.stdAddChar (a*n^3 + b*n^2 + h*n)

theorem completion (a b : ZMod p) (z : Circle) :
    ∑ h : ZMod p, kernel M z h * complete a b h =
      p * partialSum p M a b z := by
  have ho (y : ZMod p) : ∑ h, ZMod.stdAddChar (y*h) =
      if y = 0 then (p : ℂ) else 0 := by
    split_ifs with h
    · simp [h,map_zero_eq_one,ZMod.card]
    exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)
  simp only [kernel,complete,partialSum,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ n : ZMod p, ((z : ℂ)^i.val * ZMod.stdAddChar (a*n^3 + b*n^2)) *
          ∑ h, ZMod.stdAddChar ((n-(i.val : ZMod p))*h) := by
      refine sum_congr rfl fun n _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [mul_pow, ← map_nsmul_eq_pow, nsmul_eq_mul, mul_assoc, ← map_add_eq_mul,
        mul_assoc, ← map_add_eq_mul]
      congr 2
      ring
    _ = _ := by
      simp only [ho,sub_eq_zero,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
      ring

theorem completed_bound (a b : ZMod p) (z : Circle) (hp : p = 2*d+1)
    (hd : 1 ≤ d) (hm : M ≤ p)
    (h : ∀ u, ‖complete a b u‖ ≤ 2*√p) :
    ‖partialSum p M a b z‖ ≤ 2*√p * burden p := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  apply le_of_mul_le_mul_left _ hp0
  calc
    _ = ‖∑ u, kernel M z u * complete a b u‖ := by
      rw [completion,norm_mul,Complex.norm_natCast]
    _ ≤ (∑ u : ZMod p, ‖kernel M z u‖) * (2*√p) := by
      refine (norm_sum_le _ _).trans ?_
      rw [sum_mul]
      exact sum_le_sum fun u _ => by rw [norm_mul]; gcongr; exact h u
    _ ≤ p * burden p * (2*√p) := by gcongr; exact kernel_sum z hp hd hm
    _ = _ := by ring

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
