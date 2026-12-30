module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # Separating a matrix upper envelope from the positive semidefinite cone -/
@[expose] public section
noncomputable section
open Filter Finset Matrix
open scoped Topology
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
variable {ι : Type} [Fintype ι]
def strictCone (ι : Type) [Fintype ι] : Set (ι → ι → ℝ) :=
  {b | ∃ C : Matrix ι ι ℝ, C.PosSemidef ∧ ∀ i j, C i j < b i j}
structure Witness (b Y : ι → ι → ℝ) : Prop where
  pos : ∀ i j, 0 ≤ Y i j
  quad : ∀ z : ι → ℝ, 0 ≤ ∑ i, ∑ j, Y i j * (z i * z j)
  mass : 0 < ∑ i, ∑ j, Y i j
  bound : (∑ i, ∑ j, Y i j * b i j) ≤ 0

theorem open_strict : IsOpen (strictCone ι) := by
  have he : strictCone ι = ⋃ C : Matrix ι ι ℝ, ⋃ _ : C.PosSemidef,
      ⋂ i, ⋂ j, {b : ι → ι → ℝ | C i j < b i j} := by
    ext b
    simp [strictCone]
  rw [he]
  exact isOpen_iUnion fun C => isOpen_iUnion fun _ =>
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const ((continuous_apply j).comp (continuous_apply i))

theorem convex_strict : Convex ℝ (strictCone ι) := by
  rintro b ⟨C,hC,hc⟩ e ⟨D,hD,hd⟩ x y hx hy he
  refine ⟨_,(hC.smul hx).add (hD.smul hy),fun i j => ?_⟩
  change x * C i j + y * D i j < x * b i j + y * e i j
  rcases hx.eq_or_lt with h|h
  · subst x
    simp only [zero_mul,zero_add] at *
    exact mul_lt_mul_of_pos_left (hd _ _) (by linarith)
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hc _ _) h)
    (mul_le_mul_of_nonneg_left (hd _ _).le hy)

theorem separate {b : ι → ι → ℝ} (hb : b ∉ strictCone ι) : ∃ Y, Witness b Y := by
  classical
  obtain ⟨L,hL⟩ := geometric_hahn_banach_point_open convex_strict open_strict hb
  have one_mem : (1 : ι → ι → ℝ) ∈ strictCone ι :=
    ⟨0,Matrix.PosSemidef.zero,fun _ _ => zero_lt_one⟩
  have h0 := hL 1 one_mem
  have nonneg (v : ι → ι → ℝ) (C : Matrix ι ι ℝ) (hc : C.PosSemidef)
      (h : ∀ i j, C i j ≤ v i j) : 0 ≤ L v := by
    by_contra! hh
    let t := (L 1-L b)/(-L v)
    have ht : 0 < t := div_pos (sub_pos.mpr h0) (neg_pos.mpr hh)
    have he : 1 + t • v ∈ strictCone ι := by
      refine ⟨_,hc.smul ht.le, fun i j => ?_⟩
      change t * C i j < 1 + t * v i j
      linarith [mul_le_mul_of_nonneg_left (h i j) ht.le]
    have hl := hL _ he
    rw [map_add,map_smul,smul_eq_mul] at hl
    have hh' : t * (-L v) = L 1-L b := div_mul_cancel₀ _ (neg_pos.mpr hh).ne'
    linarith
  have hup : L b ≤ 0 := by
    by_contra! hh
    have ho := hh.trans h0
    have h := hL ((L b/L 1) • (1 : ι → ι → ℝ))
      ⟨0,Matrix.PosSemidef.zero,fun _ _ => mul_pos (div_pos hh ho) zero_lt_one⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ho.ne'] at h
    exact lt_irrefl _ h
  let E (i j k l : ι) : ℝ := if i = k then if j = l then 1 else 0 else 0
  let Y (i j : ι) := L (E i j)
  have eval (v : ι → ι → ℝ) : (∑ i, ∑ j, Y i j * v i j) = L v := by
    have he : (∑ i, ∑ j, v i j • E i j) = v := by
      funext k l
      simp [Pi.smul_apply,E,mul_ite]
    have h := congrArg L he
    simp only [map_sum,map_smul,smul_eq_mul] at h
    simpa only [Y,mul_comm] using h
  have hy (i j : ι) : 0 ≤ Y i j := by
    apply nonneg (E i j) 0 PosSemidef.zero
    intro k l
    simp [E]; split_ifs <;> norm_num
  refine ⟨Y,hy,?_,?_,(eval b).trans_le hup⟩
  · intro z
    rw [eval (fun i j => z i*z j)]
    apply nonneg _ _ (posSemidef_vecMulVec_self_star z)
    intro i j
    simp [vecMulVec]
  · by_contra! hn
    have he : (∑ i, ∑ j, Y i j) = 0 :=
      le_antisymm hn (sum_nonneg fun i _ => sum_nonneg fun j _ => hy i j)
    have ht (i j : ι) : Y i j = 0 := by
      have hr := (sum_eq_zero_iff_of_nonneg
        (fun i _ => sum_nonneg fun j _ => hy i j)).mp he i (mem_univ _)
      exact (sum_eq_zero_iff_of_nonneg (fun j _ => hy i j)).mp hr j (mem_univ _)
    rw [← eval b,← eval 1] at h0
    simp [ht] at h0
