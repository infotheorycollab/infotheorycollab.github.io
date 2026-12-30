import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Lean.Util.CollectAxioms

/-! Construction and centering of Euclidean vectors from a conditionally
negative quadratic form. -/

open Finset Matrix
open scoped Matrix MatrixOrder InnerProductSpace

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

theorem euclidean_distance_matrix {d : ℕ} (D : Fin (d+1) → Fin (d+1) → ℝ)
    (hD : ∀ a b, D a b = D b a) (hdiag : ∀ a, D a a = 0)
    (hneg : ∀ x : Fin (d+1) → ℝ, (∑ a, x a) = 0 → ∑ a, ∑ b, x a*x b*D a b ≤ 0) :
    ∃ V : Fin (d+1) → EuclideanSpace ℝ (Fin d), ∀ a b, ‖V a-V b‖^2 = D a b := by
  classical
  let G : Matrix (Fin d) (Fin d) ℝ := fun a b =>
    (D a.succ 0+D b.succ 0-D a.succ b.succ)/2
  have hG : G.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext a b
      change star (G b a) = G a b
      rw [star_trivial]
      change (D b.succ 0+D a.succ 0-D b.succ a.succ)/2 =
        (D a.succ 0+D b.succ 0-D a.succ b.succ)/2
      rw [hD b.succ a.succ]
      ring
    · intro x
      let S := ∑ i, x i
      let A := ∑ i, x i*D i.succ 0
      let B := ∑ i, ∑ j, x i*x j*D i.succ j.succ
      let w : Fin (d+1) → ℝ := Fin.cases (-S) x
      have hw : ∑ i, w i = 0 := by simp [w,Fin.sum_univ_succ,S]
      have h0 : (∑ i, ∑ j, w i*w j*D i j) = -2*S*A+B := by
        simp only [Fin.sum_univ_succ, w, Fin.cases_zero, Fin.cases_succ,hdiag,mul_zero,zero_add]
        have h0' : (∑ j : Fin d, -S*x j*D 0 j.succ) = -S*A := by
          simp_rw [hD 0, mul_assoc,← Finset.mul_sum]
          rfl
        rw [h0',Finset.sum_add_distrib]
        have h1 : (∑ i : Fin d, x i * -S * D i.succ 0) = -S*A := by
          have h (i : Fin d) : x i * -S * D i.succ 0 = -S*(x i*D i.succ 0) := by ring
          simp_rw [h,← Finset.mul_sum,A]
        rw [h1]
        change -S*A+(-S*A+B) = _
        ring
      have hg : (star x ⬝ᵥ (G *ᵥ x)) = S*A-B/2 := by
        simp only [star_trivial,Matrix.mulVec,dotProduct,G,Finset.mul_sum]
        have h (i j : Fin d) :
            x i*((D i.succ 0+D j.succ 0-D i.succ j.succ)/2*x j) =
              (x i*D i.succ 0*x j+x i*(x j*D j.succ 0)-x i*x j*D i.succ j.succ)/2 := by ring
        simp_rw [h, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have h1 : (∑ i : Fin d, ∑ j : Fin d, x i*D i.succ 0*x j) = A*S := by
          simp only [← Finset.mul_sum,← Finset.sum_mul,A,S]
        have h2 : (∑ i : Fin d, ∑ j : Fin d, x i*(x j*D j.succ 0)) = S*A := by
          simp only [← Finset.mul_sum,← Finset.sum_mul,A,S]
        rw [h1,h2]
        change (A*S+S*A-B)/2 = _
        ring
      rw [hg]
      have hn := hneg w hw
      rw [h0] at hn
      linarith only [hn]
  let C := CFC.sqrt G
  have hC : C.IsHermitian := (CFC.sqrt_nonneg G).posSemidef.isHermitian
  have hCG : Cᴴ*C = G := by rw [hC.eq, ← sq]; exact CFC.sq_sqrt _ hG.nonneg
  let W (i : Fin d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j => C j i)
  have hinner (i j : Fin d) : ⟪W i,W j⟫_ℝ = G i j := by
    rw [← hCG]
    simp [PiLp.inner_apply,W,Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm]
  have hnorm (i : Fin d) : ‖W i‖^2 = D i.succ 0 := by
    rw [← real_inner_self_eq_norm_sq,hinner]
    dsimp [G]
    rw [hdiag]
    ring
  refine ⟨Fin.cases 0 W,?_⟩
  intro a b
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b
    · simp [hdiag]
    · simpa only [Fin.cases_zero,Fin.cases_succ,zero_sub,norm_neg,hD 0] using hnorm j
  · refine Fin.cases ?_ (fun j => ?_) b
    · simpa only [Fin.cases_zero,Fin.cases_succ,sub_zero] using hnorm i
    · simp only [Fin.cases_succ,norm_sub_sq_real,hnorm,hinner,G]
      ring

/-- Centering a weighted Euclidean configuration turns its energy into half
the weighted average of its squared pairwise distances. -/
theorem weighted_energy_center {α V : Type*} [Fintype α] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (f : α → ℝ) (z : α → V) (hf : ∑ a, f a = 1) :
    let μ := ∑ a, f a • z a
    (∑ a, f a*‖z a-μ‖^2) = (∑ a, ∑ b, f a*f b*‖z a-z b‖^2)/2 := by
  classical
  intro μ
  have hA : (∑ a, f a * ⟪z a,μ⟫_ℝ) = ‖μ‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [μ, sum_inner,real_inner_smul_left]
  have hB (a : α) : (∑ b, f b * ⟪z a,z b⟫_ℝ) = ⟪z a,μ⟫_ℝ := by
    simp only [μ,inner_sum,real_inner_smul_right]
  have hC (a : α) :
      (∑ b, f a*f b*‖z a-z b‖^2) =
        f a*(‖z a‖^2-2*⟪z a,μ⟫_ℝ + ∑ b, f b*‖z b‖^2) := by
    simp_rw [norm_sub_sq_real]
    have hterm (b : α) :
        f a*f b*(‖z a‖^2-2*⟪z a,z b⟫_ℝ+‖z b‖^2) =
          f a*(f b*‖z a‖^2-2*(f b*⟪z a,z b⟫_ℝ)+f b*‖z b‖^2) := by ring
    simp_rw [hterm,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,hf,one_mul,hB a]
  simp_rw [hC]
  simp only [norm_sub_sq_real,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,hf,one_mul]
  have hA' : (∑ a, f a*⟪z a,μ⟫_ℝ*2) = ‖μ‖^2*2 := by rw [← Finset.sum_mul,hA]
  ring_nf
  rw [hA']
  ring

run_cmd do
  for result in #[``euclidean_distance_matrix, ``weighted_energy_center] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
