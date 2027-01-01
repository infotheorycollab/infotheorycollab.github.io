import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Grid
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Conditional use of the real definite-parity transform of GSLW,
Corollary 18, in a known coordinate compression. -/
noncomputable section
open Matrix Real Finset InfoTheory
open scoped Matrix MatrixOrder ComplexOrder Kronecker ComplexConjugate Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
open Recovery (Op)
open Batch
variable {d : ℕ} {I K E : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype E] [DecidableEq E] {j : Fin d × E} {L Φ ε : ℝ}

def ParityTransform (e : I ↪ K) :=
  ∀ (P : Polynomial ℝ) (m : ℕ), P.natDegree ≤ m →
    (∀ x, P.eval (-x) = (-1:ℝ)^m * P.eval x) →
    (∀ x, |x| ≤ 1 → |P.eval x| ≤ 1) →
    ∃ F : (Unit → Op K) → Op (Bool × K), Circuit Unit K m F ∧
      ∀ (W : Op K), W ∈ unitary _ → W.IsHermitian → ∀ y : I → ℝ,
        (∀ i, |y i| ≤ 1) → (∀ i k, W (e i) (e k) = if i=k then (y i:ℂ) else 0) →
        F (fun _ => W) ∈ unitary _ ∧
        ∀ i k, F (fun _ => W) (extra e i) (extra e k) =
          if i=k then (↑(P.eval (y i)):ℂ) else 0

structure Approx (f : ℝ → ℝ) (m : ℕ) (ε : ℝ) where
  p : Polynomial ℝ
  degree : p.natDegree ≤ m
  parity : ∀ x, p.eval (-x) = (-1:ℝ)^m * p.eval x
  bound : ∀ x, |x| ≤ 1 → |p.eval x| ≤ 1
  close : ∀ x, |x| ≤ 1 → |p.eval x-f x| ≤ ε

lemma scalar_error {c s t : ℝ} (hc : |c-cos t| ≤ ε) (hs : |s-sin t| ≤ ε) :
    ‖((c:ℂ)+Complex.I*s)/2-Window.z t/2‖ ≤ ε := by
  have ht : Window.z t=(cos t:ℂ)+Complex.I*(sin t:ℂ) := by
    rw [Window.z,mul_comm,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin,mul_comm Complex.I]
  rw [← sub_div,norm_div,Complex.norm_two,ht,
    show (c:ℂ)+Complex.I*s-((cos t:ℂ)+Complex.I*(sin t:ℂ)) =
      ↑(c-cos t) + Complex.I*↑(s-sin t) by push_cast;ring]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  linarith

lemma conjugate_ok (A : I → Effect d) (u : Oracle d E j) :
    conjugate (reflect A) u.gate ∈ unitary _ ∧
    (conjugate (reflect A) u.gate).IsHermitian := by
  let B := u.gate ⊗ₖ (1 : Op (Bool × I))
  have hb : B ∈ unitary _ := by
    have hs : star B = star u.gate ⊗ₖ (1:Op (Bool × I)) := by
      rw [star_eq_conjTranspose,star_eq_conjTranspose]
      simp [B,conjTranspose_kronecker]
    constructor <;> rw [hs] <;> unfold B <;> rw [← mul_kronecker_mul] <;>
      simp only [u.unitary_gate.1,u.unitary_gate.2,one_mul,one_kronecker_one]
  have hbs : star B ∈ unitary _ := by constructor <;> rw [star_star] <;> first | exact hb.2 | exact hb.1
  exact ⟨(unitary _).mul_mem ((unitary _).mul_mem hbs (reflect_unitary A)) hb,
    by simp [Matrix.IsHermitian,conjugate,star_eq_conjTranspose,(reflect_herm (E:=E) A).eq,
        Matrix.mul_assoc]⟩

set_option maxHeartbeats 900000 in
theorem phase_circuit [Nonempty I] (hL : 0 < L) (X : I → Mat d)
    (hx : ∀ i, (X i).IsHermitian)
    (ht : ParityTransform (point (I:=I) j)) {m n : ℕ}
    (C : Approx (fun x => cos (Φ*x)) m ε) (S : Approx (fun x => sin (Φ*x)) n ε)
    (he : ε ≤ 1/8) :
    ∃ F : (Unit → Op (Fin d × E)) → Op (Bool × Bool × flag d E I),
      Circuit Unit (Fin d × E) (6*(n+m)) F ∧
      ∀ u : Oracle d E j,
        let V := inject (extra (extra (point (I:=I) j)))
        let a := fun i => if ‖X i‖ ≤ L then (X i*u.state.mat).trace.re/L else 0
        ‖F (fun _ => u.gate)*V - V*diagonal (fun i => Window.z (Φ*a i))‖ ≤ 8*ε := by
  obtain ⟨F,hF,hf⟩ := ht C.p m C.degree C.parity C.bound
  obtain ⟨G,hG,hg⟩ := ht S.p n S.degree S.parity S.bound
  let A := fun i => sensor hL (X i) (hx i)
  let W := fun (w : Unit → Op (Fin d × E)) (_ : Unit) => conjugate (reflect A) (w ())
  let e := extra (extra (point (I:=I) j))
  have hB := boosted_cost (inject_ok e) (lcu_cost hF hG)
  have hT := substitute hB W (fun _ => query_cost A)
  rw [show 2*(3*(n+m))=6*(n+m) by omega] at hT
  refine ⟨_,hT,?_⟩
  intro u
  let y := fun i => coord u.state hL (X i) (hx i)
  have hy : ∀ i, |y i| ≤ 1 := fun i => coord_range _ _ _ _
  obtain ⟨hw,hw'⟩ := conjugate_ok A u
  obtain ⟨hc,hc'⟩ := hf _ hw hw' y hy (signed_compression u hL X hx)
  obtain ⟨hs,hs'⟩ := hg _ hw hw' y hy (signed_compression u hL X hx)
  have z : ∀ i, ‖Window.z (Φ*y i)‖=1 := fun i => Window.norm_z _
  have H := joint_error (inject_ok e) (lcu_ok hc hs) (lcu_diag _ _ _ hc' hs') z
    (fun i => scalar_error (C.close _ (hy i)) (S.close _ (hy i))) he
  simp only [y,coord_eval] at H
  exact H

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
