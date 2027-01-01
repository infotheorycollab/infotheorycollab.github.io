import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Telescope
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Frame
import Mathlib.MeasureTheory.Integral.Prod

/-! A fresh Haar action on the free coordinates leaves the global frame law unchanged. -/
noncomputable section
open Matrix Finset Real MeasureTheory MeasureTheory.Measure
open scoped Matrix MatrixOrder ComplexOrder
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
open Recovery (Op Hist power GroupE uniform)
open Lobatto Orbit
attribute [local instance] Recovery.compact_unitaries Recovery.group_measurable Recovery.group_borel
variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Nonempty E]
  [Nonempty D] {V : Matrix D E ℂ}

def extMat (V : Matrix D E ℂ) (G : Op E) := (1 : Op D) - V*Vᴴ + V*G*Vᴴ

lemma ext_adj (V : Matrix D E ℂ) (G : Op E) :
    (extMat V G)ᴴ = extMat V Gᴴ := by simp [extMat,Matrix.mul_assoc]

lemma ext_act (hv : Vᴴ*V=1) (G : Op E) : extMat V G * V = V*G := by
  simp [extMat,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc,hv]

lemma ext_mul (hv : Vᴴ*V=1) (G L : Op E) :
    extMat V G * extMat V L = extMat V (G*L) := by
  conv_lhs => rhs; unfold extMat
  rw [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,ext_act hv,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,ext_act hv]
  simp [extMat,Matrix.mul_assoc]

def turn (g : GroupE E) : Op E := (g⁻¹).valᵀ

lemma turn_unitary (g : GroupE E) : (turn g)ᴴ * turn g=1 ∧ turn g * (turn g)ᴴ=1 := by
  simp only [turn,conjTranspose_transpose_eq_transpose_conjTranspose,← transpose_mul]
  simp only [
    ← star_eq_conjTranspose,(g⁻¹).property.1,(g⁻¹).property.2,transpose_one,and_self]

def shift (hv : Vᴴ*V=1) (g : GroupE E) : GroupE D :=
  ⟨extMat V (turn g)ᴴ,by
    constructor <;> simp only [star_eq_conjTranspose,ext_adj,conjTranspose_conjTranspose,
      ext_mul hv,(turn_unitary g).1,(turn_unitary g).2] <;> simp [extMat]⟩

lemma shift_cont (hv : Vᴴ*V=1) : Continuous (shift hv) := by
  apply Continuous.subtype_mk
  unfold extMat turn
  fun_prop

lemma turn_state (X : Matrix Unit E ℂ) (g : GroupE E) (l : ℝ) :
    turn g * state (X ()) l * (turn g)ᴴ = state (random X g) l := by
  have he : turn g *ᵥ X () = random X g := by
    ext i
    simp [turn,mulVec,dotProduct,random,Matrix.mul_apply,mul_comm]
  simp only [state, Matrix.mul_add,Matrix.add_mul, Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    mul_vecMulVec, vecMulVec_mul,← star_mulVec,he,(turn_unitary g).2]

lemma shift_action (hv : Vᴴ*V=1) {A : Op D} (ha : A.IsHermitian) (ha' : A*V=0)
    (g : GroupE E) (X : Matrix Unit E ℂ) (l t : ℝ) :
    (shift hv g).valᴴ * (A+(t:ℂ) • (V*state (X ()) l*Vᴴ)) * (shift hv g).val =
      A+(t:ℂ) • (V*state (random X g) l*Vᴴ) := by
  let U := (shift hv g).val
  have hu : A*U=A := by
    change A * extMat V (turn g)ᴴ = A
    simp [extMat, Matrix.mul_add,Matrix.mul_sub,← Matrix.mul_assoc,ha']
  have hu' : Uᴴ*A=A := by simpa [ha.eq] using congrArg Matrix.conjTranspose hu
  have hw : Uᴴ*V=V*turn g := by
    change (extMat V (turn g)ᴴ)ᴴ * V = _
    rw [ext_adj,conjTranspose_conjTranspose,ext_act hv]
  have hw' : Vᴴ*U=(turn g)ᴴ*Vᴴ := by simpa using congrArg Matrix.conjTranspose hw
  change Uᴴ * _ * U = _
  rw [Matrix.mul_add,Matrix.add_mul,hu',hu,Matrix.mul_smul,Matrix.smul_mul,
    ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ,hw,Matrix.mul_assoc _ Vᴴ U,hw',
    ← turn_state X g]
  simp only [Matrix.mul_assoc]

theorem haar_update (hv : Vᴴ*V=1) (f : GroupE D → ℝ) (hf : Continuous f) :
    (∫ u, f u ∂uniform D) =
      ∫ u, (∫ g, f (shift hv g * u) ∂uniform E) ∂uniform D := by
  have h : Continuous (Function.uncurry (fun u g => f (shift hv g * u))) :=
    hf.comp (((shift_cont hv).comp continuous_snd).mul continuous_fst)
  rw [integral_integral_swap_of_hasCompactSupport h (HasCompactSupport.of_compactSpace _)]
  simp_rw [integral_mul_left_eq_self]
  simp

lemma law_cont {A : Type} [TopologicalSpace A] {μ : Law} (h : Atoms μ)
    (f : A → ℝ → ℝ) (hf : ∀ x, Continuous (fun u => f u x)) :
    Continuous fun u => μ (f u) := by
  induction h with
  | point x _ => exact hf x
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | scale c _ _ ih => exact continuous_const.mul ih

def test {m : ℕ} (H : Op (Hist m D)) (U : GroupE D) (A : Op D) :=
  (H * power m (U.valᴴ * A * U.val)).trace.re

lemma test_cont {m : ℕ} (H : Op (Hist m D)) (A : Op D) :
    Continuous fun u => test H u A := by
  have h : Continuous fun u : GroupE D => u.valᴴ * A * u.val := by fun_prop
  have hp : Continuous fun u : GroupE D => power m (u.valᴴ * A * u.val) := by
    apply continuous_matrix
    intro i j
    simp only [power,Matrix.of_apply]
    exact continuous_finsetProd _ fun l _ => h.matrix_elem _ _
  exact Complex.continuous_re.comp ((continuous_const.matrix_mul hp).matrix_trace)

theorem frame_step {m k : ℕ} {r a b : ℝ} {μ ν : Law}
    (h : Atoms μ) (h' : Atoms ν)
    (hμ : μ (fun _ => 1)=1) (hν : ν (fun _ => 1)=1)
    (hmatch : ∀ i : ℕ, i ≤ k → μ (fun x => x^i)=ν (fun x => x^i))
    (hl : ∀ x ∈ Set.Icc (0:ℝ) 2, |a*x+b| ≤ 8/r)
    (hr : 0 < r) (hm : (m:ℝ) ≤ r^2/128)
    {X : Matrix Unit E ℂ} (hx : X*Xᴴ=1)
    {C : Op D} (hc : C.PosSemidef) (hc' : C.trace = 1)
    (hv : Vᴴ*V=1) {t : ℝ} (hz : (((1-t:ℝ):ℂ) • C)*V=0) (ht : t ∈ Set.Icc (0:ℝ) 1)
    {H : Op (Hist m D)} (hH : 0 ≤ H) (hH' : H ≤ 1) :
    let prob := fun u x => test H u (((1-t:ℝ):ℂ) • C+
      (t:ℂ) • (V*state (X ()) (a*x+b)*Vᴴ))
    |(∫ u, μ (prob u) ∂uniform D) - (∫ u, ν (prob u) ∂uniform D)| ≤ √(8*(1/2:ℝ)^k) := by
  intro prob
  have hf (x : ℝ) : Continuous fun u => prob u x := test_cont H _
  have hu := law_cont h prob hf
  have hw := law_cont h' prob hf
  have hi {f : GroupE D → ℝ} (hc : Continuous f) : Integrable f (uniform D) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub (hi hu) (hi hw),haar_update hv (fun u => μ (prob u) - ν (prob u)) (hu.sub hw),← Real.norm_eq_abs]
  suffices ∀ u : GroupE D, ‖∫ g, μ (prob (shift hv g * u)) - ν (prob (shift hv g * u)) ∂uniform E‖ ≤
      √(8*(1/2:ℝ)^k) by
    simpa using norm_integral_le_of_norm_le_const (μ:=uniform D) (Filter.Eventually.of_forall this)
  intro u
  have hi' {f : GroupE D → ℝ} (hcf : Continuous f) :
      Integrable (fun g => f (shift hv g * u)) (uniform E) :=
    (hcf.comp ((shift_cont hv).mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Real.norm_eq_abs,integral_sub (hi' hu) (hi' hw)]
  have huu : u.val*u.valᴴ=1 := u.property.2
  have hV : (u.valᴴ*V)ᴴ*(u.valᴴ*V) = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc u.val,
      huu,Matrix.one_mul,hv]
  have hC : (u.valᴴ*C*u.val).trace = 1 := by
    rw [trace_mul_comm,← Matrix.mul_assoc,huu,Matrix.one_mul,hc']
  have ha : (((1-t:ℝ):ℂ) • C).IsHermitian := by
    simp [IsHermitian,conjTranspose_smul,hc.isHermitian.eq]
  have he (g : GroupE E) : prob (shift hv g * u) = fun x =>
      (H * power m (((1-t:ℝ):ℂ) • (u.valᴴ*C*u.val)+
        (t:ℂ) • (u.valᴴ*V*state (random X g) (a*x+b)*(u.valᴴ*V)ᴴ))).trace.re := by
    funext x
    unfold prob test
    change (H * power m (((shift hv g).val*u.val)ᴴ * _ * ((shift hv g).val*u.val))).trace.re = _
    rw [conjTranspose_mul, Matrix.mul_assoc u.valᴴ,← Matrix.mul_assoc _ (shift hv g).val,
      Matrix.mul_assoc u.valᴴ,shift_action hv ha hz]
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_add,Matrix.add_mul,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
  simp_rw [he]
  exact inserted_contrast h h' hμ hν hmatch hl hr hm hx
    (hc.conjTranspose_mul_mul_same _) hC hV ht hH hH'

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
