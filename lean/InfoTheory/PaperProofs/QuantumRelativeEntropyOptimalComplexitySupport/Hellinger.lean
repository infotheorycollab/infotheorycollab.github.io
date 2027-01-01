import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.MatrixStability
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-! Lemma 3. We use the real Hilbert–Schmidt pairing on complex matrices.
The operator is written with two arguments so we can compare the mixed
Sylvester equation to a symmetric Lyapunov equation. -/
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder
open InfoTheory Real InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity

variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ

def hs (X Y : M) := (Xᴴ * Y).trace.re
def frob (X : M) := Real.sqrt (hs X X)
def syl (A B : M) : M →ₗ[ℂ] M where
  toFun X := A * X + X * B
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := by simp [smul_add]

def lyapInv (P : M) : M → M := Function.invFun (syl P P)

lemma hs_comm (X Y : M) : hs X Y = hs Y X := by
  have h := congrArg Complex.re (Matrix.trace_conjTranspose (Xᴴ * Y))
  simpa [hs, Complex.star_def] using h.symm

lemma hs_add (X Y Z : M) : hs X (Y + Z) = hs X Y + hs X Z := by
  simp [hs, Matrix.mul_add, Matrix.trace_add]

lemma hs_sub (X Y Z : M) : hs X (Y - Z) = hs X Y - hs X Z := by
  simp [hs, Matrix.mul_sub, Matrix.trace_sub]

lemma hs_sub_left (X Y Z : M) : hs (X - Y) Z = hs X Z - hs Y Z := by
  rw [hs_comm, hs_sub, hs_comm Z X, hs_comm Z Y]

lemma hs_add_left (X Y Z : M) : hs (X + Y) Z = hs X Z + hs Y Z := by
  rw [hs_comm, hs_add, hs_comm Z X, hs_comm Z Y]

lemma hs_nonneg (X : M) : 0 ≤ hs X X :=
  (posSemidef_trace_nonneg (Matrix.posSemidef_conjTranspose_mul_self X)).1

lemma hs_zero {X : M} (h : hs X X = 0) : X = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  exact Complex.ext h (posSemidef_trace_nonneg (Matrix.posSemidef_conjTranspose_mul_self X)).2

lemma syl_symm {A B : M} (ha : A.IsHermitian) (hb : B.IsHermitian) (X Y : M) :
    hs X (syl A B Y) = hs (syl A B X) Y := by
  change hs X (A * Y + Y * B) = hs (A * X + X * B) Y
  simp only [hs, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, ha.eq, hb.eq,
    Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Xᴴ Y B, Matrix.trace_mul_comm (Xᴴ * Y) B]

lemma hs_left_nonneg {A : M} (hA : A.PosSemidef) (X : M) :
    0 ≤ hs X (A * X) := by
  unfold hs
  rw [← Matrix.mul_assoc]
  exact (posSemidef_trace_nonneg (hA.conjTranspose_mul_mul_same X)).1

lemma hs_right_nonneg {B : M} (hB : B.PosSemidef) (X : M) :
    0 ≤ hs X (X * B) := by
  unfold hs
  rw [← Matrix.mul_assoc]
  exact (posSemidef_mul_trace_nonneg (Matrix.posSemidef_conjTranspose_mul_self X) hB).1

lemma syl_nonneg {A B : M} (hA : A.PosSemidef) (hB : B.PosSemidef) (X : M) :
    0 ≤ hs X (syl A B X) := by
  change 0 ≤ hs X (A * X + X * B)
  rw [hs_add]
  exact add_nonneg (hs_left_nonneg hA X) (hs_right_nonneg hB X)

lemma sqrt_psd (A : M) : (CFC.sqrt A).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)

lemma sqrt_pd {A : M} (hA : A.PosDef) : (CFC.sqrt A).PosDef :=
  (sqrt_psd A).posDef_iff_isUnit.mpr ((CFC.isUnit_sqrt_iff A hA.posSemidef.nonneg).mpr hA.isUnit)

lemma syl_surjective {A B : M} (hA : A.PosSemidef) (hB : B.PosDef) :
    Function.Surjective (syl A B) := by
  have hz (X : M) (hX : syl A B X = 0) : X = 0 := by
    have he : hs X (A * X + X * B) = 0 := by
      change hs X (syl A B X) = _
      rw [hX]; simp [hs]
    rw [hs_add] at he
    have hR : hs X (X * B) = 0 :=
      le_antisymm (by linarith only [he,hs_left_nonneg hA X])
        (hs_right_nonneg hB.posSemidef X)
    have hsq : hs (X * CFC.sqrt B) (X * CFC.sqrt B) = 0 := by
      unfold hs
      rw [Matrix.conjTranspose_mul, (sqrt_psd B).isHermitian.eq, Matrix.mul_assoc,
        Matrix.trace_mul_comm (CFC.sqrt B), Matrix.mul_assoc, Matrix.mul_assoc,
        CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
      exact hR
    exact (sqrt_pd hB).isUnit.mul_right_cancel (by rw [hs_zero hsq, zero_mul])
  apply LinearMap.surjective_of_injective
  intro X Y he
  exact sub_eq_zero.mp (hz _ (by rw [map_sub, he, sub_self]))

lemma lyap_solve {P : M} (hP : P.PosDef) (E : M) : syl P P (lyapInv P E) = E :=
  Function.rightInverse_invFun (syl_surjective hP.posSemidef hP) E

lemma syl_mono {A B P Q : M} (ha : A ≤ P) (hb : B ≤ Q) (X : M) :
    hs X (syl A B X) ≤ hs X (syl P Q X) := by
  have h1 := hs_left_nonneg (Matrix.le_iff.mp ha) X
  have h2 := hs_right_nonneg (Matrix.le_iff.mp hb) X
  rw [Matrix.sub_mul, hs_sub] at h1
  rw [Matrix.mul_sub, hs_sub] at h2
  change hs X (A*X + X*B) ≤ hs X (P*X + X*Q)
  rw [hs_add,hs_add]
  exact add_le_add (sub_nonneg.mp h1) (sub_nonneg.mp h2)

/-- Completing the square in the Lyapunov quadratic form. -/
lemma lyap_variational {P : M} (hP : P.PosDef) (X Z : M) :
    2 * hs Z (syl P P X) ≤ hs Z (syl P P Z) + hs (syl P P X) X := by
  have he := syl_nonneg hP.posSemidef hP.posSemidef (Z - X)
  rw [map_sub, hs_sub, hs_sub_left, hs_sub_left, syl_symm hP.isHermitian hP.isHermitian X Z,
    hs_comm (syl P P X) Z, hs_comm X (syl P P X)] at he
  linarith

theorem lyapunov_mono {P Q : M} (hP : P.PosDef) (h : P ≤ Q) (E : M) :
    hs E (lyapInv Q E) ≤ hs E (lyapInv P E) := by
  have hQ : Q.PosDef := by
    simpa using hP.add_posSemidef (Matrix.le_iff.mp h)
  have hm := syl_mono h h (lyapInv Q E)
  have hv := lyap_variational hP (lyapInv P E) (lyapInv Q E)
  rw [lyap_solve hQ, hs_comm _ E] at hm
  rw [lyap_solve hP, hs_comm _ E] at hv
  linarith

lemma syl_square_bound {A B : M} (hA : A.PosSemidef) (hB : B.PosSemidef) (Z : M) :
    hs Z (syl A B Z) ≤ hs (syl (CFC.sqrt A) (CFC.sqrt B) Z)
      (syl (CFC.sqrt A) (CFC.sqrt B) Z) := by
  let X := CFC.sqrt A
  let Y := CFC.sqrt B
  have hX : X.IsHermitian := (sqrt_psd A).isHermitian
  have hY : Y.IsHermitian := (sqrt_psd B).isHermitian
  have hXX : X * X = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hYY : Y * Y = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  rw [← syl_symm hX hY]
  change hs Z (A * Z + Z * B) ≤ hs Z (X * (X * Z + Z * Y) + (X * Z + Z * Y) * Y)
  have hpos : 0 ≤ hs Z (X * Z * Y) := by
    unfold hs
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact (posSemidef_mul_trace_nonneg ((sqrt_psd A).conjTranspose_mul_mul_same Z)
      (sqrt_psd B)).1
  rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc X X, hXX, Matrix.mul_assoc Z Y,
    hYY, ← Matrix.mul_assoc X Z, hs_add, hs_add, hs_add, hs_add]
  linarith

theorem sqrt_sylvester_bound {A B : M} (hA : A.PosSemidef) (hB : B.PosDef)
    (h : B ≤ A + A) :
    frob (CFC.sqrt A - CFC.sqrt B) ≤ √(2 * hs (A - B) (lyapInv B (A - B))) := by
  let X := CFC.sqrt A
  let Y := CFC.sqrt B
  have hX : X.PosSemidef := sqrt_psd _
  have hY : Y.PosDef := sqrt_pd hB
  obtain ⟨Z,hZ⟩ := syl_surjective hX hY (X - Y)
  have hS : syl X Y (X - Y) = A - B := by
    change X * (X-Y) + (X-Y) * Y = A - B
    rw [mul_sub, sub_mul, show X * X = A from CFC.sqrt_mul_sqrt_self A hA.nonneg,
      show Y * Y = B from CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]; abel
  have hE : hs Z (A - B) = hs (X - Y) (X - Y) := by
    rw [← hS, syl_symm hX.isHermitian hY.isHermitian, hZ]
  have hm := syl_mono (B:=B) h (le_add_of_nonneg_right hB.posSemidef.nonneg) Z
  have hsum : syl (A + A) (B + B) Z = syl A B Z + syl A B Z := by
    change (A+A)*Z + Z*(B+B) = A*Z + Z*B + (A*Z + Z*B)
    rw [add_mul,mul_add]; abel
  rw [hsum, hs_add] at hm
  have hsq := syl_square_bound hA hB.posSemidef Z
  change hs Z (syl A B Z) ≤ hs (syl X Y Z) (syl X Y Z) at hsq
  rw [hZ] at hsq
  let W := lyapInv B (A-B)
  have hv := lyap_variational hB (W + W) Z
  rw [map_add, show syl B B W = A-B from lyap_solve hB _, hs_add, hE,
    hs_add_left, hs_add] at hv
  apply sqrt_le_sqrt
  change hs (X-Y) (X-Y) ≤ 2 * hs (A-B) W
  linarith

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
end

/-! Lemma 3(2), including the positive-part operation and normalization. -/
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open InfoTheory Real InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ

lemma hs_bound (A B : M) : hs A B ≤ frob A * frob B := by
  have he := weighted_overlap A B (Matrix.PosSemidef.one :
      (1 : M).PosSemidef)
  simp only [Matrix.one_mul] at he
  rw [Matrix.trace_mul_comm B Aᴴ, Matrix.trace_mul_comm A Aᴴ,
    Matrix.trace_mul_comm B Bᴴ] at he
  exact (Complex.re_le_norm _).trans he

lemma frob_sq (A : M) : frob A ^ 2 = hs A A :=
  Real.sq_sqrt (hs_nonneg A)

lemma frob_nn (A : M) : 0 ≤ frob A := Real.sqrt_nonneg _

lemma frob_triangle (A B C : M) : frob (A - C) ≤ frob (A - B) + frob (B - C) := by
  let X := A-B
  let Y := B-C
  rw [show A - C = X + Y by unfold X Y; abel]
  apply le_of_sq_le_sq _ (add_nonneg (frob_nn X) (frob_nn Y))
  rw [frob_sq, hs_add_left, hs_add, hs_add, hs_comm Y X]
  nlinarith only [frob_sq X, frob_sq Y, hs_bound X Y]

lemma sqrt_hs {A : M} (hA : A.PosSemidef) :
    hs (CFC.sqrt A) (CFC.sqrt A) = A.trace.re := by
  rw [hs, (sqrt_psd A).isHermitian.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]

lemma sqrt_shift {A B : M} (hA : A.PosSemidef) (h : A ≤ B)
    {a : ℝ} (ht : B.trace.re - A.trace.re ≤ a) :
    frob (CFC.sqrt A - CFC.sqrt B) ≤ √a ∧ frob (CFC.sqrt B - CFC.sqrt A) ≤ √a := by
  have hB : B.PosSemidef := (Matrix.nonneg_iff_posSemidef.mp (hA.nonneg.trans h))
  have hm := CFC.sqrt_le_sqrt _ _ h
  have hn := (posSemidef_mul_trace_nonneg (sqrt_psd A) (Matrix.le_iff.mp hm)).1
  have ha : 0 ≤ hs (CFC.sqrt A) (CFC.sqrt B - CFC.sqrt A) := by
    rw [hs, (sqrt_psd A).isHermitian.eq]
    exact hn
  rw [hs_sub, sqrt_hs hA] at ha
  constructor <;> apply sqrt_le_sqrt <;>
    rw [hs_sub_left, hs_sub, hs_sub, hs_comm (CFC.sqrt B) (CFC.sqrt A), sqrt_hs hA,
      sqrt_hs hB] <;> linarith

/-- If a scalar shift is positive, it dominates the original positive
part. Multiplication below is only between commuting positive matrices. -/
lemma shifted_dominates {H : M} {a : ℝ} (ha : 0 < a)
    (h : (H + (a : ℂ) • (1 : M)).PosSemidef) : H⁺ ≤ H + (a : ℂ) • (1 : M) := by
  let Iₐ : M := (a : ℂ) • (1 : M)
  have hI : Iₐ.PosSemidef := Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr ha.le)
  have hh : H.IsHermitian := by
    simpa [Iₐ] using h.isHermitian.sub hI.isHermitian
  have hdec := CFC.posPart_sub_negPart H (show IsSelfAdjoint H from hh)
  have h₁ : H⁻ * H = -(H⁻ * H⁻) := by
    conv_lhs => rhs; rw [← hdec]
    rw [mul_sub, CFC.negPart_mul_posPart, zero_sub]
  have h₂ : H * H⁻ = -(H⁻ * H⁻) := by
    conv_lhs => lhs; rw [← hdec]
    rw [sub_mul, CFC.posPart_mul_negPart, zero_sub]
  have hc : Commute H⁻ (H + Iₐ) := by
    rw [Commute, SemiconjBy, mul_add, add_mul, h₁, h₂]
    simp [Iₐ]
  have hp := hc.mul_nonneg (CFC.negPart_nonneg H) h.nonneg
  have hN := (Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg H))
  have hd := (hI.isHermitian.sub hN.isHermitian)
  have hs : 0 ≤ (Iₐ - H⁻) * (Iₐ - H⁻) := by
    simpa only [hd.eq] using (Matrix.posSemidef_conjTranspose_mul_self (Iₐ - H⁻)).nonneg
  have he : (Iₐ - H⁻) * (Iₐ - H⁻) + H⁻ * (H + Iₐ) = (a : ℂ) • (Iₐ - H⁻) := by
    rw [mul_add H⁻ H, h₁, sub_mul, mul_sub, mul_sub]
    simp only [Iₐ, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_sub, smul_smul]
    abel
  have hsum := add_nonneg hs hp
  rw [he] at hsum
  have hz := (Matrix.nonneg_iff_posSemidef.mp hsum).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr ha.le))
  rw [Complex.ofReal_inv, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne')] at hz
  rw [Matrix.le_iff, show H + (a : ℂ) • (1 : M) - H⁺ = Iₐ - H⁻ by
    change H + Iₐ - H⁺ = _
    nth_rw 1 [← hdec]; abel]
  exact hz

lemma scalar_trace (A : M) (a : ℝ) :
    (A + (a : ℂ) • (1 : M)).trace.re - A.trace.re = (d : ℝ) * a := by
  simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, mul_comm]

def xi (ρ : DensityMatrix d) (E : M) (α : ℝ) :=
  2 * √((d : ℝ) * α) + √(2 * hs E (lyapInv (ρ.mat + (α : ℂ) • (1 : M)) E))

theorem hellinger (ρ : DensityMatrix d) {E : M} {α : ℝ} (ha : 0 < α)
    (h : ρ.mat + (α : ℂ) • (1 : M) ≤
      (ρ.mat + E + (α : ℂ) • (1 : M)) + (ρ.mat + E + (α : ℂ) • (1 : M))) :
    frob (CFC.sqrt ((ρ.mat + E)⁺) - CFC.sqrt ρ.mat) ≤ xi ρ E α := by
  let H := ρ.mat + E
  let B := ρ.mat + (α : ℂ) • (1 : M)
  let A := H + (α : ℂ) • (1 : M)
  have hI := (Matrix.PosDef.one : (1 : M).PosDef).smul (Complex.zero_lt_real.mpr ha)
  have hB : B.PosDef := Matrix.PosDef.posSemidef_add ρ.posSemidef hI
  have hAA : (A + A).PosSemidef := (Matrix.nonneg_iff_posSemidef.mp (hB.posSemidef.nonneg.trans h))
  have hA : A.PosSemidef := by
    have hh := hAA.smul (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1/2))
    convert hh using 1
    ext i j
    simp [Matrix.smul_apply]; ring
  have he : A - B = E := by unfold A B H; abel
  have hcen := sqrt_sylvester_bound hA hB h
  rw [he] at hcen
  have hl := shifted_dominates ha hA
  have hH : H.IsHermitian := by simpa [A] using hA.isHermitian.sub hI.isHermitian
  have ht := (posSemidef_trace_nonneg (Matrix.le_iff.mp
    (CFC.le_posPart (show IsSelfAdjoint H from hH)))).1
  rw [Matrix.trace_sub,Complex.sub_re] at ht
  have ht' : A.trace.re - (H⁺).trace.re ≤ (d : ℝ) * α := by
    unfold A; linarith only [ht, scalar_trace H α]
  have hleft := (sqrt_shift (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg H)) hl ht').1
  have hr := (sqrt_shift ρ.posSemidef
    (le_add_of_nonneg_right hI.posSemidef.nonneg) (scalar_trace ρ.mat α).le).2
  apply (frob_triangle _ (CFC.sqrt A) _).trans
  have ht₂ := frob_triangle (CFC.sqrt A) (CFC.sqrt B) (CFC.sqrt ρ.mat)
  change frob (CFC.sqrt (H⁺) - CFC.sqrt A) + frob (CFC.sqrt A - CFC.sqrt ρ.mat) ≤
    2 * √((d : ℝ) * α) + √(2 * hs E (lyapInv B E))
  change frob (CFC.sqrt B - CFC.sqrt ρ.mat) ≤ _ at hr
  linarith only [ht₂, hleft, hcen, hr]

theorem radial_projection (ρ : DensityMatrix d) {A : M} (hA : A.PosSemidef)
    {x : ℝ} (hx : frob (CFC.sqrt A - CFC.sqrt ρ.mat) ≤ x) (hx' : x ≤ 1/2) :
    ∃ σ : DensityMatrix d, σ.mat = A.trace⁻¹ • A ∧ 1 - rootFidelity σ ρ ≤ 2 * x^2 := by
  let X := CFC.sqrt A
  let Y := CFC.sqrt ρ.mat
  let t := frob X
  have h₁ : frob Y = 1 := by
    simp [frob, Y, sqrt_hs ρ.posSemidef, ρ.trace_one]
  have h₂ := hs_bound X Y
  rw [h₁,mul_one] at h₂
  have hsq := pow_le_pow_left₀ (frob_nn _) hx 2
  change frob (X - Y) ^ 2 ≤ _ at hsq
  rw [frob_sq, hs_sub_left, hs_sub, hs_sub, ← frob_sq X, ← frob_sq Y,
    h₁, hs_comm Y X] at hsq
  have hx₀ := (frob_nn _).trans hx
  have ht : 1/2 ≤ t := by
    change 1/2 ≤ frob X
    nlinarith only [hsq, hx₀, hx', h₂]
  have ht₀ : 0 < t := by linarith
  have htr : A.trace = (t : ℂ)^2 := by
    apply Complex.ext
    · rw [← Complex.ofReal_pow, Complex.ofReal_re]
      exact ((frob_sq X).trans (sqrt_hs hA)).symm
    · rw [← Complex.ofReal_pow, Complex.ofReal_im]
      exact (posSemidef_trace_nonneg hA).2
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀.ne'
  let σ : DensityMatrix d := ⟨A.trace⁻¹ • A, by
      rw [htr, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
      exact hA.smul (Complex.zero_le_real.mpr (by positivity)),
    by rw [Matrix.trace_smul, smul_eq_mul, htr, inv_mul_cancel₀ (pow_ne_zero _ htC)]⟩
  refine ⟨σ,rfl,?_⟩
  have he : (t : ℂ) • CFC.sqrt σ.mat = X := by
    symm
    apply CFC.sqrt_unique
    · rw [Matrix.smul_mul, Matrix.mul_smul,
        CFC.sqrt_mul_sqrt_self σ.mat σ.posSemidef.nonneg, smul_smul, ← sq]
      change (t : ℂ)^2 • (A.trace⁻¹ • A) = _
      rw [htr, smul_inv_smul₀ (pow_ne_zero _ htC)]
    · exact ((sqrt_psd σ.mat).smul (Complex.zero_le_real.mpr ht₀.le)).nonneg
  have hz : hs X Y ≤ t * rootFidelity σ ρ := by
    unfold hs
    rw [← he, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (sqrt_psd σ.mat).isHermitian.eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
      (abs_trace_le_traceNorm _)) ht₀.le
  change t ^ 2 - hs X Y - (hs X Y - 1 ^ 2) ≤ x ^ 2 at hsq
  have hn := sub_nonneg.mpr (rootFidelity_le_one σ ρ)
  nlinarith only [hsq, hz, sq_nonneg (t-1), mul_nonneg (sub_nonneg.mpr ht) hn,
    sq_nonneg x]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
