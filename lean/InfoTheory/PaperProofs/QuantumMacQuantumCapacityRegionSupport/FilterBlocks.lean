import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.FilterAmplitude

/-! # Receiver and environment amplitudes for two binary references -/
noncomputable section
open Matrix Finset Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Spectral

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

def horizontal (A B : Matrix I J ℂ) : Matrix I (Fin 2 × J) ℂ :=
  Matrix.of fun i p => if p.1 = 0 then A i p.2 else B i p.2

def vertical (A B : Matrix I J ℂ) : Matrix (Fin 2 × I) J ℂ :=
  Matrix.of fun p j => if p.1 = 0 then A p.2 j else B p.2 j

omit [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype K] [DecidableEq K] in
lemma horizontal_mul_adj (A B : Matrix I J ℂ) (C D : Matrix K J ℂ) :
    horizontal A B * (horizontal C D)ᴴ = A*Cᴴ + B*Dᴴ := by
  ext i j
  simp [Matrix.mul_apply,horizontal,Fintype.sum_prod_type,Fin.sum_univ_two]

omit [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
lemma vertical_adj_mul (A B : Matrix I J ℂ) (C D : Matrix I K ℂ) :
    (vertical A B)ᴴ * vertical C D = Aᴴ*C + Bᴴ*D := by
  ext i j
  simp [Matrix.mul_apply,vertical,Fintype.sum_prod_type,Fin.sum_univ_two]

omit [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype K] [DecidableEq K] in
lemma mul_horizontal (A : Matrix I J ℂ) (B C : Matrix J K ℂ) :
    A * horizontal B C = horizontal (A*B) (A*C) := by
  ext i ⟨j,k⟩
  fin_cases j <;> simp [Matrix.mul_apply,horizontal]

omit [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype K] [DecidableEq K] in
lemma vertical_mul (A B : Matrix I J ℂ) (C : Matrix J K ℂ) :
    vertical A B * C = vertical (A*C) (B*C) := by
  ext ⟨i,j⟩ k
  fin_cases i <;> simp [Matrix.mul_apply,vertical]

omit [DecidableEq I] [DecidableEq J] in
lemma vertical_triple (A B C D E F : Matrix I J ℂ) :
    vertical A B * (vertical C D)ᴴ * vertical E F =
      vertical (A*Cᴴ*E + A*Dᴴ*F) (B*Cᴴ*E + B*Dᴴ*F) := by
  rw [Matrix.mul_assoc, vertical_adj_mul,vertical_mul]
  simp only [Matrix.mul_add,Matrix.mul_assoc]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma horizontal_sub (A B C D : Matrix I J ℂ) :
    horizontal A B - horizontal C D = horizontal (A-C) (B-D) := by
  ext i ⟨j,k⟩
  fin_cases j <;> simp [horizontal]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma vertical_sub (A B C D : Matrix I J ℂ) :
    vertical A B - vertical C D = vertical (A-C) (B-D) := by
  ext ⟨i,j⟩ k
  fin_cases i <;> simp [vertical]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma horizontal_smul (r : ℂ) (A B : Matrix I J ℂ) :
    r • horizontal A B = horizontal (r • A) (r • B) := by
  ext i ⟨j,k⟩
  fin_cases j <;> simp [horizontal]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma vertical_smul (r : ℂ) (A B : Matrix I J ℂ) :
    r • vertical A B = vertical (r • A) (r • B) := by
  ext ⟨i,j⟩ k
  fin_cases i <;> simp [vertical]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
@[simp] lemma horizontal_zero :
    horizontal (0 : Matrix I J ℂ) 0 = 0 := by ext; simp [horizontal]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
@[simp] lemma vertical_zero :
    vertical (0 : Matrix I J ℂ) 0 = 0 := by ext; simp [vertical]

omit [DecidableEq I] [DecidableEq J] in
lemma vertical_energy (A B : Matrix I J ℂ) :
    energy (vertical A B) = energy A + energy B := by
  unfold energy
  rw [Matrix.trace_mul_comm,vertical_adj_mul,Matrix.trace_add,
    Matrix.trace_mul_comm Aᴴ,Matrix.trace_mul_comm Bᴴ,Complex.add_re]

omit [DecidableEq I] [DecidableEq J] in
lemma horizontal_energy (A B : Matrix I J ℂ) :
    energy (horizontal A B) = energy A + energy B := by
  unfold energy
  rw [horizontal_mul_adj,Matrix.trace_add,Complex.add_re]

omit [DecidableEq I] [DecidableEq J] in
@[simp] lemma energy_zero : energy (0 : Matrix I J ℂ) = 0 := by simp [energy]

abbrev Sq (I : Type) := Matrix I I ℂ

def receiver (D X Y N : Sq I) := vertical (horizontal D Y) (horizontal X N)
def environment (D X Y N : Sq I) := horizontal (horizontal D X) (horizontal Y N)

structure Blocks (c : ℝ) (D X Y N J₀ H : Sq I) : Prop where
  dd : (c:ℂ)⁻¹ • (D * Dᴴ * D) = D
  dx : (c:ℂ)⁻¹ • (D * Dᴴ * X) = X
  dy : (c:ℂ)⁻¹ • (D * Dᴴ * Y) = Y
  xd : (c:ℂ)⁻¹ • (X * Dᴴ * D) = X
  dn : (c:ℂ)⁻¹ • (D * Dᴴ * N) = N - J₀
  xy : (c:ℂ)⁻¹ • (X * Dᴴ * Y) = N - J₀ + H
  orth : J₀ * Hᴴ = 0

variable {c : ℝ} {D X Y N J₀ H : Sq I}

lemma Blocks.receiver_tangent (h : Blocks c D X Y N J₀ H) :
    Tangent c (receiver D 0 0 0) (receiver 0 X Y 0) := by
  constructor <;>
    simp [receiver,residual,Matrix.sub_mul,vertical_triple,horizontal_mul_adj,
      mul_horizontal,horizontal_smul,vertical_smul,vertical_sub,h.dd,h.dy,h.xd]

lemma Blocks.environment_tangent (h : Blocks c D X Y N J₀ H) :
    Tangent c (environment D 0 0 0) (environment 0 X Y 0) := by
  constructor <;>
    simp [environment,residual,Matrix.sub_mul,Matrix.smul_mul,horizontal_mul_adj,
      mul_horizontal,horizontal_smul,h.dd,h.dx,h.dy]

lemma leading_eq (A B C : Matrix I J ℂ) (c : ℝ) :
    let T := C - (c:ℂ)⁻¹ • (B * Aᴴ * B)
    let S := T - (c:ℂ)⁻¹ • (A * Aᴴ * T)
    leading c A B C = S - (c:ℂ)⁻¹ • (S * Aᴴ * A) := by
  unfold leading residual
  dsimp only
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_one,
    Matrix.mul_smul,Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc]

lemma Blocks.receiver_leading (h : Blocks c D X Y N J₀ H) :
    leading c (receiver D 0 0 0) (receiver 0 X Y 0) (receiver 0 0 0 N) =
      receiver 0 0 0 (J₀-H) := by
  rw [leading_eq]
  simp [receiver,vertical_triple,horizontal_mul_adj,mul_horizontal,
    horizontal_smul,vertical_smul,horizontal_sub,vertical_sub,h.xy,sub_add_eq_sub_sub]

lemma Blocks.environment_leading (h : Blocks c D X Y N J₀ H) :
    leading c (environment D 0 0 0) (environment 0 X Y 0) (environment 0 0 0 N) =
      environment 0 0 0 J₀ := by
  rw [leading_eq]
  simp [environment,horizontal_mul_adj,mul_horizontal,horizontal_smul,horizontal_sub,h.dn]

theorem Blocks.energy_difference (h : Blocks c D X Y N J₀ H) :
    energy (leading c (receiver D 0 0 0) (receiver 0 X Y 0) (receiver 0 0 0 N)) -
    energy (leading c (environment D 0 0 0) (environment 0 X Y 0) (environment 0 0 0 N)) =
      energy H := by
  rw [h.receiver_leading,h.environment_leading]
  simp only [receiver,environment,vertical_energy,horizontal_energy,energy_zero,zero_add,add_zero]
  have ho : H * J₀ᴴ = 0 := by simpa using congrArg Matrix.conjTranspose h.orth
  simp only [energy,Matrix.conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,h.orth,ho,sub_zero,
    zero_sub,sub_neg_eq_add,Matrix.trace_add,Complex.add_re]
  ring

def amplitude (D X N : Matrix I J ℂ) (t : ℝ) :=
  (1-t^2) • D + (t*Real.sqrt (1-t^2)) • X + (t^2) • N

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma amplitude_expansion (D X N : Matrix I J ℂ) :
    Expansion (fun t => if |t| ≤ 1 then amplitude D X N t else
      D + t • X + (t^2) • (N-D) + (t^3) • ((-(1+Real.sqrt (1-t^2))⁻¹) • X)) D X (N-D) := by
  refine ⟨fun t => (-(1+Real.sqrt (1-t^2))⁻¹) • X, by
    have hh : Continuous (fun t : ℝ => (1 + Real.sqrt (1-t^2))⁻¹) :=
      (show Continuous (fun t : ℝ => 1 + Real.sqrt (1-t^2)) from
        continuous_const.add (Real.continuous_sqrt.comp
          (continuous_const.sub (continuous_id.pow 2)))).inv₀ (fun t => by
        exact (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne')
    exact hh.neg.smul (continuous_const (y := X)),?_⟩
  intro t
  dsimp only
  split
  · rename_i ht
    have hm : 0 ≤ 1-t^2 := by nlinarith [sq_abs t,abs_nonneg t]
    have hs : t*Real.sqrt (1-t^2) = t + t^3 * (-(1+Real.sqrt (1-t^2))⁻¹) := by
      field_simp
      nlinarith [congrArg (t * ·) (Real.sq_sqrt hm)]
    unfold amplitude
    rw [hs,add_smul,mul_smul,smul_sub,sub_smul,one_smul]
    abel
  · rfl

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Spectral
