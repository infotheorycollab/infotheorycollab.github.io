import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.InputLaw
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Truncation

/-! Shifted inverse QFT as a tensor isometry on the active input grid. -/
noncomputable section
open Matrix Real Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker ComplexConjugate Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
open Window
variable {L q M N : ℕ} {I : Type} [Fintype I] [DecidableEq I]

lemma z_add (x y : ℝ) : z (x+y)=z x*z y := by
  simp [z,mul_add,Complex.exp_add]

def kernel (φ : ℝ) (j : Fin N) (k : Fin M) : ℂ :=
  conj (Grover.wave N j k)*z φ^k.val/√N

lemma orthogonal_kernel (hn : 0<N) (hm : M ≤ N) (φ : ℝ) (a b : Fin M) :
    ∑ j : Fin N, star (kernel φ j a) * kernel φ j b = if a=b then 1 else 0 := by
  have hN : (↑(√(N:ℝ)):ℂ)*↑(√(N:ℝ))=N := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)];simp
  have he (j : Fin N) : star (kernel φ j a)*kernel φ j b =
      (Grover.wave N j a * conj (Grover.wave N j b)) *
        (conj (z φ)^a.val*z φ^b.val)/N := by
    simp only [kernel,Complex.star_def,map_div₀,map_mul,map_pow,starRingEnd_self_apply,
      Complex.conj_ofReal,div_mul_div_comm,hN]
    ring
  simp_rw [he]
  rw [← Finset.sum_div,← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun j => Grover.wave N j a * conj (Grover.wave N j b)),
    Grover.fourier hn (a.isLt.trans_le hm) (b.isLt.trans_le hm)]
  by_cases h : a=b
  · subst b
    rw [← mul_pow,mul_comm (conj _),Grover.norm]
    simp [hn.ne']
  simp [h,show a.val ≠ b.val from fun he => h (Fin.ext he)]

def qft (φ : I → ℝ) : Matrix (I → Fin N) (I → Fin M) ℂ :=
  Matrix.of fun j k => ∏ i, kernel (φ i) (j i) (k i)

lemma qft_iso (hn : 0<N) (hm : M ≤ N) (φ : I → ℝ) :
    (qft (M:=M) (N:=N) φ)ᴴ*qft (M:=M) (N:=N) φ = 1 := by
  ext a b
  simp only [Matrix.mul_apply,conjTranspose_apply,qft,of_apply,star_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (j : Fin N) => star (kernel (φ i) j (a i))*kernel (φ i) j (b i))]
  simp_rw [orthogonal_kernel hn hm]
  by_cases h : a=b
  · subst b; simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [Matrix.one_apply,if_neg h]
  exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)

def component (φ α : ℝ) (j : Fin N) (k : Fin (size L q)) :=
  kernel φ j k * (z α^k.val * amplitude L q k)

lemma component_law (hl : 1≤L) (hq : 1≤q) (φ α : ℝ) (j : Fin N) :
    ‖∑ k : Fin (size L q), component φ α j k‖^2 =
      Grover.prob N (size L q) (boxes L q) φ α j := by
  let θ := Grover.grid N j - α - φ
  have hz : z (-θ)=conj (z (Grover.grid N j))*z φ*z α := by
    rw [← Grover.z_neg,← z_add,← z_add]
    unfold θ;congr 1;ring
  have he (k : Fin (size L q)) : component φ α j k =
      (boxes L q k:ℂ)*z (-θ)^k.val/√N/√(energy (size L q) (boxes L q)) := by
    rw [hz]
    simp only [component,kernel,Grover.wave,map_pow,amplitude,Complex.ofReal_div,mul_pow]
    ring
  simp_rw [he]
  rw [← Finset.sum_div,← Finset.sum_div,
    Fin.sum_univ_eq_sum_range (fun k => (boxes L q k:ℂ)*z (-θ)^k),
    norm_div,norm_div,div_pow,div_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_of_nonneg (sqrt_nonneg _),
    sq_sqrt (by positivity),sq_sqrt (energy_pos hl hq).le]
  exact congrArg (fun t => t / (N:ℝ)/energy (size L q) (boxes L q))
    (even_weight (size L q) (boxes L q) θ)

theorem product_qft (hl : 1≤L) (hq : 1≤q) (φ α : I → ℝ) (j : I → Fin N) :
    ‖∑ k : I → Fin (size L q), qft φ j k *
      ((∏ i, z (α i)^(k i).val) * productKet L q k)‖^2 =
      ∏ i, Grover.prob N (size L q) (boxes L q) (φ i) (α i) (j i) := by
  simp only [qft,of_apply,productKet,← Finset.prod_mul_distrib]
  change ‖∑ k : I → Fin (size L q), ∏ i, component (φ i) (α i) (j i) (k i)‖^2 = _
  rw [← Fintype.prod_sum (fun i (k : Fin (size L q)) => component (φ i) (α i) (j i) k)]
  rw [norm_prod,← Finset.prod_pow]
  exact prod_congr rfl fun i _ => component_law hl hq _ _ _

def shift (M : ℕ) (g : I → ℝ) := ∑ i, ((1-M:ℝ)/4)*g i

theorem gradient {d : ℕ} (B : I → Mat d) (ρ : Mat d) {r : ℝ} (hr : 0 < r)
    (k : I → Fin M) :
    z ((M/4:ℝ)*r*(((∑ i, abscissa (k i) • B i)*ρ).trace.re/r)) =
      z (shift M (fun i => (B i*ρ).trace.re)) *
      ∏ i, z ((B i*ρ).trace.re/2)^(k i).val := by
  have hz (x : ℝ) (a : ℕ) : z x ^ a = z (a*x) := by
    rw [z,← Complex.exp_nat_mul,z];push_cast;congr 1;ring
  have hp (x : I → ℝ) : ∏ i, z (x i) = z (∑ i, x i) := by
    simp [z,Complex.exp_sum,Finset.mul_sum]
  simp_rw [hz]
  rw [hp,← z_add,shift,← Finset.sum_add_distrib]
  simp only [Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum,
    Complex.smul_re,smul_eq_mul]
  congr 1
  rw [← mul_div_assoc,mul_right_comm,mul_div_cancel_right₀ _ hr.ne',Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have hM : (M:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt (k i).isLt))
  unfold abscissa
  field_simp
  ring
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
