import InfoTheory.Known.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Lean.Util.CollectAxioms

/-! Binary list-decoding capacity in bits. The series proof specializes the
logarithm argument from RllConstrainedHighNoiseCapacitySupport.DeficitSeries
to the open interval, without the endpoint continuation. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set

def h (t : ℝ) := binEntropy t / log 2
def c (t : ℝ) := 1 - h t

lemma h_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : h t = binaryEntropy t :=
  (Known.binaryEntropy_eq_binEntropy ht.1 ht.2).symm

lemma ln2 : 0 < log 2 := log_pos (by norm_num)

lemma h_cont : Continuous h := by unfold h; fun_prop
lemma c_cont : Continuous c := continuous_const.sub h_cont

@[simp] lemma h_zero : h 0 = 0 := by simp [h]
@[simp] lemma h_half : h (1/2) = 1 := by simp [h,one_div,ln2.ne']
@[simp] lemma c_zero : c 0 = 1 := by simp [c]
@[simp] lemma c_half : c (1/2) = 0 := by rw [c,h_half,sub_self]

theorem h_strict : StrictMonoOn h (Icc 0 (1/2)) := by
  intro x hx y hy hxy
  rw [one_div] at hx hy
  exact div_lt_div_of_pos_right (binEntropy_strictMonoOn hx hy hxy) ln2

theorem c_strict : StrictAntiOn c (Icc 0 (1/2)) :=
  fun _ hx _ hy hxy => sub_lt_sub_left (h_strict hx hy hxy) 1

/-- Lemma 1(ii). The two supporting logarithm inequalities suffice. -/
theorem near_zero {t : ℝ} (ht : t ∈ Ioc (0:ℝ) (1/2)) :
    t / log 2 * (log (1/t) + 1/2) ≤ h t ∧ h t ≤ t / log 2 * (log (1/t) + 1) := by
  have ht' : 0 < 1-t := by linarith [ht.2]
  have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ht') ht'.le
  have h₂ := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos ht') ht'.le
  have h₃ : (1-t)*(1-t)⁻¹ = 1 := mul_inv_cancel₀ ht'.ne'
  unfold h binEntropy
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_div t,log_inv,log_inv]
  constructor <;> apply div_le_div_of_nonneg_right _ ln2.le <;>
    nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)]

/-- Index n corresponds to the paper's k = n+1. -/
def evenTerm (x : ℝ) (n : ℕ) := x^(2*n+2) / ((2*(n:ℝ)+2)*(2*n+1))

theorem even_series {x : ℝ} (hx : |x| < 1) :
    HasSum (evenTerm x) (log 2 - binEntropy ((1-x)/2)) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  have h₁ := (Real.hasSum_log_sub_log_of_abs_lt_one hx).mul_left (x/2)
  have h₂ := (Real.hasSum_pow_div_log_of_abs_lt_one
    (show |x^2| < 1 by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith)).mul_left (1/2)
  convert h₁.sub h₂ using 1
  · funext n
    unfold evenTerm
    rw [← pow_mul,show 2*(n+1) = 2*n+2 by omega,pow_succ x (2*n+1)]
    field_simp
    ring
  rw [show 1-x^2 = (1+x)*(1-x) by ring,
    Real.log_mul (by linarith : 1+x ≠ 0) (by linarith : 1-x ≠ 0)]
  unfold Real.binEntropy
  rw [show 1-(1-x)/2 = (1+x)/2 by ring,Real.log_inv,Real.log_inv,
    Real.log_div (by linarith : 1-x ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    Real.log_div (by linarith : 1+x ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  ring

theorem even_sandwich {x : ℝ} (hx : |x| < 1) :
    x^2 / 2 ≤ log 2 - binEntropy ((1-x)/2) ∧
    log 2 - binEntropy ((1-x)/2) ≤ x^2/2 * (1-x^2)⁻¹ := by
  have hs := even_series hx
  have ht : x^2 < 1 := by nlinarith [abs_nonneg x,sq_abs x]
  constructor
  · have h₀ (n : ℕ) : 0 ≤ evenTerm x n := by
      rw [evenTerm,show 2*n+2 = 2*(n+1) by omega,pow_mul]
      positivity
    simpa [evenTerm] using sum_le_hasSum ({0} : Finset ℕ) (fun n _ => h₀ n) hs
  · refine hasSum_le (fun n => ?_) hs
      ((hasSum_geometric_of_lt_one (sq_nonneg x) ht).mul_left (x^2/2))
    rw [evenTerm,← pow_mul,div_mul_eq_mul_div,mul_comm (x^2),← pow_add]
    exact div_le_div_of_nonneg_left
      (by rw [show 2*n+2 = 2*(n+1) by omega,pow_mul]; positivity)
      (by norm_num) (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])

/-- Lemma 1(i), including the convergent series. -/
theorem near_half {d : ℝ} (hd : d ∈ Ico (0:ℝ) (1/2)) :
    c (1/2-d) = (1/log 2) * ∑' n, evenTerm (2*d) n ∧
    2*d^2/log 2 ≤ c (1/2-d) ∧ c (1/2-d) ≤ 2*d^2/(log 2*(1-4*d^2)) := by
  have hx : |2*d| < 1 := abs_lt.mpr ⟨by linarith [hd.1],by linarith [hd.2]⟩
  have he : c (1/2-d) = (log 2-binEntropy ((1-2*d)/2))/log 2 := by
    rw [show (1-2*d)/2 = 1/2-d by ring,sub_div,div_self ln2.ne']
    rfl
  rw [he,(even_series hx).tsum_eq]
  have hs := even_sandwich hx
  refine ⟨by ring,div_le_div_of_nonneg_right (by linarith [hs.1]) ln2.le,?_⟩
  refine (div_le_div_of_nonneg_right hs.2 ln2.le).trans_eq ?_
  rw [show 1-(2*d)^2 = 1-4*d^2 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

open Lean in
run_cmd do
  for n in #[``h, ``c, ``h_eq, ``ln2, ``h_cont, ``c_cont, ``h_zero, ``h_half, ``c_zero,
      ``c_half, ``h_strict, ``c_strict, ``near_zero, ``evenTerm, ``even_series, ``even_sandwich,
      ``near_half] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
