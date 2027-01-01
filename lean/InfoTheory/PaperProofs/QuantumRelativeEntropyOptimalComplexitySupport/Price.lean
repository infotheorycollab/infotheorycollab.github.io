import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Geometric
/-! Geometric overhead and stopping resolution, independent of measurement outcomes. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Geometric
variable {r i n b : ℕ} {η δ : ℝ}

def resolution (r i : ℕ) := (400*(r:ℝ)*2^i)⁻¹
def price (r i : ℕ) := 40000*r*2^i
def repetitions (b n : ℕ) := b+9*n
def times (r b i n : ℕ) := 4*r^2*(2*repetitions b n+1)*price r i
def bill (r b i : ℕ) : ℕ → ℕ
  | 0 => times r b i 0
  | n+1 => times r b i (n+1)+bill r b (i+1) n

lemma bill_bound (r b i n : ℕ) :
    bill r b i n + 160000*r^3*2^i*(2*b+18*n+37) =
      160000*r^3*2^(i+n)*(4*b+38) := by
  induction n generalizing i with
  | zero => simp [bill,times,price,repetitions];ring
  | succ n ih =>
    rw [bill,show i+n.succ=i+1+n by omega,← ih]
    unfold times price repetitions
    rw [pow_succ 2 i]
    ring

lemma calibrated (hr : 1 ≤ (r:ℝ)) (i : ℕ) :
    0 ≤ resolution r i ∧ (r:ℝ)^2*(4*resolution r i)^2 ≤ scale i/10000 := by
  refine ⟨by unfold resolution;positivity,?_⟩
  have hr' : 0 < (r:ℝ) := by linarith
  unfold resolution scale
  rw [div_pow,one_pow,show (4:ℝ)^i = (2^i)^2 by rw [← pow_mul, mul_comm i, pow_mul];norm_num]
  apply le_of_eq
  field_simp
  ring

def overhead (r : ℕ) (δ : ℝ) := ⌈(4*r^2:ℝ)/δ⌉₊
def boostBase (r : ℕ) (δ : ℝ) := ⌈9*log (4*((overhead r δ:ℝ)+3))⌉₊

lemma repetitions_bound (r : ℕ) (δ : ℝ) (n : ℕ) :
    9*log (4*(((overhead r δ*2^n:ℕ):ℝ)+3)) ≤ (repetitions (boostBase r δ) n:ℝ) := by
  let o := (overhead r δ:ℝ)
  have hn : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hh : 4*(o*2^n+3) ≤ 4*(o+3)*2^n := by linarith
  have ho : 0 ≤ o := Nat.cast_nonneg _
  have hl := log_le_log (by positivity) hh
  rw [log_mul (x:=4*(o+3)) (y:=(2:ℝ)^n) (by positivity) (by positivity),log_pow] at hl
  have hu : 9*log (4*(o+3)) ≤ (boostBase r δ:ℝ) := Nat.le_ceil _
  have ht := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)))
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  unfold repetitions
  push_cast
  unfold o at *
  linarith

lemma failure_round (hr : 1 ≤ (r:ℝ)) (hd : 0 < δ) (n : ℕ) :
    (4*r^2:ℝ)*(1/(4*(((overhead r δ*2^n:ℕ):ℝ)+3))) ≤ δ/2^(n+1) := by
  have ho : (4*r^2:ℝ) ≤ (overhead r δ:ℝ)*δ := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  push_cast
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),pow_succ (2:ℝ) n]
  linarith [mul_le_mul_of_nonneg_right ho (by positivity : 0 ≤ (2:ℝ)^n),
    show 0 ≤ (r:ℝ)^2*2^n by positivity]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Geometric
