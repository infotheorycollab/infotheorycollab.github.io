module
public import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Gap
public import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Orbit
public import Mathlib.Data.Nat.Choose.Bounds

/-! The scalar Haar hybrid expansion in Theorem 6(b). -/
@[expose] public section
noncomputable section
open Finset Real
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
open Lobatto

abbrev Law := (ℝ → ℝ) → ℝ
variable {μ ν : Law} {k m : ℕ} {r : ℝ}

lemma exchange (h : Atoms μ) (n : ℕ) (f : ℕ → ℝ → ℝ) (c : ℕ → ℝ) :
    μ (fun x => ∑ i ∈ range n, f i x * c i) =
    ∑ i ∈ range n, μ (f i) * c i := by
  induction h with
  | point x hx => rfl
  | add h h' ih ih' => simp only [ih,ih',add_mul,sum_add_distrib]
  | scale a ha h ih => simp only [ih,mul_sum,mul_assoc]

lemma power_equal (h : Atoms μ) (h' : Atoms ν)
    (hm : ∀ i : ℕ, i ≤ k → μ (fun x => x^i)=ν (fun x => x^i))
    (a b : ℝ) (j : ℕ) (hj : j ≤ k) :
    μ (fun x => (a*x+b)^j) = ν (fun x => (a*x+b)^j) := by
  let c := fun i => a^i*b^(j-i)*j.choose i
  let f := fun i (x : ℝ) => x^i
  have he (x : ℝ) : (a*x+b)^j = ∑ i ∈ range (j+1), f i x*c i := by
    rw [add_pow]
    refine sum_congr rfl fun i _ => ?_
    unfold f c
    rw [mul_pow]
    ring
  simp_rw [he]
  rw [exchange h,exchange h']
  exact sum_congr rfl fun i hi => congrArg (· * c i) (hm i
    ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hj))

lemma law_abs (h : Atoms μ) (f : ℝ → ℝ) (v : ℝ)
    (hf : ∀ x ∈ Set.Icc (0:ℝ) 2, |f x| ≤ v) :
    |μ f| ≤ μ (fun _ => 1)*v := by
  induction h with
  | point x hx => simpa using hf x hx
  | add h h' ih ih' => rw [add_mul];exact (abs_add_le _ _).trans (add_le_add ih ih')
  | scale a ha h ih =>
    rw [abs_mul,abs_of_nonneg ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih ha

def diff (μ ν : Law) (a b : ℝ) (j : ℕ) :=
  μ (fun x => (a*x+b)^j)-ν (fun x => (a*x+b)^j)

lemma diff_bound (h : Atoms μ) (h' : Atoms ν)
    (hμ : μ (fun _ => 1)=1) (hν : ν (fun _ => 1)=1)
    (a b : ℝ) (hl : ∀ x ∈ Set.Icc (0:ℝ) 2, |a*x+b| ≤ 8/r) (j : ℕ) :
    |diff μ ν a b j| ≤ 2*(8/r)^j := by
  have hf (x) (hx : x ∈ Set.Icc (0:ℝ) 2) : |(a*x+b)^j| ≤ (8/r)^j := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hl x hx) _
  unfold diff
  apply (abs_sub _ _).trans
  simpa [hμ,hν,two_mul] using add_le_add
    (law_abs h _ _ hf) (law_abs h' _ _ hf)

def expansion (m : ℕ) (μ ν : Law) (a b : ℝ) (c : ℕ → ℝ) :=
  ∑ j ∈ range (m+1), (m.choose j:ℝ)*(diff μ ν a b j)^2*c j

lemma tail_term (hr : 0 < r) (hm : (m:ℝ) ≤ r^2/128)
    (j : ℕ) {d c : ℝ} (hd : |d| ≤ 2*(8/r)^j) (hc : |c| ≤ 2*j.factorial) :
    (m.choose j:ℝ)*d^2*c ≤ 8*(1/2:ℝ)^j := by
  have hf : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hd' : d^2 ≤ (2*(8/r)^j)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hd 2
  calc
    _ ≤ (m.choose j:ℝ)*d^2*(2*j.factorial) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc) (by positivity)
    _ ≤ (m^j/(j.factorial:ℝ))*(2*(8/r)^j)^2*(2*j.factorial) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (Nat.choose_le_pow_div j m) hd' (sq_nonneg _) (by positivity)
    _ = 8*((m:ℝ)*(8/r)^2)^j := by
      rw [mul_pow (m:ℝ),← pow_mul,Nat.mul_comm 2 j,pow_mul]
      field_simp
      ring
    _ ≤ _ := by
      have h : (m:ℝ)*(8/r)^2 ≤ 1/2 := by
        field_simp
        linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by norm_num)

lemma truncate (f : ℕ → ℝ) (hf : ∀ j, f j ≤ 8*(1/2:ℝ)^j)
    (hz : ∀ j ≤ k, f j = 0) (m : ℕ) :
    ∑ j ∈ range (m+1), f j ≤ 8*(1/2:ℝ)^k := by
  by_cases h : m ≤ k
  · rw [sum_eq_zero (fun i hi => hz i (by have := mem_range.mp hi;omega))]
    positivity
  have hs : ∑ j ∈ range (k+1), f j=0 := sum_eq_zero fun j hj =>
    hz j (Nat.le_of_lt_succ (mem_range.mp hj))
  let g := fun j : ℕ => 16*(1/2:ℝ)^j
  rw [← sum_range_add_sum_Ico f (show k+1 ≤ m+1 by omega),hs,zero_add]
  calc
    _ ≤ ∑ i ∈ Ico (k+1) (m+1), (g i-g (i+1)) := by
      refine sum_le_sum fun i _ => (hf i).trans_eq ?_
      simp only [g,pow_succ]
      ring
    _ = g (k+1)-g (m+1) := by
      have H := sum_Ico_sub g (show k+1 ≤ m+1 by omega)
      rw [← neg_sub (g (m+1)) (g (k+1)),← H,← sum_neg_distrib]
      simp
    _ ≤ _ := by
      have ht : 0 ≤ g (m+1) := by unfold g; positivity
      apply (sub_le_self _ ht).trans_eq
      simp only [g,pow_succ]
      ring

theorem small_expansion (h : Atoms μ) (h' : Atoms ν)
    (hμ : μ (fun _ => 1)=1) (hν : ν (fun _ => 1)=1)
    (hmatch : ∀ i : ℕ, i ≤ k → μ (fun x => x^i)=ν (fun x => x^i))
    (a b : ℝ) (hl : ∀ x ∈ Set.Icc (0:ℝ) 2, |a*x+b| ≤ 8/r)
    (hr : 0 < r) (hm : (m:ℝ) ≤ r^2/128)
    (c : ℕ → ℝ) (hc : ∀ j : ℕ, |c j| ≤ 2*j.factorial) :
    expansion m μ ν a b c ≤ 8*(1/2:ℝ)^k := by
  apply truncate
  · exact fun j => tail_term hr hm j (diff_bound h h' hμ hν a b hl j) (hc j)
  · intro j hj
    simp [diff,power_equal h h' hmatch a b j hj]

def inner (μ ν : Law) (m : ℕ) (a b z : ℝ) :=
  μ (fun x => ν (fun y => (1+(a*x+b)*(a*y+b)*z)^m))

lemma inner_sum (h : Atoms μ) (h' : Atoms ν) (m : ℕ) (a b z : ℝ) :
    inner μ ν m a b z =
    ∑ j ∈ range (m+1), μ (fun x => (a*x+b)^j) *
      (ν (fun y => (a*y+b)^j) * ((m.choose j:ℝ)*z^j)) := by
  let f := fun j (x : ℝ) => (a*x+b)^j
  let c := fun j => (m.choose j:ℝ)*z^j
  have he (x y : ℝ) : (1+(a*x+b)*(a*y+b)*z)^m =
      ∑ j ∈ range (m+1), f j y * (f j x * c j) := by
    rw [add_comm,add_pow]
    apply sum_congr rfl
    intro j _
    unfold f c
    simp only [mul_pow,one_pow]
    ring
  have hi (x : ℝ) :
      ν (fun y => (1+(a*x+b)*(a*y+b)*z)^m) =
      ∑ j ∈ range (m+1), f j x * (ν (f j) * c j) := by
    simp_rw [he]
    rw [exchange h' _ f (fun j => f j x*c j)]
    apply sum_congr rfl
    intro j _
    ring
  unfold inner
  simp_rw [hi]
  exact exchange h _ f (fun j => ν (f j)*c j)

def contrast (μ ν : Law) (m : ℕ) (a b z : ℝ) :=
  inner μ μ m a b z - inner μ ν m a b z - inner ν μ m a b z + inner ν ν m a b z

lemma contrast_eq (h : Atoms μ) (h' : Atoms ν) (m : ℕ) (a b z : ℝ) :
    contrast μ ν m a b z = expansion m μ ν a b (fun j => z^j) := by
  rw [contrast,inner_sum h h,inner_sum h h',inner_sum h' h,inner_sum h' h',
    ← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold diff
  ring

open MeasureTheory Matrix Recovery
open scoped Matrix Matrix.Norms.L2Operator
attribute [local instance] Recovery.compact_unitaries Recovery.group_measurable Recovery.group_borel

theorem integrated {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (h : Atoms μ) (h' : Atoms ν)
    (hμ : μ (fun _ => 1)=1) (hν : ν (fun _ => 1)=1)
    (hmatch : ∀ i : ℕ, i ≤ k → μ (fun x => x^i)=ν (fun x => x^i))
    (a b : ℝ) (hl : ∀ x ∈ Set.Icc (0:ℝ) 2, |a*x+b| ≤ 8/r)
    (hr : 0 < r) (hm : (m:ℝ) ≤ r^2/128)
    (X : Matrix Unit E ℂ) (hx : X*Xᴴ=1) (w : E → ℂ) (hw : star w ⬝ᵥ w = 1) :
    (∫ g, contrast μ ν m a b (Orbit.Z X w g-1) ∂uniform E) ≤ 8*(1/2:ℝ)^k := by
  let c := fun j => (m.choose j:ℝ)*(diff μ ν a b j)^2
  have hi (j : ℕ) : Integrable (fun g => c j*(Orbit.Z X w g-1)^j) (uniform E) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul (((Orbit.z_cont _ _).sub continuous_const).pow j)
  simp_rw [contrast_eq h h']
  unfold expansion
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [integral_const_mul]
  exact small_expansion h h' hμ hν hmatch a b hl hr hm _ (fun j => Orbit.centered j X hx w hw)

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
end
