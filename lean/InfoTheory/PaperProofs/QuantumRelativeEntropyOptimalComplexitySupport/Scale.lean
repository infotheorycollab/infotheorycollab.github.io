import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Physical

/-! One explicit finite schedule for the three rates of Theorem 4(a).
An inactive tolerance can be made arbitrarily large. -/
noncomputable section
open Real
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
open Window
variable {d : ℕ} {δ ε ξ : ℝ}

def scale (d : ℕ) (δ : ℝ) := log (576*(d:ℝ)^2/δ^2)
def order (d : ℕ) (δ : ℝ) := ⌈scale d δ⌉₊+2
def mesh (d : ℕ) (δ ε ξ : ℝ) := 70+⌈4*π*exp 1 *
  max (radius d (δ/4)/ε) ((d:ℝ)/ξ)⌉₊

lemma scale_ge (hd : 0<d) (hp : 0<δ) (hh : δ≤1) :
    1 ≤ scale d δ ∧ log (192/δ) ≤ scale d δ := by
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h1 : 192/δ ≤ 576*(d:ℝ)^2/δ^2 := by
    rw [div_le_div_iff₀ hp (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (d:ℝ)^2 by nlinarith) hp.le]
  have h2 := Real.log_le_log (by positivity : 0 < 192/δ) h1
  refine ⟨le_trans ?_ h2,h2⟩
  rw [Real.le_log_iff_exp_le (by positivity)]
  rw [le_div_iff₀ hp]
  nlinarith [Real.exp_one_lt_d9]

lemma tuned (hd : 0<d) (hp : 0<δ) (hh : δ≤1) (he : 0<ε) (hf : 0<ξ) :
    let q := order d δ
    let L := mesh d δ ε ξ
    70 ≤ L ∧ 2 ≤ q ∧ (d:ℝ)^2*exp (-(2*q)) ≤ δ/8 ∧
    2*width L * radius d (δ/4) ≤ ε ∧ d*(2*width L) ≤ ξ := by
  intro q L
  have hL : 70 ≤ L := Nat.le_add_right _ _
  have hl : (0:ℝ)<L := by exact_mod_cast (show 0 < L by omega)
  have ht : 4*π*exp 1 * max (radius d (δ/4)/ε) ((d:ℝ)/ξ) ≤ L := by
    unfold L mesh
    push_cast
    exact (Nat.le_ceil _).trans (by linarith)
  refine ⟨hL,Nat.le_add_left _ _,?_,?_,?_⟩
  · have hq : scale d δ ≤ (q:ℝ) := by
      unfold q order;push_cast
      exact (Nat.le_ceil _).trans (by linarith)
    have hu : exp (-(2*q)) ≤ exp (-(scale d δ)) := by
      apply exp_le_exp.mpr;linarith [(scale_ge hd hp hh).1]
    apply (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans
    rw [Real.exp_neg,scale,Real.exp_log (by positivity)]
    field_simp
    nlinarith
  · have h := (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity : 0 ≤ 4*π*exp 1)).trans ht
    unfold width
    field_simp at h ⊢
    nlinarith
  have h := (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity : 0 ≤ 4*π*exp 1)).trans ht
  unfold width
  field_simp at h ⊢
  nlinarith

lemma radius_scale (hd : 0<d) (hp : 0<δ) (hh : δ≤1) {p : ℝ}
    (h : 0<p) (h' : p ≤ 1) (hl : 2*d/p ≤ 576*(d:ℝ)^2/δ^2) :
    radius d p ≤ 8*√d * scale d δ := by
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hb := (scale_ge hd hp hh).1
  have h2 : log (2*d/p) ≤ scale d δ := log_le_log (by positivity) hl
  have h3 : √(d*log (2*d/p)) ≤ √d * scale d δ := by
    rw [sqrt_mul (by positivity : 0 ≤ (d:ℝ))]
    exact mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩) (sqrt_nonneg _)
  have h4 : 1 ≤ √d := by simpa using sqrt_le_sqrt h1
  unfold radius
  nlinarith

lemma schedule_cost (hd : 0<d) (hp : 0<δ) (hh : δ≤1) (he : 0<ε) (hf : 0<ξ) :
    let b := scale d δ
    frequency d δ (mesh d δ ε ξ) (order d δ) + log (192/δ) ≤
    8*b^2*√d*(71+4*π*exp 1*max (8*√d*b/ε) (d/ξ))+b := by
  intro b
  obtain ⟨hb,hlog⟩ := scale_ge hd hp hh
  have hh' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h1 := radius_scale hd hp hh (by positivity : 0<δ/4) (by linarith)
    (by field_simp;nlinarith)
  have h2 := radius_scale hd hp hh (by positivity : 0<(δ/12)^2/2) (by nlinarith)
    (by field_simp;nlinarith)
  let B := 71+4*π*exp 1*max (8*√d*b/ε) (d/ξ)
  have hL : (mesh d δ ε ξ:ℝ) ≤ B := by
    unfold mesh B
    push_cast
    have hu := radius_pos hd (by positivity : 0<δ/4) (by linarith)
    have ht := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*π*exp 1 *
      max (radius d (δ/4)/ε) ((d:ℝ)/ξ))
    have hv := mul_le_mul_of_nonneg_left (max_le_max_left ((d:ℝ)/ξ)
      (div_le_div_of_nonneg_right h1 he.le)) (by positivity : 0 ≤ 4*π*exp 1)
    rw [max_comm ((d:ℝ)/ξ),max_comm ((d:ℝ)/ξ)] at hv
    unfold b;linarith
  have hq : (order d δ:ℝ) ≤ 4*b := by
    unfold order b;push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ scale d δ by linarith)]
  have hs : (size (mesh d δ ε ξ) (order d δ):ℝ) ≤ 4*b * B := by
    have hl := (tuned hd hp hh he hf).1
    have hq' := (tuned hd hp hh he hf).2.1
    refine le_trans ?_ (mul_le_mul hq hL (by positivity) (by unfold b;linarith))
    rw [← Nat.cast_mul]
    exact_mod_cast (show size (mesh d δ ε ξ) (order d δ) ≤ order d δ * mesh d δ ε ξ by
      rw [size,Nat.mul_sub,Nat.mul_one]
      have := Nat.mul_le_mul_left (order d δ) (show 1 ≤ mesh d δ ε ξ by omega)
      omega)
  have hu := mul_le_mul (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 4)) h2
    (radius_pos hd (by positivity) (by nlinarith)).le (by positivity)
  refine add_le_add (hu.trans_eq ?_) hlog
  unfold b B
  ring
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
