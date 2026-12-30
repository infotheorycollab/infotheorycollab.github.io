module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Laplace
/-! # From finite Taylor data to bounds throughout a box -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Box

def Diff (f g : ℝ → ℝ) := ∀ x, HasDerivAt f (g x) x

variable {A B C h m l u x M : ℝ} {f p q r s : ℝ → ℝ}

theorem peak (d : Diff f p) (hm : m ∈ Icc l u) (hx : x ∈ Icc l u)
    (ha : ∀ z ∈ Icc l u, z ≤ x → 0 ≤ p z) (hb : ∀ z ∈ Icc l u, x ≤ z → p z ≤ 0) :
    f m ≤ f x := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun z => (d z).continuousAt)
  rcases le_total m x with h|h
  · have he : MonotoneOn f (Icc m x) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
        (fun z _ => (d z).hasDerivWithinAt)
      intro z hz
      have hh := interior_subset hz
      exact ha z ⟨hm.1.trans hh.1,hh.2.trans hx.2⟩ hh.2
    exact he (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  have he : AntitoneOn f (Icc x m) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc.continuousOn
      (fun z _ => (d z).hasDerivWithinAt)
    intro z hz
    have hh := interior_subset hz
    exact hb z ⟨hx.1.trans hh.1,hh.2.trans hm.2⟩ hh.1
  exact he (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

theorem upper (d : Diff f p) (d₁ : Diff p q)
    (hm : m ∈ Icc l u) (hx : x ∈ Icc l u) (ht : |x-m| ≤ h)
    (hM : 0 ≤ M) (hb : ∀ z ∈ Icc l u, q z ≤ M) :
    f x ≤ f m + |p m| *h + M*h^2/2 := by
  let F (z : ℝ) := -(f z+p z*(x-z)+M*(x-z)^2/2)
  have hd : Diff F (fun z => (x-z)*(M-q z)) := by
    intro z
    have hz := (hasDerivAt_id' z).const_sub x
    convert (((d z).add ((d₁ z).mul hz)).add
      (((hz.pow 2).const_mul M).div_const (2:ℝ))).neg using 1
    norm_num
    ring
  have he := peak hd hm hx
    (fun z hz he => mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (hb z hz)))
    (fun z hz he => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sub_nonneg.mpr (hb z hz)))
  have h₁ : p m*(x-m) ≤ |p m| * h := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  have h₂ : (x-m)^2 ≤ h^2 := by rw [← sq_abs];gcongr
  unfold F at he
  linarith [mul_le_mul_of_nonneg_left h₂ hM]

def Quad (A B C h : ℝ) := 0 ≤ A ∧ 0 ≤ A+B*h+C*h^2/2 ∧
  (0 < C → B < 0 → -B < h*C → B^2 ≤ 2*A*C)

theorem Quad.ok (hq : Quad A B C h) (hx : 0 ≤ x) (hh : x ≤ h) :
    0 ≤ A+B*x+C*x^2/2 := by
  obtain ⟨h₀,h₁,h₂⟩ := hq
  have ht := hx.trans hh
  rcases le_or_gt C 0 with hc|hc
  · rcases ht.eq_or_lt with he|he
    · have : x = 0 := by linarith
      simpa [this]
    apply nonneg_of_mul_nonneg_right _ he
    have h₃ := mul_nonneg (sub_nonneg.mpr hh) h₀
    have h₄ := mul_nonneg hx h₁
    have h₅ := mul_nonneg (neg_nonneg.mpr hc)
      (mul_nonneg ht (mul_nonneg hx (sub_nonneg.mpr hh)))
    linarith
  rcases le_or_gt 0 B with hb|hb
  · positivity
  rcases le_or_gt (h*C) (-B) with he|he
  · have h₃ := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr he)
    have h₄ := mul_nonneg (sq_nonneg (h-x)) hc.le
    linarith
  have h₃ := h₂ hc hb he
  apply nonneg_of_mul_nonneg_right _ hc
  linarith [sq_nonneg (B+C*x)]

def QuadBox (A B C h : ℝ) := Quad A B C h ∧ Quad A (-B) C h

theorem QuadBox.ok (hq : QuadBox A B C h) (hx : |x| ≤ h) :
    0 ≤ A+B*x+C*x^2/2 := by
  rcases le_total 0 x with h|h
  · exact hq.1.ok h ((le_abs_self _).trans hx)
  simpa [neg_sq] using hq.2.ok (neg_nonneg.mpr h) ((neg_le_abs _).trans hx)

theorem lower (d : Diff f p) (d₁ : Diff p q) (d₂ : Diff q r) (d₃ : Diff r s)
    (hm : m ∈ Icc l u) (hx : x ∈ Icc l u) (ht : |x-m| ≤ h)
    (hM : 0 ≤ M) (hb : ∀ z ∈ Icc l u, -M ≤ s z)
    (hq : QuadBox (f m-|r m| *h^3/6-M*h^4/24) (p m) (q m) h) :
    0 ≤ f x := by
  let F (z : ℝ) := f z+p z*(x-z)+q z*(x-z)^2/2+r z*(x-z)^3/6-M*(x-z)^4/24
  have hd : Diff F (fun z => (x-z)^3*(s z+M)/6) := by
    intro z
    have hz := (hasDerivAt_id' z).const_sub x
    convert ((((d z).add ((d₁ z).mul hz)).add
      (((d₂ z).mul (hz.pow 2)).div_const (2:ℝ))).add
      (((d₃ z).mul (hz.pow 3)).div_const (6:ℝ))).sub
      (((hz.pow 4).const_mul M).div_const (24:ℝ)) using 1
    norm_num
    ring
  have he := peak hd hm hx
    (fun z hz he => div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr he) _)
      (by linarith [hb z hz])) (by norm_num))
    (fun z hz he => div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by rw [show (x-z)^3=(x-z)*(x-z)^2 by ring]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sq_nonneg _))
      (by linarith [hb z hz])) (by norm_num))
  have h₁ : -(r m*(x-m)^3) ≤ |r m| * h^3 := by
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_pow]
    gcongr
  have h₂ : (x-m)^4 ≤ h^4 := by rw [← (show |x-m|^4 = (x-m)^4 by rw [show
    (4:ℕ)=2*2 by rfl,pow_mul,pow_mul,sq_abs])];gcongr
  unfold F at he
  linarith [mul_le_mul_of_nonneg_left h₂ hM,hq.ok ht]

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Box
