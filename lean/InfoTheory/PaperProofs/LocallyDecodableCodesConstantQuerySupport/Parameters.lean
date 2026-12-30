import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Comparison

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

/-- Scalar information needed for the two surviving layers. -/
structure MixParams (q t : ℕ) (r θ : ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  x : ℝ
  y : ℝ
  aeq : a = 1 - 2*r
  an : 0 ≤ a
  bn : 0 ≤ b
  cn : 0 ≤ c
  cb : c ≤ b
  total : a+b+c ≤ 1
  cost : |x|+|y| ≤ θ
  ceiling : θ ≤ 1
  tpos : 1 ≤ t
  levels : q ≤ t+2
  high : ∀ d : ℕ, t < d → d ≤ q → multiplier x y d = a^d - b^d
  kill : ∀ d : ℕ, t < d → d < q → a^d*(b-c) - b^d*(a-c) = 0

def modeA (hq : 2 ≤ q) {r : ℝ} (h : 0 ≤ r) (hr : r < 1/4) :
    MixParams q (q-1) r ((1-2*r)^q-(2*r)^q) where
  a := 1-2*r
  b := 2*r
  c := 0
  x := (1-2*r)^q-(2*r)^q
  y := 0
  aeq := rfl
  an := by linarith
  bn := by linarith
  cn := le_rfl
  cb := by linarith
  total := by linarith
  cost := by
    have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 2*r) (by linarith : 2*r ≤ 1-2*r) q
    rw [abs_of_nonneg (sub_nonneg.mpr hp),abs_zero,add_zero]
  ceiling := by
    have hp := pow_le_one₀ (by linarith : 0 ≤ 1-2*r) (by linarith : 1-2*r ≤ 1) (n := q)
    exact (sub_le_self _ (by positivity)).trans hp
  tpos := by omega
  levels := by omega
  high d hd he := by
    have : d = q := by omega
    simp [multiplier,this]
  kill d hd he := by omega

lemma layer_order (hq : 3 ≤ q) {r : ℝ} (h : 0 ≤ r) (hr : r < 1/4) :
    (1-2*r)^q-r^q ≤ (1-2*r)^(q-1)-r^(q-1) := by
  let a := 1-2*r
  have hap : r ≤ a := by unfold a; linarith
  have h1 := pow_le_pow_left₀ h hap (q-2)
  have h2 : (1-r)*r^(q-2) ≤ 2*a*a^(q-2) := by
    apply mul_le_mul _ h1 (by positivity) (by unfold a; linarith)
    unfold a; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 h
  change a^q-r^q ≤ a^(q-1)-r^(q-1)
  have e (b : ℝ) : b^q = b^(q-1)*b := by rw [← pow_succ,show q-1+1=q by omega]
  have f (b : ℝ) : b^(q-1) = b^(q-2)*b := by rw [← pow_succ,show q-2+1=q-1 by omega]
  rw [e,e,f,f]
  have ha : a = 1-2*r := rfl
  rw [ha] at h3 ⊢
  linarith

lemma parity_cost (q : ℕ) (u v : ℝ) (hv : 0 ≤ v) (h : v ≤ u) :
    |(v+u)/2| + |(-1:ℝ)^q * ((v-u)/2)| ≤ u := by
  rw [abs_of_nonneg (by linarith : 0 ≤ (v+u)/2),abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,one_mul,abs_of_nonpos (by linarith : (v-u)/2 ≤ 0)]
  linarith

lemma parity_high (q : ℕ) (u v : ℝ) (hq : 1 ≤ q) :
    multiplier ((v+u)/2) ((-1:ℝ)^q*((v-u)/2)) q = v ∧
    multiplier ((v+u)/2) ((-1:ℝ)^q*((v-u)/2)) (q-1) = u := by
  have e : (-1:ℝ)^q * (-1:ℝ)^q = 1 := by rw [← mul_pow]; norm_num
  have f : (-1:ℝ)^q * (-1:ℝ)^(q-1) = -1 := by
    have h : (-1:ℝ)^(q-1)*(-1) = (-1:ℝ)^q := by rw [← pow_succ,show q-1+1=q by omega]
    linear_combination -e - (-1:ℝ)^q*h
  unfold multiplier
  constructor
  · linear_combination (v-u)/2 * e
  · linear_combination (v-u)/2 * f

def modeB (hq : 3 ≤ q) {r : ℝ} (h : 0 ≤ r) (hr : r < 1/4) :
    MixParams q (q-2) r ((1-2*r)^(q-1)-r^(q-1)) := by
  let a := 1-2*r
  let u := a^(q-1)-r^(q-1)
  let v := a^q-r^q
  let c := (a^(q-1)*r - r^(q-1)*a)/u
  have har : r < a := by unfold a; linarith
  have ha : 0 < a := h.trans_lt har
  have hu : 0 < u := sub_pos.mpr (pow_lt_pow_left₀ har h (by omega))
  have hv : 0 ≤ v := sub_nonneg.mpr (pow_le_pow_left₀ h har.le _)
  have hvu : v ≤ u := layer_order hq h hr
  have hc : c * u = a^(q-1)*r - r^(q-1)*a := div_mul_cancel₀ _ hu.ne'
  have hc0 : 0 ≤ c := by
    apply div_nonneg _ hu.le
    have he (x : ℝ) : x^(q-1) = x^(q-2)*x := by
      rw [← pow_succ,show q-2+1=q-1 by omega]
    rw [he a,he r]
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h har.le (q-2))
      (show 0 ≤ a*r by positivity)
    linarith
  have hcr : c ≤ r := by
    apply le_of_mul_le_mul_right _ hu
    rw [hc]; unfold u
    linarith [mul_le_mul_of_nonneg_left har.le (pow_nonneg h (q-1))]
  refine ⟨a,r,c,(v+u)/2,(-1:ℝ)^q*((v-u)/2),rfl,ha.le,h,hc0,hcr,
    by unfold a; linarith,parity_cost q u v hv hvu,?_,by omega,by omega,?_,?_⟩
  · exact (sub_le_self _ (by positivity)).trans
      (pow_le_one₀ ha.le (by linarith))
  · intro d hd he
    have hp := parity_high q u v (by omega)
    rcases (show d=q ∨ d=q-1 by omega) with h'|h'
    · rw [h']; exact hp.1
    · rw [h']; exact hp.2
  · intro d hd he
    rw [show d=q-1 by omega]
    unfold u at hc
    linarith

open Lean in
run_cmd do
  for nm in #[``modeA, ``modeB, ``layer_order, ``parity_cost, ``parity_high] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
