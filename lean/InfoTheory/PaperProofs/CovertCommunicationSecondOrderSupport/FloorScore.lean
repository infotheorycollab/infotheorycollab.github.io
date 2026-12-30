import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorSelf

/-! The conditional score approximation is uniform for thresholds up to the square root of the weight parameter. This includes the growing thresholds in the critical TV regime. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem floor_score {A χ B V : ℝ} (ha : 0 < A) (hp : 0 < χ) (hb : 0 ≤ B) (hv : 0 ≤ V) :
    ∃ C > 0, ∀ {x n w t : ℝ}, 1 ≤ x → x ≤ A*√n → 4*x ≤ n → 0 ≤ w → w ≤ 2*x → t ≤ √x →
      let d := max (x-w) 0
      let v := √((n-w)*χ)
      stdNormalCDF ((t*√χ*√n-w*χ)/v) ≤ stdNormalCDF (t-x*√χ/√n) + C*(1+d)/√x ∧
      (30*B+√(w*V))/v ≤ C/√x := by
  let K := 2*A+√χ
  let H := 30*B+2*√V
  let C := max (2*A*K) (2*A*H/√χ)
  have hk : 0 < K := by unfold K; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  have hc : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨C,hc,?_⟩
  intro x n w t hx hx' hn hw hw' ht d v
  have hd : 0 ≤ d := le_max_right _ _
  have hx0 := zero_lt_one.trans_le hx
  have hn0 : 0 < n := by linarith
  have hv0 : 0 < n-w := by linarith
  have hx1 : 1 ≤ √x := by simpa using sqrt_le_sqrt hx
  have hr : √n ≤ 2*√(n-w) := by
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt hv0.le]
    exact ⟨by positivity,by linarith⟩
  have ha' : x ≤ 2*A*√(n-w) := by linarith only [hx',mul_le_mul_of_nonneg_left hr ha.le]
  have hm : √(n-w) ≤ √n := sqrt_le_sqrt (sub_le_self _ hw)
  have hgap : √n-√(n-w) ≤ 2*A := by
    apply (mul_le_mul_iff_left₀ (sqrt_pos.mpr hn0)).mp
    nlinarith only [sq_sqrt hn0.le,sq_sqrt hv0.le,hw',hx',
      mul_le_mul_of_nonneg_left hm (sqrt_nonneg (n-w))]
  have hdiv : x*√χ/√n*√(n-w) ≤ x*√χ := by
    exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ x*√χ/√n)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have hh : t*√n-w*√χ-(t-x*√χ/√n)*√(n-w) ≤ (1+d)*K*√x := by
    have ht' := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hm)
    have h₁ := mul_le_mul_of_nonneg_right hgap (sqrt_nonneg x)
    have h₂ : (x-w)*√χ ≤ d*√χ*√x :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg χ)).trans
        (le_mul_of_one_le_right (by positivity) hx1)
    unfold K
    linarith only [ht',h₁,h₂,hdiv,
      show 0 ≤ d*A*√x by positivity,show 0 ≤ √χ*√x by positivity]
  have he : v = √(n-w)*√χ := sqrt_mul hv0.le _
  rw [he]
  constructor
  · apply floor_cdf_upper (by positivity)
    rw [show (t*√χ*√n-w*χ)/(√(n-w)*√χ) = (t*√n-w*√χ)/√(n-w) by
          field_simp; nlinarith only [congrArg (fun z => w*z) (sq_sqrt hp.le)],
      ← sub_le_iff_le_add',div_sub' (sqrt_pos.mpr hv0).ne',div_le_div_iff₀ (by positivity) (by positivity)]
    have hv' := mul_le_mul_of_nonneg_right hh (sqrt_nonneg x)
    rw [mul_assoc _ (√x),mul_self_sqrt hx0.le] at hv'
    linarith only [hv',mul_le_mul_of_nonneg_left ha' (show 0 ≤ (1+d)*K by positivity),
      mul_le_mul_of_nonneg_right (show 2*A*K ≤ C from le_max_left _ _)
        (show 0 ≤ (1+d)*√(n-w) by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hr' : √w ≤ 2*√x := by
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt hx0.le]
    exact ⟨by positivity,by linarith⟩
  have hl : 30*B+√(w*V) ≤ H*√x := by
    rw [sqrt_mul hw]
    unfold H
    linarith only [mul_le_mul_of_nonneg_left hx1 hb,mul_le_mul_of_nonneg_right hr' (sqrt_nonneg V)]
  have hv' := mul_le_mul_of_nonneg_right hl (sqrt_nonneg x)
  rw [mul_assoc H,mul_self_sqrt hx0.le] at hv'
  have ht' := (div_le_iff₀ (sqrt_pos.mpr hp)).mp (show 2*A*H/√χ ≤ C from le_max_right _ _)
  linarith only [hv',mul_le_mul_of_nonneg_right ha' hH,mul_le_mul_of_nonneg_right ht' (sqrt_nonneg (n-w))]

end
open Lean in
run_cmd do
  for decl in [``floor_score] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
