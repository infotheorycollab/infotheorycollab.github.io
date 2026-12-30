import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricBarrierQuadratic
import Lean.Util.CollectAxioms

/-! Positivity of the leading coefficient of the Poisson barrier
difference. It is equivalent to a quadratic sign at one explicit
point. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

theorem poisson_barrier_leading_gap_pos {p r s lam K₀ K₁ y : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hr : 0 < r) (hrp : r ≤ p)
    (hs : s = r*(1-p)) (hl : 0 < lam) (hls : lam < s) (hl₁ : lam < 1)
    (hK₀ : K₀ = lam/(s*(1-lam))) (hK₁ : K₁ = lam/(s-lam))
    (hy : 1 < y) (hroot : K₀*y^2+(2*p-1)*K₀*K₁*y-K₁=0) :
    0 < lam*s + 2*(1-1/y)*s*(1-lam)-K₀*2*(1-p)*s*(1-lam) := by
  let M := lam*(2-r)/(2*r*(1-lam))
  let D := 1-M
  have h₀ : 0 < s := hl.trans hls
  have h₁ : 0 < 1-lam := sub_pos.mpr hl₁
  have hgap : 0 < s-lam := sub_pos.mpr hls
  have ha : 0 < s*(1-lam) := mul_pos h₀ h₁
  have hmD : 0 < 2*r*(1-lam) := by positivity
  have hr₁ : r < 1 := hrp.trans_lt hp₁
  have hprod : (1-p)*(1+r) ≤ 1 := by nlinarith only [hrp,mul_nonneg hp.le hr.le]
  have hL : lam*(1+r) < r := by
    calc
      _ < s*(1+r) := mul_lt_mul_of_pos_right hls (by positivity)
      _ ≤ r := by rw [hs]; nlinarith only [mul_le_mul_of_nonneg_left hprod hr.le]
  have hM : M < 1 := by
    apply (div_lt_one hmD).2
    nlinarith only [hL,mul_pos hl hr]
  have hD : 0 < D := sub_pos.mpr hM
  have hK0 : 0 < K₀ := by rw [hK₀]; exact div_pos hl ha
  have hDenum : K₁/K₀ = s*(1-lam)/(s-lam) := by
    rw [hK₀,hK₁]
    field_simp [ha.ne',hgap.ne',hl.ne']
  have hprobe :
      (1/D)^2+((2*p-1)*K₁)*(1/D)-K₁/K₀ =
      -lam^2*(4*p-2*r+(1-p)*r^2)/(4*r*(1-lam)*(s-lam)*D^2) := by
    rw [hDenum,hK₁,hs]
    have hgap' : r*(1-p)-lam ≠ 0 := by simpa only [← hs] using hgap.ne'
    field_simp [hgap',hD.ne',hr.ne',h₁.ne']
    dsimp [D,M]
    field_simp [hr.ne',h₁.ne']
    ring
  have hpositive : 0 < 4*p-2*r+(1-p)*r^2 := by
    nlinarith only [hp,hrp,mul_nonneg (sub_pos.mpr hp₁).le (sq_nonneg r)]
  have hneg : (1/D)^2+((2*p-1)*K₁)*(1/D)-K₁/K₀ < 0 := by
    rw [hprobe]
    exact div_neg_of_neg_of_pos (by nlinarith only [mul_pos (sq_pos_of_pos hl) hpositive]) (by positivity)
  have hnormalized : y^2+((2*p-1)*K₁)*y-K₁/K₀ = 0 := by
    field_simp [hK0.ne']
    linear_combination hroot
  obtain ⟨z,hz,hez,hsign⟩ := symmetric_quadratic_positive_root ((2*p-1)*K₁) (K₁/K₀)
    (div_pos (by rw [hK₁]; exact div_pos hl hgap) hK0)
  have heq : y=z := by
    obtain ⟨hlo,hhi⟩ := hsign y (by linarith only [hy])
    rw [hnormalized] at hlo hhi
    exact le_antisymm (le_of_not_gt fun h => (lt_irrefl (0 : ℝ)) (hhi.mpr h))
      (le_of_not_gt fun h => (lt_irrefl (0 : ℝ)) (hlo.mpr h))
  have hyl : 1/D < y := by
    rw [heq]
    exact ((hsign (1/D) (by positivity)).1).1 hneg
  have hy0 : 0 < y := by linarith only [hy]
  have hg : M < 1-1/y := by
    have hm := (div_lt_iff₀ hD).1 hyl
    have hm' := (div_lt_iff₀ hy0).2 (show 1 < D*y by nlinarith only [hm])
    change 1 / y < 1-M at hm'
    linarith only [hm']
  have hfactor :
      lam*s+2*(1-1/y)*s*(1-lam)-K₀*2*(1-p)*s*(1-lam) =
        2*s*(1-lam)*(1-1/y-M) := by
    rw [hK₀]
    dsimp only [M]
    field_simp [h₀.ne',h₁.ne',hr.ne',hy0.ne']
    rw [hs]
    ring
  rw [hfactor]
  exact mul_pos (by positivity) (sub_pos.mpr hg)

open Lean Elab Command in
run_cmd do
  let n := ``poisson_barrier_leading_gap_pos
  let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless axioms.isEmpty do
    throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
