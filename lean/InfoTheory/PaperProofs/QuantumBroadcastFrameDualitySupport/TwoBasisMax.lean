import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Midpoint
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.TwoBasis

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace TwoBasis
def eta (r : ℝ) := (1-r^2)*odds r / r

lemma odds_lower {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : 2*r ≤ odds r := by
  have a := sub_pos.mpr hr.2
  have b : 0 < 1+r := by linarith [hr.1]
  have h := Midpoint.log_ratio (show (1-r)/(1+r) ∈ Ioc (0:ℝ) 1 from
    ⟨div_pos a b,(div_le_one b).mpr (by linarith [hr.1])⟩)
  rw [log_div a.ne' b.ne',show 2*((1-r)/(1+r)-1)/(1+(1-r)/(1+r)) = -(2*r) by
    have h : 0 < 1+(1-r)/(1+r) := by positivity
    field_simp
    ring] at h
  unfold odds
  linarith

lemma d_eta {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt eta ((2*r-(1+r^2)*odds r)/r^2) r := by
  have h := (hasDerivAt_pow 2 r).const_sub 1
  have a : 0 < 1-r^2 := by nlinarith [hr.1,hr.2]
  have b := hr.1
  convert ((h.mul (deriv_odds ⟨hr.1.le,hr.2⟩)).div (hasDerivAt_id' r) b.ne') using 1
  · rfl
  simp only [Pi.mul_apply]
  field_simp
  ring

lemma eta_anti : AntitoneOn eta (Ioo (0:ℝ) 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · exact fun t ht => (d_eta ht).continuousAt.continuousWithinAt
  · exact fun t ht => (d_eta (interior_subset ht)).differentiableAt.differentiableWithinAt
  intro t ht
  have h : t ∈ Ioo (0:ℝ) 1 := interior_subset ht
  rw [(d_eta h).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have hp := odds_lower h
  linarith [mul_nonneg (sq_nonneg t) (show 0 ≤ odds t by linarith [h.1])]

lemma g_anti : AntitoneOn g (Icc (0:ℝ) 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by unfold g; fun_prop)
  · rw [interior_Icc]
    exact fun _ h => (g_deriv h).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx
  have h := sqrt_open hx
  rw [(g_deriv hx).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [odds_lower h,h.1]) (by positivity)

def gain (μ x : ℝ) := g x - g (μ+(1-μ)*x)

lemma gain_anti {μ : ℝ} (hμ : μ ∈ Ico (0:ℝ) 1) :
    AntitoneOn (gain μ) (Icc (0:ℝ) 1) := by
  have dh (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      ∃ v : ℝ, HasDerivAt (gain μ) v x ∧ v ≤ 0 := by
    let y := μ+(1-μ)*x
    have hxy : x ≤ y := by
      unfold y
      linarith [mul_nonneg hμ.1 (sub_nonneg.mpr hx.2.le)]
    have hy : y ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans_le hxy, by
      unfold y
      linarith [mul_pos (sub_pos.mpr hμ.2) (sub_pos.mpr hx.2)]⟩
    have h' := ((((hasDerivAt_id' x).const_mul (1-μ)).const_add μ))
    have hf := (g_deriv hx).sub ((g_deriv hy).comp x h')
    refine ⟨_,hf,?_⟩
    have he := eta_anti (sqrt_open hx) (sqrt_open hy) (sqrt_le_sqrt hxy)
    unfold eta at he
    rw [sq_sqrt hx.1.le,sq_sqrt hy.1.le,
      show 1-y=(1-x)*(1-μ) by unfold y;ring] at he
    have h₁ := (sqrt_open hx).1
    have h₂ := (sqrt_open hy).1
    rw [div_le_div_iff₀ h₂ h₁] at he
    have hh : (1-μ)*odds (sqrt y)*sqrt x ≤ odds (sqrt x)*sqrt y := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hx.2)
      linarith only [he]
    field_simp
    linarith only [hh]
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by unfold gain g; fun_prop)
  · rw [interior_Icc]
    intro x hx
    obtain ⟨v,hv,_⟩ := dh x hx
    exact hv.differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx
  obtain ⟨v,hv,h⟩ := dh x hx
  exact hv.deriv.trans_le h

theorem two_basis {c μ p : ℝ} (hc : c ∈ Icc (0:ℝ) μ)
    (hμ : μ ≤ 1) (hp : p ∈ Icc (0:ℝ) 1) :
    binEntropy p - g (1-4*(1-c)*p*(1-p)) ≤ log 2 - g μ := by
  have hu : rad p ∈ Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _,by unfold rad; nlinarith [hp.1,hp.2]⟩
  have h : gain c (rad p) ≤ gain c 0 := by
    rcases (hc.2.trans hμ).eq_or_lt with e|e
    · simp [gain,e,binEntropy_le_log_two,g_rad hp]
    exact gain_anti ⟨hc.1,e⟩ (by simp) hu hu.1
  unfold gain at h
  rw [g_rad hp,g_zero,mul_zero,add_zero,show c+(1-c)*rad p = 1-4*(1-c)*p*(1-p) by
    unfold rad;ring] at h
  exact h.trans (sub_le_sub_left (g_anti ⟨hc.1,hc.2.trans hμ⟩
    ⟨hc.1.trans hc.2,hμ⟩ hc.2) _)

end TwoBasis

open Lean in
run_cmd do
  for n in #[``TwoBasis.two_basis] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
