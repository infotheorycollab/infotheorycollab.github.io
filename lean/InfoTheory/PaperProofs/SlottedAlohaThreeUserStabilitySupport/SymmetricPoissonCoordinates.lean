import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs
import Lean.Util.CollectAxioms

/-! The real coordinate and squared radius of the symmetric Poisson
kernel contour, expressed using the shifted reciprocal coordinate. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable def poissonArcX (lam s u : ℝ) : ℝ :=
  1 - Real.log (1+2*s*u)/(2*lam)

noncomputable def poissonArcEndpoint (lam s : ℝ) : ℝ :=
  (Real.exp (2*lam)-1)/(2*s)

/-- The logarithmic contour coordinate has explicit endpoints and has a
strictly positive squared imaginary part between them. -/
theorem symmetric_poisson_arc_coordinates {lam s : ℝ} (hl : 0 < lam) (hls : lam < s) (hl1 : lam ≤ 1) :
    0 < poissonArcEndpoint lam s ∧
    poissonArcX lam s 0 = 1 ∧
    poissonArcX lam s (poissonArcEndpoint lam s) = 0 ∧
    ∀ u ∈ Set.Ioo 0 (poissonArcEndpoint lam s),
      let X := poissonArcX lam s u
      let q := X/(1+u)
      0 < X ∧ X ≤ (lam-s*(1-lam)*u)/(lam*(1+s*u)) ∧ 0 < q-X^2 := by
  have hs : 0 < s := hl.trans hls
  have h2s : 0 < 2*s := by positivity
  have h2l : 0 < 2*lam := by positivity
  have hE : 1+2*s*poissonArcEndpoint lam s = Real.exp (2*lam) := by
    unfold poissonArcEndpoint
    field_simp [hs.ne'] <;> ring
  have hendpoint : 0 < poissonArcEndpoint lam s := by
    unfold poissonArcEndpoint
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr h2l)) h2s
  refine ⟨hendpoint, by simp [poissonArcX], ?_, ?_⟩
  · rw [poissonArcX,hE,Real.log_exp,div_self h2l.ne',sub_self]
  · rintro u ⟨hu,hU⟩
    dsimp only
    let X := poissonArcX lam s u
    let Xbar := (lam-s*(1-lam)*u)/(lam*(1+s*u))
    have hsu : 0 ≤ s*u := mul_nonneg hs.le hu.le
    have hlarge : 0 < 1+2*s*u := by positivity
    have hlogs : Real.log (1+2*s*u) < 2*lam := by
      have harg : 1+2*s*u < Real.exp (2*lam) := by
        rw [← hE]
        linarith only [mul_lt_mul_of_pos_left hU h2s]
      simpa only [Real.log_exp] using Real.log_lt_log hlarge harg
    have hX : 0 < X := by
      unfold X poissonArcX
      exact sub_pos.mpr ((div_lt_one h2l).2 hlogs)
    have hQ : 0 < 1+s*u := by positivity
    have hbound := Real.le_log_one_add_of_nonneg (show 0 ≤ 2*s*u by positivity)
    have hle : X ≤ Xbar := by
      calc
        X ≤ 1 - (2*(2*s*u)/(2*s*u+2))/(2*lam) :=
          sub_le_sub_left (div_le_div_of_nonneg_right hbound h2l.le) _
        _ = Xbar := by dsimp [Xbar]; field_simp [hl.ne',hQ.ne']; ring
    have hden : 0 < lam*(1+s*u) := mul_pos hl hQ
    have hLXbar : (1+u)*Xbar < 1 := by
      have hn : 0 < u*((s-lam)+s*(1-lam)*u) := by
        exact mul_pos hu (add_pos_of_pos_of_nonneg (sub_pos.mpr hls)
          (mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hl1)) hu.le))
      dsimp only [Xbar]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hden).2
      nlinarith only [hn]
    have hXw : (1+u)*X < 1 :=
      (mul_le_mul_of_nonneg_left hle (by positivity)).trans_lt hLXbar
    have hbase : X < 1/(1+u) := (lt_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using hXw)
    have hrad : X^2 < X/(1+u) := by
      simpa only [pow_two, div_eq_mul_inv, mul_assoc, one_mul] using mul_lt_mul_of_pos_left hbase hX
    exact ⟨hX,hle,sub_pos.mpr hrad⟩

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_poisson_arc_coordinates
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
