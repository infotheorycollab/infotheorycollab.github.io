import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RevealBound
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.LagPotential

/-! Uniform approximation of all finite revealed-lag predictions. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Set
noncomputable section

variable (Q : FirstOrder)

lemma FirstOrder.propagate_abs (k : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |Q.propagate k x| ≤ 1 := by
  induction k generalizing x with
  | zero => simpa [propagate] using hx
  | succ k ih =>
    rw [← Q.propagate_step,Function.comp_apply]
    apply ih
    unfold advance
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg Q.nonneg,abs_of_nonneg (sub_nonneg.mpr Q.upper)]
    nlinarith [Q.upper]

lemma FirstOrder.lag_cost {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ R : FirstOrder, 0 < R.q → R.q < 1 →
    R.source.bias ≤ η → R.source.bias ≤ 1/2 → ∀ k b,
      deficit (R.propagate (k+1) (spin b)) ≤
        R.source.bias^2/2 + R.source.bias^4 +
        (lagPotential R.q ε k-lagPotential R.q ε (k+1)) := by
  obtain ⟨η,hη,h⟩ := deficit_lag_modulus he
  refine ⟨η,hη,?_⟩
  intro R hq hu hd hd' k b
  let v := (1-R.q)^(k+1)
  let z := (-(1-R.q))^(k+1)
  let d := R.source.bias
  let u := R.propagate (k+1) (spin b)
  have hd0 : 0 ≤ d := by unfold d; rw [R.bias]; exact div_nonneg hq.le R.denom_pos.le
  have hv : v ∈ Icc (0:ℝ) 1 :=
    ⟨pow_nonneg (by linarith) _,pow_le_one₀ (by linarith) (by linarith)⟩
  have hb : |spin b| = 1 := by cases b <;> simp [spin]
  have hz : |z| = v := by simp only [z,v,abs_pow,abs_neg,abs_of_pos (sub_pos.mpr hu)]
  have hu1 : |u| ≤ 1 := R.propagate_abs (k+1) hb.le
  have hs : |u| ≤ d+2*v := by
    refine (abs_add_le d (z*(spin b-d))).trans ?_
    rw [abs_of_nonneg hd0,abs_mul,hz]
    have h1 := abs_sub (spin b) d
    rw [hb,abs_of_nonneg hd0] at h1
    nlinarith [hv.1,show d ≤ 1/2 from hd']
  have hv2 : abs (|u|-v) ≤ 2*d := by
    have h1 : |z*spin b| = v := by rw [abs_mul,hz,hb,mul_one]
    rw [← h1]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [show u-z*spin b = d*(1-z) by change d+z*(spin b-d)-z*spin b = _; ring,
      abs_mul,abs_of_nonneg hd0]
    have h2 := abs_sub 1 z
    rw [abs_one,hz] at h2
    nlinarith [hv.2]
  have h2 : deficit |u| = deficit u := by
    rcases le_total 0 u with hp|hn
    · rw [abs_of_nonneg hp]
    rw [abs_of_nonpos hn,stable_bec.even]
  have h3 := h d v |u| hd0 hd hv ⟨abs_nonneg _,hu1⟩ hs hv2
  rw [h2] at h3
  exact h3.trans (add_le_add (deficit_quartic hd0 hd') (lagPotential_step hq hu he k))

end
run_cmd do
  for result in #[``FirstOrder.propagate_abs, ``FirstOrder.lag_cost] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
