import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexInitializerGain

/-! One finite smoothing width suffices under a strict information gap. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Set Finset

private theorem gain_step {p x ε δ : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2))
    (hu : ∀ a ∈ Icc 0 x, ∀ b ∈ Icc 0 x, dist a b < δ → dist (gain p x a) (gain p x b) < ε)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ x) (hab : a < b) (hd : b-a < δ) :
    accumulated p x b - accumulated p x a ≤ (gain p x b + ε) * (b-a) := by
  obtain ⟨c,hc,hder⟩ := exists_hasDerivAt_eq_slope (accumulated p x) (gain p x) hab
    (fun t ht => (accumulated_deriv hp (ha.trans ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => accumulated_deriv hp (ha.trans ht.1.le))
  have hd' : dist c b < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
    linarith only [hd,hc.1]
  have hs := hu c ⟨ha.trans hc.1.le,hc.2.le.trans hb⟩ b ⟨ha.trans hab.le,hb⟩ hd'
  rw [Real.dist_eq, hder] at hs
  exact (div_le_iff₀ (sub_pos.mpr hab)).mp (by linarith [(abs_lt.mp hs).2])

theorem gain_mesh {p x ε : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (hx : 0 < x)
    (he : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧
      rowInformation p x ≤ (∑ j ∈ range s, gain p x (((j:ℝ)+1)*(x/s))) * (x/s) + ε*x := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (gain_continuous (x := x) hp)
  obtain ⟨δ,hd,hu'⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  obtain ⟨s,hs⟩ := exists_nat_gt (x/δ)
  have hs' := (div_pos hx hd).trans hs
  have hm : x/s < δ := (div_lt_iff₀ hs').mpr (by linarith [(div_lt_iff₀ hd).mp hs])
  have hend : (s:ℝ)*(x/s) = x := mul_div_cancel₀ _ hs'.ne'
  let t (j : ℕ) := (j:ℝ)*(x/s)
  have hstep (j) (hj : j ∈ range s) : accumulated p x (t (j+1)) - accumulated p x (t j) ≤
      (gain p x (((j:ℝ)+1)*(x/s)) + ε)*(x/s) := by
    have ht : t (j+1) - t j = x/s := by unfold t; push_cast; ring
    have hj' : t (j+1) ≤ x :=
      (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_iff.mpr (mem_range.mp hj) : ((j+1:ℕ):ℝ) ≤ s)
        (div_pos hx hs').le).trans hend.le
    have h := gain_step hp hu' (by unfold t; positivity : 0 ≤ t j) hj'
      (sub_pos.mp (ht.symm ▸ div_pos hx hs' : 0 < t (j+1) - t j)) (ht.trans_lt hm)
    rw [ht] at h
    simpa [t] using h
  refine ⟨s,by exact_mod_cast hs',?_⟩
  have h := sum_le_sum hstep
  rw [sum_range_sub (fun j => accumulated p x (t j)), ← sum_mul, sum_add_distrib,
    sum_const, card_range,nsmul_eq_mul] at h
  rw [show t 0 = 0 by simp [t],show t s = x from hend,accumulated_endpoints] at h
  apply h.trans
  rw [add_mul, mul_right_comm (s:ℝ), hend, mul_comm x ε]

theorem initializer_slack {p x β θ : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2))
    (hx : 0 < x) (hb : 0 < β) (hi : 1-θ < β*rowInformation p x) :
    ∃ s : ℕ, 0 < s ∧
      1-θ < β * ((∑ j ∈ range s, gain p x (((j:ℝ)+1)*(x/s))) * (x/s)) := by
  obtain ⟨ε,he,hε⟩ := exists_between (div_pos (sub_pos.mpr hi) (mul_pos hb hx))
  obtain ⟨s,hs,h⟩ := gain_mesh hp hx he
  exact ⟨s,hs,by linarith only [mul_le_mul_of_nonneg_left h hb.le,
    (lt_div_iff₀ (mul_pos hb hx)).mp hε]⟩

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``initializer_slack
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
