import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.HKRegion

/-!
# High-power limits of the capacity function and the slackness argument
-/

noncomputable section
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open Real Set Filter Topology
open InfoTheory.Known.Certificates.GaussianInterferenceChannel (cap cap_mono cap_nonneg cap_zero)

/-- `½ log₂ P`. -/
def Lp (P : ℝ) : ℝ := 1 / 2 * log2 P

lemma Lp_tendsto : Tendsto Lp atTop atTop := by
  have : Lp = fun P => 1 / 2 * (log P / log 2) := rfl
  rw [this]
  exact (tendsto_log_atTop.atTop_div_const l2).const_mul_atTop (by norm_num)

lemma log2_cont {x : ℝ} (hx : 0 < x) : ContinuousAt log2 x := by
  have : log2 = fun y => log y / log 2 := rfl
  rw [this]; exact (continuousAt_log hx.ne').div_const _

lemma inv_lim (c : ℝ) : Tendsto (fun P : ℝ => c / P) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

/-- A full-power term grows like `½ log₂ P`. -/
lemma cap_grow {α N : ℝ} (β : ℝ) (hα : 0 < α) (hN : 0 < N) :
    Tendsto (fun P => cap ((α * P + β) / N) - Lp P) atTop (𝓝 (1 / 2 * log2 (α / N))) := by
  have k : Tendsto (fun P : ℝ => α / N + (1 + β / N) / P) atTop (𝓝 (α / N)) := by
    simpa using (tendsto_const_nhds (x := α / N)).add (inv_lim (1 + β / N))
  have q := ((log2_cont (div_pos hα hN)).tendsto.comp k).const_mul (1 / 2)
  refine q.congr' ?_
  filter_upwards [eventually_gt_atTop 0, k.eventually (lt_mem_nhds (div_pos hα hN))] with P hP hp
  have e : 1 + (α * P + β) / N = (α / N + (1 + β / N) / P) * P := by field_simp; ring
  simp only [Function.comp, cap, Lp]
  rw [e, log2_mul' hp hP]; ring

/-- A term whose noise also grows has a finite limit. -/
lemma cap_sat {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 < γ) :
    Tendsto (fun P => cap (α * P / (1 + γ * P))) atTop (𝓝 (cap (α / γ))) := by
  have k : Tendsto (fun P : ℝ => 1 + α / (γ + 1 / P)) atTop (𝓝 (1 + α / γ)) := by
    have : Tendsto (fun P : ℝ => γ + 1 / P) atTop (𝓝 γ) := by
      simpa using (tendsto_const_nhds (x := γ)).add (inv_lim 1)
    exact tendsto_const_nhds.add (tendsto_const_nhds.div this hγ.ne')
  have q := ((log2_cont (show 0 < 1 + α / γ by positivity)).tendsto.comp k).const_mul (1 / 2)
  refine q.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with P hP
  simp only [Function.comp, cap]
  congr 3
  field_simp
  ring

lemma cap_sub_Lp {x P : ℝ} (hx : 0 < x) (hP : 0 < P) :
    cap (x * P) = Lp P + 1 / 2 * log2 x + 1 / 2 * log2 (1 + 1 / (P * x)) := by
  have e : 1 + x * P = P * x * (1 + 1 / (P * x)) := by field_simp; ring
  unfold cap Lp
  rw [e, log2_mul' (by positivity) (by positivity), log2_mul' hP hx]; ring

/-- If `F - c L → ℓ` and `R - d L → r` with `d < c` then eventually `R ≤ F`. -/
lemma eventually_slack {F R : ℝ → ℝ} {c d l r : ℝ}
    (hF : Tendsto (fun P => F P - c * Lp P) atTop (𝓝 l))
    (hR : Tendsto (fun P => R P - d * Lp P) atTop (𝓝 r)) (h : d < c) :
    ∀ᶠ P in atTop, R P ≤ F P := by
  have k := (Lp_tendsto.const_mul_atTop (sub_pos.2 h)).atTop_add (hF.sub hR)
  filter_upwards [k.eventually_ge_atTop 0] with P hP
  linarith

/-- If the growth rates agree the constants decide. -/
lemma eventually_slack' {F R : ℝ → ℝ} {c l r : ℝ}
    (hF : Tendsto (fun P => F P - c * Lp P) atTop (𝓝 l))
    (hR : Tendsto (fun P => R P - c * Lp P) atTop (𝓝 r)) (h : r < l) :
    ∀ᶠ P in atTop, R P ≤ F P := by
  filter_upwards [(hF.sub hR).eventually (lt_mem_nhds (sub_pos.2 h))] with P hP
  linarith

/-- Averages with unit total weight of terms growing like `c L`. -/
lemma avg_grow {m : ℕ} {w : Fin m → ℝ} (hw1 : ∑ i, w i = 1) {f : Fin m → ℝ → ℝ} {l : Fin m → ℝ}
    {c : ℝ} (h : ∀ i, Tendsto (fun P => f i P - c * Lp P) atTop (𝓝 (l i))) :
    Tendsto (fun P => ∑ i, w i * f i P - c * Lp P) atTop (𝓝 (∑ i, w i * l i)) := by
  refine (tendsto_finsetSum Finset.univ fun i _ => (h i).const_mul (w i)).congr fun P => ?_
  have k : ∑ i, w i * (f i P - c * Lp P) = ∑ i, w i * f i P - ∑ i, w i * (c * Lp P) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [k, ← Finset.sum_mul, hw1, one_mul]

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end
