import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowReweighting
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanResults

/-! A single neighborhood where every optimizing flow, evaluated at any
nearby arrival parameter, obeys common exponential output bounds. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The local estimates of Lemma 2 apply simultaneously to every optimizing
flow and every evaluation parameter in a closed neighborhood of an interior
arrival probability. -/
theorem exists_optimalFlow_local_output_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (a b K B d : ℝ), 0 < a ∧ a < q ∧ q < b ∧ b < 1 ∧
      0 < K ∧ 0 < B ∧ 0 < d ∧
      ∀ {q₀ s : ℝ}, q₀ ∈ Set.Icc a b → s ∈ Set.Icc a b →
        ∀ F : DAGFlow q₀, F.FiniteMean → F.rate = capNats q₀ →
          ∀ j : ℕ, 1 ≤ j →
            K⁻¹ * Real.exp (-B * (j : ℝ)) ≤ (F.atParameter s).outP j ∧
              (F.atParameter s).outP j ≤ K * Real.exp (-d * (j : ℝ)) := by
  let q₁ := q / 2
  let q₂ := (1 + q) / 2
  have h₁ : 0 < q₁ := by dsimp [q₁]; linarith
  have h₂ : q₂ < 1 := by dsimp [q₂]; linarith
  have hq₁ : q₁ < q := by dsimp [q₁]; linarith
  have hq₂ : q < q₂ := by dsimp [q₂]; linarith
  obtain ⟨K₀, d₀, hK₀, hd₀, hBase⟩ :=
    lemma2_uniform_exponential_bounds h₁ (hq₁.trans hq₂).le h₂
  let η := d₀ / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have hηd : η < d₀ / 2 := by dsimp [η]; linarith
  obtain ⟨K, hK, hNearby⟩ := reweighted_output_exponential_bounds h₁ h₂ hK₀ hηd
  have hCont : ContinuousAt (fun s : ℝ => Real.log (1 - s)) q :=
    (Real.continuousAt_log (sub_pos.mpr hq1).ne').comp ((continuous_const.sub continuous_id).continuousAt)
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.mp hCont (η / 2) (by positivity)
  let w := min (δ / 2) (min ((q - q₁) / 2) ((q₂ - q) / 2))
  have hw : 0 < w := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hw₁ : w ≤ (q - q₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hw₂ : w ≤ (q₂ - q) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hwδ : w < δ := (min_le_left _ _).trans_lt (by linarith)
  have hLog (s : ℝ) (hs : s ∈ Set.Icc (q - w) (q + w)) :
      |Real.log (1 - s) - Real.log (1 - q)| < η / 2 := by
    have hdist : dist s q < δ := by
      rw [Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans_lt hwδ
    simpa only [Real.dist_eq] using hNear hdist
  refine ⟨q - w, q + w, K, Real.log 2 + η, d₀ / 2, by linarith, by linarith, by linarith,
    by linarith, hK, add_pos (Real.log_pos (by norm_num)) hη, by positivity, ?_⟩
  intro q₀ s hq₀ hs F hF hR
  have hq₀l : q₁ ≤ q₀ := by linarith [hq₀.1]
  have hq₀u : q₀ ≤ q₂ := by linarith [hq₀.2]
  have hsl : q₁ ≤ s := by linarith [hs.1]
  have hsu : s ≤ q₂ := by linarith [hs.2]
  have hGap : |Real.log (1 - s) - Real.log (1 - q₀)| ≤ η := by
    have h := abs_sub_le (Real.log (1 - s)) (Real.log (1 - q)) (Real.log (1 - q₀))
    rw [abs_sub_comm (Real.log (1 - q)) (Real.log (1 - q₀))] at h
    linarith [hLog s hs, hLog q₀ hq₀]
  have hq₀0 := h₁.trans_le hq₀l
  have hq₀1 := hq₀u.trans_lt h₂
  have hm := zero_lt_one.trans_le ((F.toDistN hq₀0 hq₀1).mean_ge_one hF)
  have hOpt : lagrangian q₀ F = 0 := sub_eq_zero.mpr ((div_eq_iff hm.ne').mp hR)
  obtain ⟨P, _, _, hUnique, hPos, hZ, _, _, _, _, _, hSlack, _, hTight, _, _, _, _⟩ :=
    lemma1_optimal_bellman_potential hq₀0 hq₀1
  let V := bellmanV q₀ (zPotential (capNats q₀) P.outP)
  have hp : F.outP = P.outP := funext (hUnique F hF hOpt)
  have hFBound := hBase q₀ hq₀l hq₀u F V hF hOpt
    (by simpa only [hp] using hPos) (by simpa only [hp] using hZ)
    (by simpa only [hp] using hSlack) (by simpa only [hp] using hTight F hF hOpt)
  exact (hNearby hq₀l hq₀u hsl hsu hGap F hFBound).1

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``exists_optimalFlow_local_output_bounds
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "exists_optimalFlow_local_output_bounds depends on disallowed axioms: {extra}"
