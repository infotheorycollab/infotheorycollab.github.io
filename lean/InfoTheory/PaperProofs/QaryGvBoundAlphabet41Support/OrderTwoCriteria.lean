import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.JetExpurgation
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.MarginBounds
import Mathlib.Data.Fin.VecNotation

open Finset Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

noncomputable def firstPrefixMass (q : ℕ) (t δ : ℝ) : ℝ :=
  1 - 2 * t / q + (1 - δ) * 49 * t ^ 2 / (48 * q)

noncomputable def fullJetMass (q : ℕ) (t δ : ℝ) : ℝ :=
  (1 - δ) / q * ((q : ℝ) - 1 + (1 - t)^2 / ((50 - q : ℕ) : ℝ) + t^2 / 2352)

noncomputable def orderTwoCriticalDegree (q : ℕ) (h δ : ℝ) : ℝ :=
  13 / 6 - (Real.qaryEntropy q δ + h) / Real.log 49

/-- A negative scalar Laplace value certifies a strictly negative
right derivative at zero for the order-two phase. -/
theorem orderTwoDrift_of_negativePhase {a b c θ : ℝ} (hb : b ≤ 1) (hc : 0 ≤ c) (hcb : c ≤ b)
    (hθ : 0 < θ) (hneg : laplacePhase a b c θ < 0) : a < b + (49 / 48) * c := by
  let p : Fin 3 → ℝ := ![1 - b, b - c, c]
  let v (i : Fin 3) := i.val
  have hp (i : Fin 3) : 0 ≤ p i := by
    fin_cases i <;> simp [p, sub_nonneg.mpr hb, sub_nonneg.mpr hcb, hc]
  have hmass : ∑ i, p i = 1 := by simp [p, Fin.sum_univ_three] <;> ring
  have he : (∑ i, p i * ((v i : ℝ) + if v i = 2 then 1 / ((49 : ℝ) - 1) else 0)) =
      b + (49 / 48) * c := by
    norm_num [p, v, Fin.sum_univ_three] <;> ring
  have hfirst : (∑ i, if 1 ≤ v i then p i else 0) = b := by
    norm_num [p, v, Fin.sum_univ_three] <;> ring
  have hfull : (∑ i, if v i = 2 then p i else 0) = c := by
    norm_num [p, v, Fin.sum_univ_three]
  have hW := pairTilt_sum_eq_orderTwoLaplace p hmass v (fun i => by
    have hi := i.isLt
    dsimp [v]
    omega) θ
  rw [hfirst, hfull] at hW
  have hJ := pairTilt_expectation_lower (by norm_num : (1 : ℝ) < 49) hθ.le 2 v p hp hmass
  rw [he, hW] at hJ
  have hh := Real.log_le_log (Real.exp_pos _) hJ
  rw [Real.log_exp] at hh
  by_contra! hn
  have hprod := mul_nonneg (sub_nonneg.mpr hn) hθ.le
  unfold laplacePhase at hneg
  linarith

/-- Extend endpoint drift certificates throughout a closed interval, then
apply the exact Laplace rate implication at each relative distance. -/
theorem orderTwoInterval_from_endpointDrifts {q : ℕ} (hq : 2 ≤ q) {t h lo hi : ℝ}
    (hlo : lo ∈ Ioo 0 (1 - 1 / (q : ℝ))) (hhi : hi ∈ Ioo 0 (1 - 1 / (q : ℝ)))
    (hA₁ : 1 / 3 < orderTwoCriticalDegree q h hi)
    (hA₂ : orderTwoCriticalDegree q h lo < 2)
    (hE₀ : orderTwoCriticalDegree q h lo < firstPrefixMass q t lo + (49 / 48) * fullJetMass q t lo)
    (hE₁ : orderTwoCriticalDegree q h hi < firstPrefixMass q t hi + (49 / 48) * fullJetMass q t hi)
    (hcriterion : ∀ δ ∈ Ioo 0 (1 - 1 / (q : ℝ)), ∀ Δ θ : ℝ,
      0 < Δ → 0 < θ →
      orderTwoCriticalDegree q h δ + Δ * (Real.log q / Real.log 49) ∈ Set.Ioo (1/3) 2 →
      Δ * Real.log q * (1 + θ / Real.log 49) +
        laplacePhase (orderTwoCriticalDegree q h δ) (firstPrefixMass q t δ) (fullJetMass q t δ) θ < 0 →
      qaryGvRate q δ + Δ ≤ floorCodeRate q δ) :
    ∀ δ ∈ Icc lo hi, qaryGvRate q δ < floorCodeRate q δ := by
  intro δ hδ
  let E (d : ℝ) := firstPrefixMass q t d + (49 / 48) * fullJetMass q t d
  have hE (d : ℝ) : E d = E 0 + (E 1 - E 0) * d := by
    dsimp [E, firstPrefixMass, fullJetMass]
    ring
  have hL : 0 < Real.log 49 := Real.log_pos (by norm_num)
  have he₀ := hE₀
  have he₁ := hE₁
  change orderTwoCriticalDegree q h lo < E lo at he₀
  change orderTwoCriticalDegree q h hi < E hi at he₁
  rw [hE lo] at he₀
  rw [hE hi] at he₁
  have adm := admissibleDrift_of_endpoints (h := h) (e₀ := E 0) (e₁ := E 1 - E 0)
    hq hL hlo hhi hδ hA₁ hA₂ he₀ he₁
  change orderTwoCriticalDegree q h δ ∈ Set.Ioo (1/3) 2 ∧
    orderTwoCriticalDegree q h δ < E 0 + (E 1 - E 0) * δ at adm
  rw [← hE δ] at adm
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  obtain ⟨Δ, θ, hΔ, hθ, hab, hneg⟩ := laplaceCriterion_of_drift hq' hL adm.1 adm.2
  have hδ' : δ ∈ Ioo 0 (1 - 1 / (q : ℝ)) := ⟨hlo.1.trans_le hδ.1, hδ.2.trans_lt hhi.2⟩
  exact (lt_add_of_pos_right (qaryGvRate q δ) hΔ).trans_le (hcriterion δ hδ' Δ θ hΔ hθ hab hneg)

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
