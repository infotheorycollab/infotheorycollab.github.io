import InfoTheory.Bridge.WynerZiv
import InfoTheory.PaperProofs.CascadeRateDistortionSupport.GaussianGridRates

/-! Finite Wyner--Ziv coding with a quantized additive Gaussian test channel. -/

noncomputable section

open MeasureTheory ProbabilityTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.CascadeRateDistortion
open scoped NNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- A finite source and side observation followed by a quantized Gaussian
test channel yield long Wyner--Ziv codes at any rate above the conditional
Gaussian reference bound. The distortion is measured in the prescribed
finite reconstruction alphabet. -/
theorem finite_wynerZiv_of_quantized_gaussian {X Y H : Type*}
    [Fintype X] [Fintype Y] [Fintype H] {K : ℕ} (hK : 0 < K)
    (P : ProbDist (X × Y)) (cost : Distortion X H)
    (sourceValue : X → ℝ) (sidePrediction : Y → ℝ)
    (q : ℝ → Fin K) (hq : Measurable q) {v : ℝ≥0} (hv : 0 < v)
    (g : Fin K → Y → H) {S rate ε : ℝ} (hS : 0 ≤ S) (hε : 0 < ε)
    (hRate : (1 / 2 : ℝ) * log2 (1 + S / (v : ℝ)) < rate)
    (hMoment : ∑ xy, P.pmf xy * (sourceValue xy.1 - sidePrediction xy.2) ^ 2 ≤ S) :
    let W (x : X) := cascadeGaussianQuantizedOutput q hq (sourceValue x) v
    let D := ∑ x : X, ∑ y : Y, ∑ a : Fin K, P.pmf (x, y) * (W x).pmf a * cost.dist x (g a y)
    ∃ N : ℕ, ∀ n ≥ N,
      let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * rate)))
      ∃ (enc : (Fin n → X) → Fin M) (dec : Fin M → (Fin n → Y) → (Fin n → H)),
        ∑ xy : Fin n → X × Y, (iidDist P n).pmf xy * blockDist cost
          (fun i => (xy i).1) (dec (enc (fun i => (xy i).1)) (fun i => (xy i).2)) ≤ D + ε := by
  classical
  intro W D
  let J := witnessDist P W g
  let Q := J.map (fun z => (z.1, z.2.1, z.2.2.1))
  have hMarg : Q.map (fun z => (z.1, z.2.1)) = P := by
    dsimp only [Q]
    rw [map_comp_eq]
    exact witnessDist_map_XY P W g
  have hMarkov : condMutualInfo (Q.map (fun z => (z.2.2, z.2.1, z.1))) = 0 := by
    dsimp only [Q]
    rw [map_comp_eq]
    exact witness_markov_UXY P W g
  have hCond : condMutualInfo (Q.map (fun z => (z.1, z.2.2, z.2.1))) < rate := by
    dsimp only [Q]
    rw [map_comp_eq]
    change condMutualInfo (J.map (fun z => (z.1, z.2.2.1, z.2.1))) < rate
    dsimp only [J]
    rw [cascade_witness_auxiliary_law P W g]
    exact (cascade_conditional_gaussian_quantized_rate P (fun x _ => sourceValue x)
      sidePrediction q hq hv hS hMoment).trans_lt hRate
  have hPmf (x : X) (y : Y) (a : Fin K) : Q.pmf (x, y, a) = P.pmf (x,y) * (W x).pmf a := by
    dsimp only [Q]
    rw [map_pmf_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single y, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp only [J, witnessDist_pmf, if_true, ← Finset.mul_sum,
          Finset.sum_ite_eq', Finset.mem_univ, mul_one]
      · intro u _ hu
        simp [hu]
      · simp
      · intro y' _ hy
        simp [hy]
      · simp
    · intro x' _ hx
      simp [hx]
    · simp
  have hDist : (∑ z : X × Y × Fin K, Q.pmf z * cost.dist z.1 (g z.2.2 z.2.1)) = D := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hPmf] <;> rfl
  simpa only [hDist] using
    wynerZiv_achievability_of_dist P cost hK Q (fun z => g z.1 z.2) hMarg hMarkov hCond hε

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
