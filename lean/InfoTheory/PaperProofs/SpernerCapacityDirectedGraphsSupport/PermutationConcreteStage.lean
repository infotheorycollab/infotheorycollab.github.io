import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStageTailBound
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStageArithmetic
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStageProbabilities
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationNeighborhoodMass
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.FullAlphabetLengthBounds

/-! The concrete step reducing residual maximum demand degree. -/

noncomputable section

open Filter InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs
open scoped Classical Topology

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- All orders and balances admit one common degree cutoff for the
concrete permutation-local-lemma reduction. -/
theorem permConcreteStage_data_exact :
    ∃ D : ℕ, ∀ {n d : ℕ} {p : ℝ} (T H : DiGraph (Fin n)),
      2 ≤ n → D < d → d ≤ 2 * (n - 1) → IsTournament T →
      1 / 2 ≤ p → p ≤ 3 / 4 → tournamentDirectionalBound T p →
      (∀ v, demandIncidentDegree H v ≤ d) →
      let k := coverStageLength p (d : ℝ)
      let t := coverStageThreshold p (d : ℝ)
      1 ≤ t ∧ 2 * t ≤ d ∧
        (t : ℝ) ≤ (d : ℝ) * p ^ k * (1 + 5 * (d : ℝ) ^ (-(1 / 8 : ℝ))) ∧
        (∀ v, permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v) ≤
          Real.exp (-(Real.sqrt (d : ℝ) / 2))) ∧
        (∀ a : HighDegreeAtomIndex k T H t,
          permClosedNhdMass (fun b : HighDegreeAtomIndex k T H t => b.2.1) a ≤ 1 / 2) := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp coverStageThreshold_bounds
  obtain ⟨b, hb⟩ := eventually_atTop.mp coverStage_star_tail_parameters
  obtain ⟨c, hc⟩ := eventually_atTop.mp coverStage_closed_mass
  let r := max a (max b c)
  let D := ⌈r⌉₊
  refine ⟨D, ?_⟩
  intro n d p T H hn hd hdN hT hp hp' hBalance hDeg
  have hr : r ≤ (d : ℝ) := (Nat.le_ceil r).trans (by exact_mod_cast hd.le)
  have ha' := (le_max_left a (max b c)).trans hr
  have hb' := (le_max_left b c).trans ((le_max_right a (max b c)).trans hr)
  have hc' := (le_max_right b c).trans ((le_max_right a (max b c)).trans hr)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hn0 : 0 < n := by omega
  have hOrd : (d : ℝ) / 2 ≤ (n : ℝ) - 1 := by
    have h : (d : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hdN
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at h
    linarith
  let k := coverStageLength p d
  let j := ⌊(d : ℝ) ^ (5 / 8 : ℝ)⌋₊
  let mu := (d : ℝ) * p ^ k
  let e := (d : ℝ) ^ (-(1 / 8 : ℝ))
  let t := ⌈mu * (1 + 4 * e)⌉₊
  let C := p * ((n : ℝ) - 1)
  let q := C / ((n - (j + 1) : ℕ) : ℝ)
  let δ := Real.exp (-(Real.sqrt (d : ℝ) / 2))
  obtain ⟨ht1, htU, htHalf⟩ := ha (d : ℝ) ha' p hp hp'
  obtain ⟨hDen, he0, he, hMu, hj, hNum, hTail⟩ := hb (d : ℝ) hb' p n hp hp' hOrd
  obtain ⟨hk, hMass⟩ := hc (d : ℝ) hc' p hp hp'
  change 1 ≤ t at ht1
  change (t : ℝ) ≤ mu * (1 + 5 * e) at htU
  change (t : ℝ) ≤ (d : ℝ) / 2 at htHalf
  change (1 + (k : ℝ)) * ((d : ℝ) + 1) ^ 2 * δ ≤ 1 / 4 at hMass
  change 1 ≤ k at hk
  change 0 < (n : ℝ) - (j : ℝ) - 1 at hDen
  change (d : ℝ) ^ (5 / 8 : ℝ) / 2 ≤ (j : ℝ) at hj
  change mu * (1 + 3 * e) ≤ (t : ℝ) - (j : ℝ) + 1 at hTail
  have hSize : j + 1 < n := by exact_mod_cast (show (j : ℝ) + 1 < n by linarith)
  have hjt : j ≤ t := by
    have hPos : 0 < mu * (1 + 3 * e) := mul_pos hMu (by positivity)
    have h : (j : ℝ) < (t : ℝ) + 1 := by linarith
    have hNat : j < t + 1 := by exact_mod_cast h
    omega
  have hQC : ((n - (j + 1) : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) - 1 := by
    rw [Nat.cast_sub hSize.le, Nat.cast_add, Nat.cast_one]
    ring
  have hTC : ((t + 1 - j : ℕ) : ℝ) = (t : ℝ) - (j : ℝ) + 1 := by
    rw [Nat.cast_sub (show j ≤ t + 1 by omega), Nat.cast_add, Nat.cast_one]
    ring
  have hC : 0 ≤ C := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    dsimp [C]
    exact mul_nonneg (by linarith) (by linarith)
  have hQ : 0 ≤ q := div_nonneg hC (Nat.cast_nonneg _)
  have hNum' : (d : ℝ) * q ^ k ≤ mu * (1 + e) := by simpa only [q, C, hQC] using hNum
  have hGlobal := coverStage_star_exp_bound (base := ((t + 1 - j : ℕ) : ℝ))
    hd0 (show e = _ from rfl) he hMu hQ hj hNum' (by rw [hTC]; exact hTail)
  have hLocal (v : Fin n) :
      ((demandIncidentDegree H v : ℝ) / ((t + 1 - j : ℕ) : ℝ)) ^ j * q ^ (k * j) ≤ δ := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (pow_nonneg hQ _)).trans hGlobal
    exact div_le_div_of_nonneg_right (by exact_mod_cast hDeg v) (Nat.cast_nonneg _)
  have hOut (v : Fin n) : ((Finset.univ.filter (T.edge v)).card : ℝ) ≤ C := (hBalance v).1
  have hIn (v : Fin n) : ((Finset.univ.filter (fun u => T.edge u v)).card : ℝ) ≤ C := (hBalance v).2
  have hTail' (v : Fin n) :
      permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v) ≤ δ :=
    (permProb_residual_degree_le hT (by omega) hjt hSize v hC hOut hIn).trans (hLocal v)
  have hJoint (v : Fin n) (i : Fin k) (x y : Fin n) :
      permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v ∧ π i x = y) ≤ δ / (n : ℝ) :=
    (permProb_residual_degree_and_image_le hT (by omega) hjt hSize v i x y hC hOut hIn).trans
      (div_le_div_of_nonneg_right (hLocal v) (Nat.cast_nonneg _))
  have hBudget : (1 + (k : ℝ)) * ((d + 1 : ℕ) : ℝ) ^ 2 * δ ≤ 1 / 4 := by
    simpa only [Nat.cast_add, Nat.cast_one] using hMass
  have hHalf : 2 * t ≤ d := by exact_mod_cast (show 2 * (t : ℝ) ≤ d by linarith)
  refine ⟨ht1, hHalf, htU, hTail', fun a => ?_⟩
  exact (highDegreeAtom_closedNhdMass_le T H hn0 hDeg a (Real.exp_pos _).le
    hTail' (fun v i x y _ => hJoint v i x y)).trans (by linarith only [hBudget])

/-- The exact stage parameters satisfy the reduction and local-lemma conditions. -/
theorem permConcreteStage_data :
    ∃ D : ℕ, ∀ {n d : ℕ} {p : ℝ} (T H : DiGraph (Fin n)),
      2 ≤ n → D < d → d ≤ 2 * (n - 1) → IsTournament T →
      1 / 2 ≤ p → p ≤ 3 / 4 → tournamentDirectionalBound T p →
      (∀ v, demandIncidentDegree H v ≤ d) →
      ∃ k t : ℕ, 1 ≤ t ∧ 2 * t ≤ d ∧
        (t : ℝ) ≤ (d : ℝ) * p ^ k * (1 + 5 * (d : ℝ) ^ (-(1 / 8 : ℝ))) ∧
        (∀ v, permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v) ≤
          Real.exp (-(Real.sqrt (d : ℝ) / 2))) ∧
        (∀ a : HighDegreeAtomIndex k T H t,
          permClosedNhdMass (fun b : HighDegreeAtomIndex k T H t => b.2.1) a ≤ 1 / 2) := by
  obtain ⟨D, hD⟩ := permConcreteStage_data_exact
  refine ⟨D, ?_⟩
  intro n d p T H hn hd hdN hT hp hp' hBalance hDeg
  exact ⟨coverStageLength p (d : ℝ), coverStageThreshold p (d : ℝ),
    hD T H hn hd hdN hT hp hp' hBalance hDeg⟩

/-- The concrete canonical family yields a stage shortening the demand degree. -/
theorem permConcreteStage (hLLL : HarrisSrinivasanLLLInput.{0}) :
    ∃ D : ℕ, ∀ {n d : ℕ} {p : ℝ} (T H : DiGraph (Fin n)),
      2 ≤ n → D < d → d ≤ 2 * (n - 1) → IsTournament T →
      1 / 2 ≤ p → p ≤ 3 / 4 → tournamentDirectionalBound T p →
      (∀ v, demandIncidentDegree H v ≤ d) →
      ∃ k t : ℕ, 1 ≤ t ∧ 2 * t ≤ d ∧
        (t : ℝ) ≤ (d : ℝ) * p ^ k * (1 + 5 * (d : ℝ) ^ (-(1 / 8 : ℝ))) ∧
        ∃ π : Fin k → Equiv.Perm (Fin n), ∀ v, demandIncidentDegree (residualDemand T H π) v ≤ t := by
  obtain ⟨D, hD⟩ := permConcreteStage_data
  refine ⟨D, fun T H hn hd hDegree hT hp hp' hBalance hH => ?_⟩
  obtain ⟨k, t, ht1, hHalf, hBudget, _, hMass⟩ := hD T H hn hd hDegree hT hp hp' hBalance hH
  obtain ⟨π, hπ⟩ := perm_stage_of_atom_mass hLLL T H hMass
  exact ⟨k, t, ht1, hHalf, hBudget, π, fun v => (hπ v).le⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
