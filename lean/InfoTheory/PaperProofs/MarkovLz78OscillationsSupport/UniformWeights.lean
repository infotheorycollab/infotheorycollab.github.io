import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FourierWeights
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Uniform bounds for the small-span Fourier weights

An entrywise lower bound on the transition probabilities gives explicit bounds
on the entropy rate, the normalized fundamental column and the Fourier weights.
-/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations.PosMarkov

variable {s : ℕ} (M : PosMarkov s)

private theorem entry_add_eps_le_one (i j : Fin s) : M.P i j + M.eps ≤ 1 := by
  have hs := M.hs
  obtain ⟨k, hk⟩ : ∃ k : Fin s, k ≠ j := by
    by_cases hj : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, M.s_pos⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := M.P i) (Finset.subset_univ ({j, k} : Finset (Fin s)))
    (fun l _ _ => (M.pos i l).le)
  rw [Finset.sum_pair hk.symm, M.row_sum] at h
  linarith [M.eps_le i k]

theorem pMax_add_eps_le_one : M.pMax + M.eps ≤ 1 := by
  have h : M.pMax ≤ 1 - M.eps := by
    unfold pMax
    apply Finset.sup'_le
    exact fun ij _ => le_sub_iff_add_le.mpr (M.entry_add_eps_le_one ij.1 ij.2)
  linarith

private theorem probVec_le_one {t : Fin s → ℝ} (ht : IsProbVec t) (i : Fin s) :
    t i ≤ 1 := by
  rw [← ht.2]
  exact Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)

private theorem rowEntropy_bounds {e : ℝ} (he : 0 < e) (hE : e ≤ M.eps) (i : Fin s) :
    e ≤ M.rowEntropy i ∧ M.rowEntropy i ≤ -Real.log e := by
  have hcost (j : Fin s) : e ≤ M.cost i j ∧ M.cost i j ≤ -Real.log e := by
    unfold cost
    have hlow := Real.log_le_sub_one_of_pos (M.pos i j)
    have hup := Real.log_le_log he (hE.trans (M.eps_le i j))
    exact ⟨by linarith [M.entry_add_eps_le_one i j], neg_le_neg hup⟩
  have hsum_low := Finset.sum_le_sum (s := Finset.univ)
    (f := fun j => M.P i j * e)
    (g := fun j => M.P i j * M.cost i j)
    (fun j _ => mul_le_mul_of_nonneg_left (hcost j).1 (M.pos i j).le)
  have hsum_high := Finset.sum_le_sum (s := Finset.univ)
    (f := fun j => M.P i j * M.cost i j)
    (g := fun j => M.P i j * (-Real.log e))
    (fun j _ => mul_le_mul_of_nonneg_left (hcost j).2 (M.pos i j).le)
  rw [← Finset.sum_mul, M.row_sum, one_mul] at hsum_low hsum_high
  exact ⟨hsum_low, hsum_high⟩

theorem entropyRate_bounds {e : ℝ} (he : 0 < e) (hE : e ≤ M.eps) :
    e ≤ M.entropyRate ∧ M.entropyRate ≤ -Real.log e := by
  unfold entropyRate
  constructor
  · calc
      e = ∑ i, M.pi i * e := by rw [← Finset.sum_mul, M.pi_isProbVec.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (M.rowEntropy_bounds he hE i).1 (M.pi_pos i).le
  · calc
      _ ≤ ∑ i, M.pi i * (-Real.log e) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (M.rowEntropy_bounds he hE i).2 (M.pi_pos i).le
      _ = _ := by rw [← Finset.sum_mul, M.pi_isProbVec.2, one_mul]

theorem abs_fundCol_le {e : ℝ} (he : 0 < e) (hE : e ≤ M.eps) (i : Fin s) :
    |M.fundCol i| ≤ (1 + (-Real.log e) / e) / e := by
  let B := Finset.univ.sup' M.univ_nonempty (fun j => |M.fundCol j|)
  have hB (j : Fin s) : |M.fundCol j| ≤ B :=
    Finset.le_sup' (fun j => |M.fundCol j|) (Finset.mem_univ j)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' M.univ_nonempty (fun j => |M.fundCol j|)
  have hnonneg (k : Fin s) : 0 ≤ M.P j k - e * M.pi k := by
    have h := mul_le_of_le_one_right he.le (probVec_le_one M.pi_isProbVec k)
    linarith [hE.trans (M.eps_le j k)]
  have hrow : ∑ k, (M.P j k - e * M.pi k) = 1 - e := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, M.row_sum, M.pi_isProbVec.2, mul_one]
  have hcenter :
      ∑ k, (M.P j k - e * M.pi k) * M.fundCol k = M.mulVec M.fundCol j := by
    simp_rw [sub_mul, mul_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, M.pi_dot_fundCol, mul_zero, sub_zero]
    rfl
  have hm : |M.mulVec M.fundCol j| ≤ (1 - e) * B := by
    rw [← hcenter, ← hrow, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (hnonneg k)]
    exact mul_le_mul_of_nonneg_left (hB k) (hnonneg k)
  have hh := M.entropyRate_bounds he hE
  have he' := M.rowEntropy_bounds he hE j
  have hr : M.rowEntropy j / M.entropyRate ≤ (-Real.log e) / e :=
    div_le_div₀ (he.le.trans (he'.1.trans he'.2)) he'.2 he hh.1
  have hqr : 0 ≤ M.rowEntropy j / M.entropyRate :=
    div_nonneg (M.rowEntropy_pos j).le M.entropyRate_pos.le
  have hf : M.fundCol j = (1 - M.rowEntropy j / M.entropyRate) + M.mulVec M.fundCol j := by
    linarith [M.fundCol_eq j]
  have hmax : B ≤ 1 + (-Real.log e) / e + (1 - e) * B := by
    change Finset.univ.sup' M.univ_nonempty (fun j => |M.fundCol j|) ≤ _
    rw [hj, hf]
    calc
      _ ≤ |1 - M.rowEntropy j / M.entropyRate| + |M.mulVec M.fundCol j| := abs_add_le _ _
      _ ≤ _ := add_le_add (abs_le.mpr ⟨by linarith, by linarith [hqr]⟩) hm
  have hdivision : B ≤ (1 + (-Real.log e) / e) / e := by
    apply (le_div_iff₀ he).2
    linarith
  exact (hB i).trans hdivision

private theorem matInfNorm_matP_le_one : M.matInfNorm M.matP ≤ 1 := by
  rw [M.matInfNorm_le_iff]
  intro i
  simpa only [matP, Matrix.of_apply, abs_of_nonneg (M.pos i _).le] using (M.row_sum i).le

private theorem matInfNorm_matP_sub_one_le : M.matInfNorm (M.matP - 1) ≤ 2 := by
  have hneg : M.matInfNorm (-1 : Matrix (Fin s) (Fin s) ℝ) = 1 := by
    simpa only [matInfNorm, Matrix.neg_apply, abs_neg] using M.matInfNorm_one
  rw [sub_eq_add_neg]
  exact (M.matInfNorm_add_le _ _).trans (by linarith [M.matInfNorm_matP_le_one])

/-- A positive common transition floor bounds the separate depth and
mark Fourier weights before any harmonic alignment. -/
theorem uniform_fourier_coordinate_weights {e : ℝ} (he : 0 < e) (heM : e ≤ M.eps) :
    let U := Real.exp (1 / e ^ 2)
    let V := Real.exp (1 / e)
    (∀ j, |M.alphaWeight j| ≤ U * V) ∧
    (∀ j r, |M.betaWeight j r| ≤ U * (2 * V) / e) := by
  intro U V
  have hp : e ≤ 1 - M.pMax := by linarith [M.pMax_add_eps_le_one]
  have hh := M.entropyRate_bounds he heM
  have hU : M.matInfNorm M.prodU ≤ U := by
    refine M.matInfNorm_prodU_le.trans (Real.exp_le_exp.mpr ?_)
    exact div_le_div₀ zero_le_one M.pMax_lt_one.le (pow_pos he _)
      (pow_le_pow_left₀ he.le hp _)
  have hV : M.matInfNorm M.prodUInv ≤ V := by
    exact M.matInfNorm_prodUInv_le.trans
      (Real.exp_le_exp.mpr (div_le_div₀ zero_le_one M.pMax_lt_one.le he hp))
  have hw (j : Fin s) : |M.weightW j| ≤ U := by
    rw [abs_of_nonneg (M.weightW_pos j).le, weightW]
    calc
      _ ≤ ∑ i, M.pi i * U := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans ((M.abs_entry_le_matInfNorm _ _ _).trans hU)) (M.pi_pos i).le
      _ = _ := by rw [← Finset.sum_mul, M.pi_isProbVec.2, one_mul]
  have hVG : M.matInfNorm M.matVG ≤ 2 * V := by
    have hm : M.matInfNorm ((M.matP - 1) * M.matP) ≤ 2 := by
      have h := mul_le_mul M.matInfNorm_matP_sub_one_le M.matInfNorm_matP_le_one
        (M.matInfNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      exact (M.matInfNorm_mul_le _ _).trans (by simpa using h)
    unfold matVG
    have h := mul_le_mul hV hm (M.matInfNorm_nonneg _) (Real.exp_pos _).le
    exact (M.matInfNorm_mul_le _ _).trans (by simpa [mul_comm] using h)
  have hα (j : Fin s) : |M.alphaWeight j| ≤ U * V := by
    rw [alphaWeight, abs_mul]
    exact mul_le_mul (hw j)
      (((Finset.abs_sum_le_sum_abs _ _).trans (M.sum_abs_le_matInfNorm _ j)).trans hV)
      (abs_nonneg _) (Real.exp_pos _).le
  have hβ (j r : Fin s) : |M.betaWeight j r| ≤ U * (2 * V) / e := by
    rw [betaWeight, abs_div, abs_of_pos M.entropyRate_pos, abs_mul]
    apply div_le_div₀ (by dsimp [U, V]; positivity) ?_ he hh.1
    exact mul_le_mul (hw j) ((M.abs_entry_le_matInfNorm _ _ _).trans hVG)
      (abs_nonneg _) (Real.exp_pos _).le
  exact ⟨hα, hβ⟩

/-- The uniform weight hypothesis used in the small-span estimate follows
from a uniform positive lower bound on transition probabilities. -/
theorem exists_uniform_fourier_weight_bound (s : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ W : ℝ, ∀ M : PosMarkov s, e ≤ M.eps → ∀ t : Fin s → ℝ, IsProbVec t →
      (∀ i, M.eps ≤ t i) →
      ∑ j : Fin s, |M.alphaWeight j +
        ∑ r : Fin s, M.betaWeight j r * (Real.log (t r) + M.entropyRate * M.fundCol r)| ≤ W := by
  let U := Real.exp (1 / e ^ 2)
  let V := Real.exp (1 / e)
  let L := -Real.log e
  let B := (1 + L / e) / e
  refine ⟨(s : ℝ) * (U * V + (s : ℝ) * (U * (2 * V) / e * (L + L * B))), ?_⟩
  intro M heM t ht hfloor
  have hh := M.entropyRate_bounds he heM
  have hL : 0 ≤ L := he.le.trans (hh.1.trans hh.2)
  have ⟨hα, hβ⟩ : (∀ j, |M.alphaWeight j| ≤ U * V) ∧
      (∀ j r, |M.betaWeight j r| ≤ U * (2 * V) / e) := M.uniform_fourier_coordinate_weights he heM
  have hcoord (r : Fin s) : |Real.log (t r) + M.entropyRate * M.fundCol r| ≤ L + L * B := by
    have hlog : |Real.log (t r)| ≤ L := by
      rw [abs_of_nonpos (Real.log_nonpos (ht.1 r) (probVec_le_one ht r))]
      exact neg_le_neg (Real.log_le_log he (heM.trans (hfloor r)))
    refine (abs_add_le _ _).trans (add_le_add hlog ?_)
    rw [abs_mul, abs_of_pos M.entropyRate_pos]
    exact mul_le_mul hh.2 (M.abs_fundCol_le he heM r) (abs_nonneg _) hL
  calc
    _ ≤ ∑ j : Fin s, (U * V + (s : ℝ) * (U * (2 * V) / e * (L + L * B))) := by
      refine Finset.sum_le_sum fun j _ => (abs_add_le _ _).trans (add_le_add (hα j) ?_)
      calc
        _ ≤ ∑ r : Fin s, |M.betaWeight j r *
          (Real.log (t r) + M.entropyRate * M.fundCol r)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin s, U * (2 * V) / e * (L + L * B) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hβ j r) (hcoord r) (abs_nonneg _) (by dsimp [U, V]; positivity)
        _ = _ := by simp [nsmul_eq_mul]
    _ = _ := by simp [nsmul_eq_mul, mul_add]

/-- A compact family of positive transition matrices has a uniform positive
lower bound on its entries. Compactness refers to the finite product topology
on the transition entries. -/
theorem exists_uniform_eps_of_isCompact {K : Set (PosMarkov s)}
    (hK : IsCompact (PosMarkov.P '' K)) :
    ∃ e : ℝ, 0 < e ∧ ∀ M ∈ K, e ≤ M.eps := by
  by_cases hne : K.Nonempty
  · obtain ⟨M₀, hM₀⟩ := hne
    let entryMin (P : Fin s → Fin s → ℝ) : ℝ :=
      Finset.univ.inf' M₀.univ_prod_nonempty (fun ij => P ij.1 ij.2)
    have hcont : Continuous entryMin :=
      Continuous.finset_inf'_apply M₀.univ_prod_nonempty
        (fun ij _ => (continuous_apply ij.2).comp (continuous_apply ij.1))
    have hne' : (PosMarkov.P '' K).Nonempty := ⟨M₀.P, M₀, hM₀, rfl⟩
    obtain ⟨_, ⟨Mmin, _, rfl⟩, hmin⟩ :=
      hK.exists_isMinOn hne' hcont.continuousOn
    exact ⟨Mmin.eps, Mmin.eps_pos, fun M hM => hmin ⟨M, hM, rfl⟩⟩
  · exact ⟨1, zero_lt_one, fun M hM => (hne ⟨M, hM⟩).elim⟩

end InfoTheory.PaperProofs.MarkovLz78Oscillations.PosMarkov
