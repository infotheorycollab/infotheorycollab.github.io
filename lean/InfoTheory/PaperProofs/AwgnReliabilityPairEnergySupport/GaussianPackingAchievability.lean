import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianPackingUnion
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianMaximumLikelihood
import InfoTheory.Known.Certificates.AwgnReliabilityLowRate
import InfoTheory.PaperProofs.AwgnReliabilityFinite

/-! The finite-block AWGN exponent achieved by a spherical packing. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory InfoTheory.Known.GaussianChannel InfoTheory.Problems.AwgnReliabilityLowRate

/-- The true operational optimum error is bounded by the pair energy of
each spherical constellation. -/
theorem awgnMinError_le_pairEnergy {n M : ℕ} {P : ℝ} (hM : 1 ≤ M)
    {x : Fin M → Fin n → ℝ} (hx : IsSphericalCode n M P x) :
    (awgnMinError n M P).toReal ≤ pairEnergy x := by
  obtain ⟨C, hEnc, hBest⟩ := exists_awgn_likelihood_maximizing_code hM x
  have hPower : C.SatisfiesPower P := by
    intro m
    rw [hEnc]
    exact (hx m).le
  have hOpt : (awgnMinError n M P).toReal ≤ (awgnAvgErrorProb C 1).toReal :=
    ENNReal.toReal_mono (awgnAvgErrorProb_ne_top hM C 1) (sInf_le ⟨C, hPower, rfl⟩)
  simpa [hEnc] using hOpt.trans (awgn_maximizing_decoder_avg_union_bound C hBest)

private theorem awgnMinError_toReal_pos {n M : ℕ} {P : ℝ} (hM : 2 ≤ M) (hP : 0 ≤ P) :
    0 < (awgnMinError n M P).toReal := by
  have hFin : awgnMinError n M P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (InfoTheory.Known.Certificates.AwgnReliabilityLowRate.awgnMinError_le_one hP (by omega))
  have h := ENNReal.toReal_mono hFin
    (InfoTheory.PaperProofs.AwgnReliabilityFinite.awgnMinError_ge (n := n) (P := P) hM)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  exact (by positivity : 0 < (1 / 2 : ℝ) * Real.exp (-(4 * ((n : ℝ) * P) + 2))).trans_le h

private theorem unit_code_witness {n M : ℕ} (hn : 1 ≤ n) :
    ∃ v : Fin M → Fin n → ℝ, ∀ i, OnUnitSphere (v i) := by
  let e := (⟨0, by omega⟩ : Fin n)
  refine ⟨fun _ k => if k = e then 1 else 0, fun i => ?_⟩
  unfold OnUnitSphere sqNorm
  rw [Finset.sum_eq_single e]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- The pair-energy exponent is a finite-block lower bound on operational
AWGN reliability. -/
theorem union_bound_Gn_le_Fn {n : ℕ} {R P : ℝ} (hn : 1 ≤ n) (hR : 0 < R) (hP : 0 < P) :
    Gn n R P ≤ Fn n R P := by
  let M := Mn n R
  have hM : 2 ≤ M := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp hn hR
  obtain ⟨v, hv⟩ := unit_code_witness (M := M) hn
  let B := (n : ℝ) * P
  let x (i : Fin M) (k : Fin n) := Real.sqrt B * v i k
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hx : IsSphericalCode n M P x := by
    intro i
    have hvi : ∑ k, (v i k) ^ 2 = 1 := hv i
    unfold sqNorm x
    simp only [mul_pow, ← Finset.mul_sum, hvi, mul_one, Real.sq_sqrt hB, B]
  have hLe : (awgnMinError n M P).toReal ≤ Smin n M P := by
    unfold Smin
    refine le_csInf ⟨pairEnergy x, x, hx, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact awgnMinError_le_pairEnergy (by omega) hu
  have hp := awgnMinError_toReal_pos (n := n) hM hP.le
  unfold Gn Fn
  exact mul_le_mul_of_nonpos_left (Real.log_le_log hp hLe)
    (neg_nonpos.mpr (one_div_nonneg.mpr (Nat.cast_nonneg n)))

/-- The minimum-distance union bound with the exact ceiling message count
and the finite-block coefficient in the manuscript. -/
theorem packing_union_lb {n : ℕ} {R P : ℝ} (hn : 2 ≤ n) (hR : 0 < R) (hP : 0 < P) :
    Dn n R / 8 - R / P ≤ Fn n R P / P := by
  let M := Mn n R
  let B := (n : ℝ) * P
  let p := (awgnMinError n M P).toReal
  have hnPos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hB : 0 < B := mul_pos hnPos hP
  have hM : 2 ≤ M := InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp (by omega) hR
  have hMR : ((M - 1 : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) * R) := by
    have hCeil := Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * R)).le
    rw [Nat.cast_sub (by omega : 1 ≤ M)]
    change (Nat.ceil (Real.exp ((n : ℝ) * R)) : ℝ) - 1 ≤ _
    linarith
  have hLe (d : ℝ) (v : Fin M → Fin n → ℝ) (hv : ∀ i, OnUnitSphere (v i))
      (hd : ∀ i j, i ≠ j → d ≤ sqDist (v i) (v j)) :
      d ≤ 8 * (Fn n R P / P + R / P) := by
    let x (i : Fin M) (k : Fin n) := Real.sqrt B * v i k
    have hx : IsSphericalCode n M P x := by
      intro i
      have hvi : ∑ k, (v i k) ^ 2 = 1 := hv i
      unfold sqNorm x
      simp only [mul_pow, ← Finset.mul_sum, hvi, mul_one, Real.sq_sqrt hB.le, B]
    have hSep (i j : Fin M) (hij : i ≠ j) : B * d ≤ sqDist (x i) (x j) := by
      have hScale : sqDist (x i) (x j) = B * sqDist (v i) (v j) := by
        unfold sqDist x
        simp_rw [← mul_sub, mul_pow, ← Finset.mul_sum, Real.sq_sqrt hB.le]
      rw [hScale]
      exact mul_le_mul_of_nonneg_left (hd i j hij) hB.le
    let b := Real.exp (-(B * d) / 8)
    have hEnergy : pairEnergy x ≤ ((M - 1 : ℕ) : ℝ) * b := by
      unfold pairEnergy
      have hBound (i : Fin M) :
          (∑ j ∈ Finset.univ.erase i, Real.exp (-sqDist (x i) (x j) / 8)) ≤
            ((M - 1 : ℕ) : ℝ) * b := by
        calc
          _ ≤ ∑ _j ∈ Finset.univ.erase i, b :=
            Finset.sum_le_sum fun j hj => Real.exp_le_exp.mpr (by
              linarith [hSep i j (Finset.mem_erase.mp hj).1.symm])
          _ = _ := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hMPos : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      calc
        _ ≤ (1 / (M : ℝ)) * ∑ _i : Fin M, ((M - 1 : ℕ) : ℝ) * b :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hBound i) (by positivity)
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, one_div_mul_cancel hMPos, one_mul]
    have hProb : p ≤ Real.exp ((n : ℝ) * R - B * d / 8) := by
      have hExp : Real.exp ((n : ℝ) * R) * b = Real.exp ((n : ℝ) * R - B * d / 8) := by
        unfold b
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← hExp]
      exact (awgnMinError_le_pairEnergy (by omega) hx).trans
        (hEnergy.trans (mul_le_mul_of_nonneg_right hMR (by dsimp [b]; positivity)))
    have hLog := Real.log_le_log (awgnMinError_toReal_pos hM hP.le) hProb
    rw [Real.log_exp] at hLog
    change d ≤ 8 * (-(1 / (n : ℝ)) * Real.log p / P + R / P)
    field_simp [hnPos.ne', hP.ne']
    dsimp [B] at hLog
    nlinarith
  have hSup : Dn n R ≤ 8 * (Fn n R P / P + R / P) := by
    unfold Dn
    obtain ⟨v, hv⟩ := unit_code_witness (M := M) (by omega : 1 ≤ n)
    refine csSup_le ⟨0, v, hv, fun _ _ _ => sqDist_nonneg _ _⟩ ?_
    rintro d ⟨u, hu, hd⟩
    exact hLe d u hu hd
  linarith

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
