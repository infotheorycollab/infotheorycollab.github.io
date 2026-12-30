import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.OccurrenceMaskEntropy
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.SpernerCodeProduct

/-! The fixed-length log-rate drop in Step 1 of Theorem 5, with the exact expected
logarithmic correction from short Sperner codes after deletion. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory

/-- Fixed-length log-rate deletion drops are bounded by the occurrence-mask entropy,
minus the conditional rate of reinserting the omitted coordinates. -/
theorem zk_occurrence_mask_bound {V : Type*} [Fintype V] (D : DiGraph V) (v : V)
    [Nonempty {u : V // u ≠ v}] {k : ℕ} (hk : 1 ≤ k) (C : Finset (Fin k → V))
    (hC : IsSpernerCode D k C) (hCne : C.Nonempty) (hCmax : C.card = spernerMaxCode D k) :
    let freq (x : Fin k → V) := Finset.univ.filter (fun i : Fin k => x i = v)
    let q (S : Finset (Fin k)) := ((C.filter (fun x => freq x = S)).card : ℝ) / (C.card : ℝ)
    let p := (∑ S, q S * (S.card : ℝ)) / (k : ℝ)
    let Δ := spernerLogRate D k - spernerLogRate (deleteVertex D v) k
    0 ≤ Δ ∧ Δ ≤ binaryEntropyNat p ∧
      Δ ≤ binaryEntropyNat p - (∑ S, q S * Real.log (spernerMaxCode (deleteVertex D v) S.card : ℝ)) / k := by
  intro freq q p Δ
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hCR : 0 < (C.card : ℝ) := by exact_mod_cast hCne.card_pos
  let c (S : Finset (Fin k)) := (C.filter (fun x => freq x = S)).card
  let W (r : ℕ) : ℝ := spernerMaxCode (deleteVertex D v) r
  have hW1 (r) : 1 ≤ W r := by
    dsimp only [W]
    exact_mod_cast one_le_spernerMaxCode (deleteVertex D v) r
  have hWpos (r) : 0 < W r := zero_lt_one.trans_le (hW1 r)
  have hc : ∑ S, c S = C.card :=
    (Finset.card_eq_sum_card_fiberwise (f := freq) (s := C) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hq (S) : 0 ≤ q S := by dsimp [q]; positivity
  have hq1 : ∑ S, q S = 1 := by
    change (∑ S, (c S : ℝ) / (C.card : ℝ)) = 1
    rw [← Finset.sum_div, ← Nat.cast_sum, hc, div_self hCR.ne']
  have hp : 0 ≤ p := div_nonneg (Finset.sum_nonneg fun S _ => by positivity [hq S]) hkR.le
  have hp' : p ≤ 1 := by
    change (∑ S, q S * (S.card : ℝ)) / (k : ℝ) ≤ 1
    rw [div_le_one hkR]
    calc
      _ ≤ ∑ S, q S * (k : ℝ) := by
        apply Finset.sum_le_sum
        intro S _
        refine mul_le_mul_of_nonneg_left ?_ (hq S)
        exact_mod_cast (show S.card ≤ k by simpa only [Fintype.card_fin] using Finset.card_le_univ S)
      _ = _ := by rw [← Finset.sum_mul, hq1, one_mul]
  have hmean : ∑ S, (c S : ℝ) * (S.card : ℝ) = (k : ℝ) * (C.card : ℝ) * p := by
    dsimp only [p]
    rw [show (k : ℝ) * (C.card : ℝ) * ((∑ S, q S * (S.card : ℝ)) / (k : ℝ)) =
      (∑ S, q S * (S.card : ℝ)) * (C.card : ℝ) by field_simp [hkR.ne'] <;> ring,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S _
    change _ = (c S : ℝ) / (C.card : ℝ) * (S.card : ℝ) * (C.card : ℝ)
    field_simp [hCR.ne']
  have hc_log := occurrenceMask_log_card_le hCne.card_pos c hc hp hp' hmean
  have hcap (S : Finset (Fin k)) (hS : 0 < c S) : Real.log (c S : ℝ) ≤ Real.log (W k) - Real.log (W S.card) := by
    have hle : (c S : ℝ) ≤ W (k - S.card) := by
      dsimp only [W, c, freq]
      exact_mod_cast fiber_card_le_spernerMaxCode_deleteVertex D v k C hC S
    have hcard : S.card ≤ k := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
    have hmul := spernerMaxCode_supermult (deleteVertex D v) (k - S.card) S.card
    rw [Nat.sub_add_cancel hcard] at hmul
    have hmulR : W (k - S.card) * W S.card ≤ W k := by
      dsimp only [W]
      exact_mod_cast hmul
    have hbound := mul_le_mul_of_nonneg_right hle (hWpos S.card).le
    have hS' : (0 : ℝ) < (c S : ℝ) := by exact_mod_cast hS
    have hlog := Real.log_le_log (mul_pos hS' (hWpos S.card)) (hbound.trans hmulR)
    rw [Real.log_mul hS'.ne' (hWpos S.card).ne'] at hlog
    linarith
  have hsum : ∑ S, q S * Real.log (c S : ℝ) ≤
      Real.log (W k) - ∑ S, q S * Real.log (W S.card) := by
    rw [← one_mul (Real.log (W k)), ← hq1, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro S _
    rw [← mul_sub]
    by_cases hzero : c S = 0
    · have : q S = 0 := by
        change (c S : ℝ) / (C.card : ℝ) = 0
        simp [hzero]
      simp [this]
    · exact mul_le_mul_of_nonneg_left (hcap S (Nat.pos_of_ne_zero hzero)) (hq S)
  have hlog_nonneg : 0 ≤ ∑ S, q S * Real.log (W S.card) :=
    Finset.sum_nonneg fun S _ => mul_nonneg (hq S) (Real.log_nonneg (hW1 _))
  have hupper : Δ ≤ binaryEntropyNat p - (∑ S, q S * Real.log (W S.card)) / (k : ℝ) := by
    change Real.log (spernerMaxCode D k : ℝ) / (k : ℝ) - Real.log (W k) / (k : ℝ) ≤ _
    rw [← sub_div]
    have hRewrite : binaryEntropyNat p - (∑ S, q S * Real.log (W S.card)) / (k : ℝ) =
        ((k : ℝ) * binaryEntropyNat p - ∑ S, q S * Real.log (W S.card)) / (k : ℝ) := by
      rw [sub_div, mul_div_cancel_left₀ _ hkR.ne']
    rw [hRewrite, div_le_div_iff_of_pos_right hkR, ← hCmax]
    linarith
  refine ⟨?_, hupper.trans (sub_le_self _ (div_nonneg hlog_nonneg hkR.le)), hupper⟩
  change 0 ≤ Real.log (spernerMaxCode D k : ℝ) / (k : ℝ) - Real.log (W k) / (k : ℝ)
  apply sub_nonneg.mpr
  apply div_le_div_of_nonneg_right _ hkR.le
  refine Real.log_le_log (hWpos k) ?_
  dsimp only [W]
  exact_mod_cast spernerMaxCode_deleteVertex_le D v k

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
