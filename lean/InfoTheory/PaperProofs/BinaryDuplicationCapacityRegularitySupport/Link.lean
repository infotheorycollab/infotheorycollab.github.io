import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Density

/-! # Link with the entropy-difference definition of the capacity -/

open scoped BigOperators ENNReal
open Finset Filter Topology

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

open InfoTheory.Problems.BinaryDuplicationChannel

variable {p : ℝ}

lemma negPLogP_nat {x : ℝ} (hx : 0 ≤ x) :
    InfoTheory.negPLogP x = -(x * Real.log x) / Real.log 2 := by
  unfold InfoTheory.negPLogP
  split_ifs with h
  · rw [le_antisymm h hx]; simp
  · unfold InfoTheory.log2
    first
      | ring
      | (rw [Real.logb]; ring)

/-- `H(S) - H(S|R) = I(P)`: the entropy difference per symbol equals the divergence-based rate. -/
theorem dupRate_eq (h0 : 0 < p) (h1 : p < 1) (P : PosIntDist) :
    dupRate p P = rate 0 p P / Real.log 2 := by
  have hq : 0 < 1 - p := by linarith
  have ho0 := out_nonneg h0 h1 P
  have ho1 : ∀ s, out p P s ≤ 1 := fun s =>
    le_hasSum (out_hasSum_one h0 h1 P) s fun _ _ => ho0 _
  have hfin := info_ne_top h0 h1 P
  choose h a1 a2 using bfun_row h0 h1
  -- conditional entropies grow at most linearly
  set X := 2 * Real.pi * Real.exp 1 * (p / (1 - p) ^ 2 + 1 / 12) with hX
  have hh0 : ∀ r, h r ≤ 0 := fun r => hasSum_le (fun j => mul_nonpos_of_nonneg_of_nonpos
    (W_nonneg h0 h1 r j) (Real.log_nonpos (W_nonneg h0 h1 r j)
      (InfoTheory.Known.Certificates.BinaryDuplicationChannel.dupRunTrans_le_one h0.le h1 r j)))
    (a1 r) hasSum_zero
  have hhX : ∀ r : ℕ, -h r ≤ X * ((r + 1 : ℕ) : ℝ) := by
    intro r
    have k1 := row_entropy_bound h0 h1 r (a1 r)
    have h5 : 0 < 2 * Real.pi * Real.exp 1 * (((r + 1 : ℕ) : ℝ) * p / (1 - p) ^ 2 + 1 / 12) := by
      positivity
    have h6 := Real.log_le_sub_one_of_pos h5
    have h7 : 2 * Real.pi * Real.exp 1 * (((r + 1 : ℕ) : ℝ) * p / (1 - p) ^ 2 + 1 / 12) ≤
        X * ((r + 1 : ℕ) : ℝ) := by
      have e : X * ((r + 1 : ℕ) : ℝ) - 2 * Real.pi * Real.exp 1 *
          (((r + 1 : ℕ) : ℝ) * p / (1 - p) ^ 2 + 1 / 12) =
          2 * Real.pi * Real.exp 1 * (1 / 12) * r := by rw [hX]; push_cast; ring
      have : 0 ≤ 2 * Real.pi * Real.exp 1 * (1 / 12) * (r : ℝ) := by positivity
      linarith
    have h8 : 0 ≤ X * ((r + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hHs : Summable fun r => P.pmf r * -h r :=
    Summable.of_nonneg_of_le (fun r => mul_nonneg (P.nonneg r) (by linarith [hh0 r]))
      (fun r => by
        have := mul_le_mul_of_nonneg_left (hhX r) (P.nonneg r)
        linarith) ((mean_hasSum P).summable.mul_left X)
  -- divergences
  have hterm : ∀ r, ENNReal.ofReal (P.pmf r) * D (W p r) (out p P) ≠ ⊤ := fun r =>
    ENNReal.ne_top_of_tsum_ne_top hfin r
  have hD : HasSum (fun r => P.pmf r * (D (W p r) (out p P)).toReal) (info p P).toReal := by
    have hs := ENNReal.summable_toReal hfin
    have h2 := hs.hasSum
    rw [← ENNReal.tsum_toReal_eq hterm] at h2
    refine h2.congr_fun fun r => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (P.nonneg r)]
  -- cross entropy of each charged row
  have hrow : ∀ r, HasSum (fun s => P.pmf r * W p r s * -Real.log (out p P s))
      (P.pmf r * (D (W p r) (out p P)).toReal + P.pmf r * -h r) := by
    intro r
    rcases (P.nonneg r).eq_or_lt with hr | hr
    · simp [← hr]
    have hDr : D (W p r) (out p P) ≠ ⊤ := by
      intro ht; apply hterm r
      rw [ht, ENNReal.mul_top]; simpa using hr
    have hpos : ∀ s, r ≤ s → 0 < out p P s := fun s hs =>
      lt_of_lt_of_le (mul_pos hr (W_pos h0 h1 hs)) (le_out h0 h1 P r s)
    have hk : ∀ s, kt (W p r s) (out p P s) = ENNReal.ofReal (klt (W p r s) (out p P s)) ∧
        0 ≤ klt (W p r s) (out p P s) := by
      intro s
      rcases (ho0 s).eq_or_lt with hz | hz
      · have : ¬ r ≤ s := fun hs => (hpos s hs).ne hz
        rw [W_zero (by omega), ← hz]; simp
      · exact ⟨kt_of_pos hz, klt_nonneg (W_nonneg h0 h1 r s) hz⟩
    have hDe : D (W p r) (out p P) = ∑' s, ENNReal.ofReal (klt (W p r s) (out p P s)) :=
      tsum_congr fun s => (hk s).1
    have hsum : HasSum (fun s => klt (W p r s) (out p P s)) (D (W p r) (out p P)).toReal := by
      have hs : Summable fun s => klt (W p r s) (out p P s) := by
        have := ENNReal.summable_toReal (hDe ▸ hDr)
        exact this.congr fun s => ENNReal.toReal_ofReal (hk s).2
      rw [hDe, ← ENNReal.ofReal_tsum_of_nonneg (fun s => (hk s).2) hs,
        ENNReal.toReal_ofReal (tsum_nonneg fun s => (hk s).2)]
      exact hs.hasSum
    have h3 := (((hsum.add (W_hasSum h0 h1 r)).sub (out_hasSum_one h0 h1 P)).sub (a1 r)).mul_left
      (P.pmf r)
    have e : P.pmf r * ((D (W p r) (out p P)).toReal + 1 - 1 - h r) =
        P.pmf r * (D (W p r) (out p P)).toReal + P.pmf r * -h r := by ring
    rw [e] at h3
    refine h3.congr_fun fun s => ?_
    unfold klt
    rcases (W_nonneg h0 h1 r s).eq_or_lt with hw | hw
    · rw [← hw]; simp
    · have hs : r ≤ s := by
        by_contra hs; rw [W_zero (by omega)] at hw; exact lt_irrefl _ hw
      rw [Real.log_div hw.ne' (hpos s hs).ne']; ring
  have hS := tonelli (G := fun r s => P.pmf r * W p r s * -Real.log (out p P s))
    (fun r s => mul_nonneg (mul_nonneg (P.nonneg r) (W_nonneg h0 h1 r s)) (by
      have := Real.log_nonpos (ho0 s) (ho1 s); linarith)) hrow
    (fun s => (out_hasSum p P s).mul_right _) (hD.add hHs.hasSum)
  -- translate
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have t1 : ∑' s, InfoTheory.negPLogP (∑' r, P.pmf r * dupRunTrans p r s) =
      ((info p P).toReal + ∑' r, P.pmf r * -h r) / Real.log 2 := by
    rw [← (hS.div_const (Real.log 2)).tsum_eq]
    refine tsum_congr fun s => ?_
    have : ∑' r, P.pmf r * dupRunTrans p r s = out p P s := (out_hasSum p P s).tsum_eq
    rw [this, negPLogP_nat (ho0 s)]; ring
  have t2 : ∑' r, P.pmf r * ∑' s, InfoTheory.negPLogP (dupRunTrans p r s) =
      (∑' r, P.pmf r * -h r) / Real.log 2 := by
    rw [← tsum_div_const]
    refine tsum_congr fun r => ?_
    have : ∑' s, InfoTheory.negPLogP (dupRunTrans p r s) = -h r / Real.log 2 := by
      rw [← ((a1 r).neg.div_const (Real.log 2)).tsum_eq]
      exact tsum_congr fun s => negPLogP_nat (W_nonneg h0 h1 r s)
    rw [this]; ring
  unfold dupRate rate
  dsimp only
  rw [t1, t2, add_zero]
  field_simp; ring

/-- **The capacity in bits is the nat capacity divided by `log 2`.** -/
theorem capacity_eq (h0 : 0 < p) (h1 : p < 1) :
    geometricDuplicationCapacity p = cap 0 p / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hset : {r : ℝ | ∃ P : PosIntDist, r = dupRate p P} =
      Set.range fun P => (Real.log 2)⁻¹ * rate 0 p P := by
    ext r; constructor
    · rintro ⟨P, rfl⟩; exact ⟨P, by rw [dupRate_eq h0 h1]; simp only; ring⟩
    · rintro ⟨P, rfl⟩; exact ⟨P, by rw [dupRate_eq h0 h1]; simp only; ring⟩
  unfold geometricDuplicationCapacity cap
  rw [hset]
  have := Real.mul_iSup_of_nonneg (inv_nonneg.2 hl2.le) (rate 0 p)
  rw [iSup, iSup] at this
  rw [← this]; ring

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity
