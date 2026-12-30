import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Opt

/-!
# Finite form of Theorem 1

If the finite branch conditions hold and every omitted sign of the candidate is nonnegative,
then the candidate `aP p*` is feasible, attains `J x`, and is the unique maximizer.
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Finset

section
variable {n w k : ℕ}

lemma pstar_sum (hs : Std n w k) : ∑ h ∈ range (k + 1), pstar n w k h = 1 := by
  have hk := hs.hk
  rw [Finset.sum_range_succ]
  have : ∑ h ∈ range k, pstar n w k h = pstar n w k 0 + pstar n w k 1 := by
    rw [← Finset.sum_range_add_sum_Ico _ (show 2 ≤ k by omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico 2 k) (fun i hi => by
      simp only [Finset.mem_Ico] at hi
      unfold pstar; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])]
    simp [Finset.sum_range_succ]
  rw [this]
  unfold pstar
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl,
    if_pos rfl]
  ring

/-- Hypotheses of the finite theorem: the branch conditions. -/
structure BranchOK (n w k : ℕ) : Prop where
  x_nonneg : 0 ≤ xc n w k
  y_nonneg : 0 ≤ yc n w k
  xy_le : xc n w k + yc n w k ≤ 1
  mixed : bc n w k < zc n w k → mc n w k < Ac n w k k / Gc n w k k

lemma pstar_nonneg (hs : Std n w k) (hb : BranchOK n w k) {h : ℕ} : 0 ≤ pstar n w k h := by
  unfold pstar
  split_ifs
  · exact hb.x_nonneg
  · exact hb.y_nonneg
  · linarith [hb.xy_le]
  · exact le_rfl

/-- Finite Theorem 1. -/
theorem finite_main (hI : InclusionExpansion) (hH : HahnExpansion) (hs : Std n w k)
    (hb : BranchOK n w k)
    (hA : ∀ s, s < k → 0 ≤ aP n w k (pstar n w k) s)
    (hB : ∀ j, k < j → j ≤ w → 0 ≤ Bt n w (aP n w k (pstar n w k)) j) :
    Feasible n w k (aP n w k (pstar n w k)) ∧
    Bt n w (aP n w k (pstar n w k)) 0 = Jb n w k * xc n w k ∧
    ∀ a, Feasible n w k a → Bt n w a 0 ≤ Jb n w k * xc n w k ∧
      (Bt n w a 0 = Jb n w k * xc n w k → ∀ s, s ≤ w → a s = aP n w k (pstar n w k) s) := by
  have hkw : k ≤ w := by have := hs.hkw; omega
  have hkw' : k < w := by have := hs.hkw; omega
  have hsum := pstar_sum hs
  have hJ : 0 < Jb n w k := by
    unfold Jb; exact div_pos (ch_pos (by have := hs.hn; omega)) (ch_pos hkw)
  refine ⟨⟨?_, ?_, hA, ?_⟩, ?_, ?_⟩
  · rw [aP_high hs.hn hkw' hsum hkw le_rfl, if_pos rfl]
  · intro s hks hsw
    rw [aP_high hs.hn hkw' hsum hks hsw.le, if_neg hsw.ne]
  · intro j hj1 hjw
    by_cases hjk : j ≤ k
    · rw [Bt_aP_low hI hH hs.hn hkw _ hjk]
      have := ee_pos (n := n) (w := w) (r := k) (i := j) hs.hn hjk hkw
      have := ch_pos hkw (a := w) (b := k)
      have := pstar_nonneg hs hb (h := k - j)
      positivity
    · exact hB j (by omega) hjw
  · rw [Bt_zero_eq hs.hn hkw, pv_aP hI hH hs.hn hkw _ le_rfl]
    unfold pstar; rw [if_pos rfl]
  · intro a ha
    set p := pv n w k a with hpdef
    have hp0 : ∀ h, h ≤ k → 0 ≤ p h := fun h hh => pv_nonneg hs.hn hkw ha hh
    have hp1 : ∑ h ∈ range (k + 1), p h = 1 := sum_pv hI hs.hn hkw ha
    have hrep : ∀ s, s ≤ w → a s = aP n w k p s := fun s hs' => feasible_eq_aP hI hs.hn hkw ha hs'
    have hBt : ∀ j, Bt n w a j = Bt n w (aP n w k p) j := by
      intro j; unfold Bt
      apply Finset.sum_congr rfl; intro s hs'; simp only [mem_range] at hs'
      rw [hrep s (by omega)]
    have hC := ch_pos hkw (a := w) (b := k)
    have hD := hs.D_ge
    have hCk2 := ch_pos (a := w) (b := k - 2) (by omega)
    have R1 : ∑ h ∈ range (k + 1), Ac n w k h * p h ≤ 1 := by
      have h1 := ha.nonneg (k - 2) (by have := hs.hk; omega)
      rw [hrep _ (by omega), row1 hI hs hp1] at h1
      have : 0 < Dr w k * ch w (k - 2) := by positivity
      by_contra hc; push_neg at hc
      have := mul_neg_of_pos_of_neg this (show 1 - ∑ h ∈ range (k + 1), Ac n w k h * p h < 0 by
        linarith)
      linarith
    have R2 : fc n w k ≤ ∑ h ∈ range (k + 1), Gc n w k h * p h := by
      have h1 := ha.transform (k + 1) (by omega) (by have := hs.hkw; omega)
      rw [hBt, row2 hI hH hs hp1] at h1
      have hc := cc_diag_pos (n := n) (w := w) (j := k + 1) hs.hn (by have := hs.hkw; omega)
      have : 0 < ch w k * cc n w (k + 1) (k + 1) := by positivity
      by_contra hc'; push_neg at hc'
      have := mul_neg_of_pos_of_neg this (show ∑ h ∈ range (k + 1), Gc n w k h * p h -
        fc n w k < 0 by linarith)
      linarith
    have R3 : 0 ≤ r2 w k - Hc n w k * r1 w k + ∑ h ∈ range (k + 1), Vc n w k h * p h := by
      have h1 := ha.transform (k + 2) (by omega) hs.hkw
      rw [hBt, row3 hI hH hs hp1] at h1
      have hc := cc_diag_pos (n := n) (w := w) (j := k + 2) hs.hn hs.hkw
      have : 0 < ch w k * cc n w (k + 2) (k + 2) := by positivity
      by_contra hc'; push_neg at hc'
      have := mul_neg_of_pos_of_neg this hc'
      linarith
    obtain ⟨hle, heq⟩ := simplex_opt hs hp0 hp1 R1 R2 R3 hb.mixed
    rw [Bt_zero_eq hs.hn hkw]
    refine ⟨mul_le_mul_of_nonneg_left hle hJ.le, fun hval => ?_⟩
    have hpk : p k = xc n w k := by
      have := mul_left_cancel₀ hJ.ne' hval
      exact this
    have hpp := heq hpk
    intro s hsw
    rw [hrep s hsw]
    unfold aP invB
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    unfold Mp
    split_ifs
    · unfold Mt
      congr 1
      apply Finset.sum_congr rfl
      intro h hh; simp only [mem_range] at hh
      rw [hpp h (by omega)]
    · rfl

end

end InfoTheory.PaperProofs.JohnsonLpTransition
