import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrder
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrderEquiv
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ClosedBkm
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.UnassistedThreshold
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ZeroManifolds

/-!
# Fourth-Order Non-Commutative Obstruction and `p_*` Certification (Theorem 2 & Appendix A)

This module formalizes Theorem 2 (`thm:fourth-order`) and Appendix A of
`paper/depolarizing-side-channel-positivity/main.tex`:

1. The three transcendental fourth-order coefficients `Q2(p)`, `Q1(p)`, `Q0(p)` (Eqs. (18)–(20)),
   the discriminant `g(p) := 4 Q0(p) Q2(p) - Q1(p)^2`, and the exact Appendix A algebraic identity
   `c_B(β) - c_{E,orth}(β) - c_{E,off}(β) = Q2(p) β^2 + Q1(p) β + Q0(p)`.
2. Exact rational certification of `p_* ∈ [0.2355448120816156, 0.2355448120816157]` (Eq. (21)),
   `Q2(p) < 0` on `(p_ln, 1/4]`, `g(pStarLo) < 0`, `g(pStarHi) > 0`, and existence of a root
   `p_* ∈ [pStarLo, pStarHi]` with `max_β (Q2 β^2 + Q1 β + Q0) = -g(p)/(4 Q2(p)) > 0`.
3. The two-parameter separable two-qubit family `(σ_{ε_z,ε_x}, X_{ε_z,ε_x})` (Eq. (20)), the
   extended channels `id_R ⊗ D_p` (`depolRApply`) and `id_R ⊗ D_p^c` (`depolCompRApply`),
   depolarizing composition `D_q = D_r ∘ D_p` for `0 ≤ p ≤ q < 3/4`, and identical vanishing of
   `ΔJ(ε_z, ε_x; β)` on `{ε_x = 0} ∪ {ε_z = 0}` via Proposition 1 (`ZeroManifolds`).
4. Exact closed-form block evaluation (`J_B_closed`, `J_Eorth_closed`, `J_Eoff_closed`) and the
   exact fourth-order limit `ΔJ(ε, ε; β) / ε^4 → Q2(p) β^2 + Q1(p) β + Q0(p)` as `ε → 0⁺`,
   yielding strict positivity `ΔJ(ε, ε; β) > 0` for small `ε > 0` whenever `Q2(p) < 0` and
   `g(p) < 0`.
-/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix ComplexOrder BigOperators Kronecker
open MeasureTheory Filter Topology
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

/-! ### Section 1: Transcendental Coefficients `Q2`, `Q1`, `Q0` and Appendix A Algebra -/

/-- Fourth-order quadratic coefficient `Q_2(p) = 4 (η^2 - 2b - 2 L*(a,b)) = 4 F(p)` (Eq. (18)). -/
noncomputable def Q2 (p : ℝ) : ℝ := 4 * unassistedF p

/-- Fourth-order linear coefficient `Q_1(p)` (Eq. (19)). -/
noncomputable def Q1 (p : ℝ) : ℝ :=
  -(8 / 3 : ℝ) * (depolEta p ^ 2 - 2 * depolB p)
    - 32 * depolA p * depolB p * depolS p / depolEta p ^ 2
    + 16 * depolS p ^ 2 * logMeanStar (depolA p) (depolB p) / depolEta p ^ 2

/-- Fourth-order constant coefficient `Q_0(p)` (Eq. (20)). -/
noncomputable def Q0 (p : ℝ) : ℝ :=
  (4 / 5 : ℝ) * (depolEta p ^ 2 - 2 * depolB p)
    - 8 * depolS p ^ 4 * logMeanStar (depolA p) (depolB p) / depolEta p ^ 4
    + 16 * depolA p * depolB p * depolS p ^ 3 / depolEta p ^ 4
    + 16 * depolA p * depolB p * depolS p / (3 * depolEta p ^ 2)

/-- Discriminant `g(p) := 4 Q_0(p) Q_2(p) - Q_1(p)^2`. -/
noncomputable def discriminantG (p : ℝ) : ℝ := 4 * Q0 p * Q2 p - Q1 p ^ 2

/-- Appendix A receiver fourth-order coefficient `c_B(β)`. -/
noncomputable def cB_coeff (p β : ℝ) : ℝ :=
  depolEta p ^ 2 * (4 * β ^ 2 - 8 / 3 * β + 4 / 5)

/-- Appendix A environment orthogonal-block fourth-order coefficient `c_{E,orth}(β)`. -/
noncomputable def cE_orth_coeff (p β : ℝ) : ℝ :=
  2 * depolB p * (4 * β ^ 2 - 8 / 3 * β + 4 / 5)

/-- Appendix A environment non-orthogonal-block fourth-order coefficient `c_{E,off}(β)`. -/
noncomputable def cE_off_coeff (p β : ℝ) : ℝ :=
  8 * logMeanStar (depolA p) (depolB p) * (β - depolS p ^ 2 / depolEta p ^ 2) ^ 2
    + 32 * depolA p * depolB p * depolS p / depolEta p ^ 2 * β
    - 16 * depolA p * depolB p * depolS p ^ 3 / depolEta p ^ 4
    - 16 * depolA p * depolB p * depolS p / (3 * depolEta p ^ 2)

/-- **Appendix A exact algebraic recombination**:
`c_B(β) - c_{E,orth}(β) - c_{E,off}(β) = Q_2(p) β^2 + Q_1(p) β + Q_0(p)` for all `p ∈ (0, 3/4)`. -/
theorem fourth_order_coeff_eq {p : ℝ} (hp : p < 3 / 4) (β : ℝ) :
    cB_coeff p β - cE_orth_coeff p β - cE_off_coeff p β =
      Q2 p * β ^ 2 + Q1 p * β + Q0 p := by
  have hη : depolEta p ≠ 0 := by unfold depolEta; linarith
  unfold cB_coeff cE_orth_coeff cE_off_coeff Q2 Q1 Q0 unassistedF
  field_simp [hη]
  ring

/-- `Q_2(p) < 0` on `(p_ln, 1/4]` (Theorem 2, Part 2). -/
theorem Q2_neg_of_gt_pLn {p : ℝ} (hp1 : pLn < p) (hp2 : p ≤ 1 / 4) : Q2 p < 0 := by
  have hF : unassistedF p < 0 := by
    have hlt := unassistedF_strictAntiOn pLn_mem ⟨lt_trans pLn_mem.1 hp1, hp2⟩ hp1
    rwa [unassistedF_pLn] at hlt
  unfold Q2; linarith

/-- When `Q_2(p) < 0` and `g(p) < 0`, maximizing over `β` at `β* = -Q_1(p)/(2 Q_2(p))` gives
`Q_2(p) β*^2 + Q_1(p) β* + Q_0(p) = g(p)/(4 Q_2(p)) > 0`. -/
theorem max_quadratic_pos_of_discriminant_neg {p : ℝ} (hQ2 : Q2 p < 0) (hg : discriminantG p < 0) :
    let β := -Q1 p / (2 * Q2 p)
    Q2 p * β ^ 2 + Q1 p * β + Q0 p = discriminantG p / (4 * Q2 p) ∧
      0 < Q2 p * β ^ 2 + Q1 p * β + Q0 p := by
  dsimp only
  have hne : Q2 p ≠ 0 := hQ2.ne
  have heq : Q2 p * (-Q1 p / (2 * Q2 p)) ^ 2 + Q1 p * (-Q1 p / (2 * Q2 p)) + Q0 p =
      discriminantG p / (4 * Q2 p) := by
    unfold discriminantG; field_simp [hne]; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact div_pos_of_neg_of_neg hg (by linarith)

/-- Exact linearity of `discriminantG p` in `L*(a, b)`: the `L*(a, b)^2` terms cancel identically! -/
lemma discriminantG_linear_in_L {p : ℝ} (hp : p < 3 / 4) :
    let a := depolA p
    let b := depolB p
    let η := depolEta p
    let s := depolS p
    let L := logMeanStar a b
    let q20 := 4 * (η ^ 2 - 2 * b)
    let q10 := -(8 / 3 : ℝ) * (η ^ 2 - 2 * b) - 32 * a * b * s / η ^ 2
    let q00 := (4 / 5 : ℝ) * (η ^ 2 - 2 * b) + 16 * a * b * s ^ 3 / η ^ 4 + 16 * a * b * s / (3 * η ^ 2)
    let c1 := -32 * q00 - 32 * s ^ 4 / η ^ 4 * q20 - 32 * s ^ 2 / η ^ 2 * q10
    let c0 := 4 * q00 * q20 - q10 ^ 2
    discriminantG p = c1 * L + c0 := by
  have hη : depolEta p ≠ 0 := by unfold depolEta; linarith
  dsimp only
  unfold discriminantG Q2 Q1 Q0 unassistedF
  field_simp [hη]
  ring

/-! ### Section 2: Exact Rational Certification of `p_*` (Eq. (21), Theorem 2 Part 2) -/

/-- Certified lower endpoint for `p_*` (Eq. (21)). -/
noncomputable def pStarLo : ℝ := 2355448120816156 / 10000000000000000

/-- Certified upper endpoint for `p_*` (Eq. (21)). -/
noncomputable def pStarHi : ℝ := 2355448120816157 / 10000000000000000

private lemma logMeanStar_depol_eq_log {p : ℝ} (hp0 : 0 < p) (hp34 : p < 3 / 4) :
    logMeanStar (depolA p) (depolB p) =
      depolA p * depolB p * Real.log (depolA p / depolB p) / depolEta p := by
  have ha : 0 < depolA p := by unfold depolA; linarith
  have hb : 0 < depolB p := by unfold depolB; linarith
  have hab : depolA p ≠ depolB p := by unfold depolA depolB; linarith
  rw [logMeanStar_eq ha hb hab, show depolA p - depolB p = depolEta p by unfold depolA depolB depolEta; ring]

/-- Certified strict negativity `g(pStarLo) < 0` using 19-digit rational Taylor bounds. -/
theorem discriminantG_pStarLo_neg : discriminantG pStarLo < 0 := by
  have hp0 : 0 < pStarLo := by unfold pStarLo; norm_num
  have hp34 : pStarLo < 3 / 4 := by unfold pStarLo; norm_num
  have hlin := discriminantG_linear_in_L hp34
  dsimp only at hlin
  rw [hlin, logMeanStar_depol_eq_log hp0 hp34]
  set u : ℝ := depolA pStarLo / depolB pStarLo
  set r : ℝ := u / (729 / 64 : ℝ)
  have hr_pos : 0 < r := by unfold r u depolA depolB pStarLo; norm_num
  have hr_le1 : r ≤ 1 := by unfold r u depolA depolB pStarLo; norm_num
  have hu_split : u = (3 / 2 : ℝ) ^ 6 * r := by unfold r; ring
  have hlog_u : Real.log u = 6 * Real.log (3 / 2 : ℝ) + Real.log r := by
    rw [hu_split, Real.log_mul (by positivity) hr_pos.ne', Real.log_pow]; norm_num
  have hlog_r_bounds := log_taylor_bounds_le_one 10 hr_pos hr_le1
  have hlog_r_hi : Real.log r ≤ -1569161327276915561 / 10 ^ 19 := by
    refine le_trans hlog_r_bounds.2 ?_
    have hr_val : (1 - r) / (1 + r) =
        (1 - (1 - pStarLo) / (pStarLo / 3) / (729 / 64 : ℝ)) /
        (1 + (1 - pStarLo) / (pStarLo / 3) / (729 / 64 : ℝ)) := by
      unfold r u depolA depolB; rfl
    rw [hr_val]
    unfold pStarLo
    norm_num [Finset.sum_range_succ]
  have hlog32 := log_three_halves_bounds
  have hlog_u_hi : Real.log u ≤ 6 * (4054651081081643820 / 10 ^ 19 : ℝ) +
      (-1569161327276915561 / 10 ^ 19 : ℝ) := by linarith
  have hc1_pos : (0 : ℝ) <
      (-32 * ((4 / 5 : ℝ) * (depolEta pStarLo ^ 2 - 2 * depolB pStarLo) +
          16 * depolA pStarLo * depolB pStarLo * depolS pStarLo ^ 3 / depolEta pStarLo ^ 4 +
          16 * depolA pStarLo * depolB pStarLo * depolS pStarLo / (3 * depolEta pStarLo ^ 2))
        - 32 * depolS pStarLo ^ 4 / depolEta pStarLo ^ 4 * (4 * (depolEta pStarLo ^ 2 - 2 * depolB pStarLo))
        - 32 * depolS pStarLo ^ 2 / depolEta pStarLo ^ 2 *
          (-(8 / 3 : ℝ) * (depolEta pStarLo ^ 2 - 2 * depolB pStarLo) -
            32 * depolA pStarLo * depolB pStarLo * depolS pStarLo / depolEta pStarLo ^ 2)) *
      (depolA pStarLo * depolB pStarLo / depolEta pStarLo) := by
    unfold depolA depolB depolEta depolS pStarLo; norm_num
  have hmul : depolA pStarLo * depolB pStarLo * Real.log u / depolEta pStarLo =
      (depolA pStarLo * depolB pStarLo / depolEta pStarLo) * Real.log u := by ring
  change _ * (depolA pStarLo * depolB pStarLo * Real.log u / depolEta pStarLo) + _ < 0
  rw [hmul, ← mul_assoc]
  have hbound :
      (-32 * ((4 / 5 : ℝ) * (depolEta pStarLo ^ 2 - 2 * depolB pStarLo) +
          16 * depolA pStarLo * depolB pStarLo * depolS pStarLo ^ 3 / depolEta pStarLo ^ 4 +
          16 * depolA pStarLo * depolB pStarLo * depolS pStarLo / (3 * depolEta pStarLo ^ 2))
        - 32 * depolS pStarLo ^ 4 / depolEta pStarLo ^ 4 * (4 * (depolEta pStarLo ^ 2 - 2 * depolB pStarLo))
        - 32 * depolS pStarLo ^ 2 / depolEta pStarLo ^ 2 *
          (-(8 / 3 : ℝ) * (depolEta pStarLo ^ 2 - 2 * depolB pStarLo) -
            32 * depolA pStarLo * depolB pStarLo * depolS pStarLo / depolEta pStarLo ^ 2)) *
      (depolA pStarLo * depolB pStarLo / depolEta pStarLo) *
      (6 * (4054651081081643820 / 10 ^ 19 : ℝ) + (-1569161327276915561 / 10 ^ 19 : ℝ)) +
      (4 * ((4 / 5 : ℝ) * (depolEta pStarLo ^ 2 - 2 * depolB pStarLo) +
          16 * depolA pStarLo * depolB pStarLo * depolS pStarLo ^ 3 / depolEta pStarLo ^ 4 +
          16 * depolA pStarLo * depolB pStarLo * depolS pStarLo / (3 * depolEta pStarLo ^ 2)) *
        (4 * (depolEta pStarLo ^ 2 - 2 * depolB pStarLo)) -
        (-(8 / 3 : ℝ) * (depolEta pStarLo ^ 2 - 2 * depolB pStarLo) -
          32 * depolA pStarLo * depolB pStarLo * depolS pStarLo / depolEta pStarLo ^ 2) ^ 2) < 0 := by
    unfold depolA depolB depolEta depolS pStarLo; norm_num
  nlinarith

/-- Certified strict positivity `0 < g(pStarHi)` using 19-digit rational Taylor bounds. -/
theorem discriminantG_pStarHi_pos : 0 < discriminantG pStarHi := by
  have hp0 : 0 < pStarHi := by unfold pStarHi; norm_num
  have hp34 : pStarHi < 3 / 4 := by unfold pStarHi; norm_num
  have hlin := discriminantG_linear_in_L hp34
  dsimp only at hlin
  rw [hlin, logMeanStar_depol_eq_log hp0 hp34]
  set u : ℝ := depolA pStarHi / depolB pStarHi
  set r : ℝ := u / (729 / 64 : ℝ)
  have hr_pos : 0 < r := by unfold r u depolA depolB pStarHi; norm_num
  have hr_le1 : r ≤ 1 := by unfold r u depolA depolB pStarHi; norm_num
  have hu_split : u = (3 / 2 : ℝ) ^ 6 * r := by unfold r; ring
  have hlog_u : Real.log u = 6 * Real.log (3 / 2 : ℝ) + Real.log r := by
    rw [hu_split, Real.log_mul (by positivity) hr_pos.ne', Real.log_pow]; norm_num
  have hlog_r_bounds := log_taylor_bounds_le_one 10 hr_pos hr_le1
  have hlog_r_lo : (-1569161327276921116 / 10 ^ 19 : ℝ) ≤ Real.log r := by
    refine le_trans ?_ hlog_r_bounds.1
    have hr_val : (1 - r) / (1 + r) =
        (1 - (1 - pStarHi) / (pStarHi / 3) / (729 / 64 : ℝ)) /
        (1 + (1 - pStarHi) / (pStarHi / 3) / (729 / 64 : ℝ)) := by
      unfold r u depolA depolB; rfl
    rw [hr_val]
    unfold pStarHi
    norm_num [Finset.sum_range_succ]
  have hlog32 := log_three_halves_bounds
  have hlog_u_lo : 6 * (4054651081081643819 / 10 ^ 19 : ℝ) +
      (-1569161327276921116 / 10 ^ 19 : ℝ) ≤ Real.log u := by linarith
  have hc1_pos : (0 : ℝ) <
      (-32 * ((4 / 5 : ℝ) * (depolEta pStarHi ^ 2 - 2 * depolB pStarHi) +
          16 * depolA pStarHi * depolB pStarHi * depolS pStarHi ^ 3 / depolEta pStarHi ^ 4 +
          16 * depolA pStarHi * depolB pStarHi * depolS pStarHi / (3 * depolEta pStarHi ^ 2))
        - 32 * depolS pStarHi ^ 4 / depolEta pStarHi ^ 4 * (4 * (depolEta pStarHi ^ 2 - 2 * depolB pStarHi))
        - 32 * depolS pStarHi ^ 2 / depolEta pStarHi ^ 2 *
          (-(8 / 3 : ℝ) * (depolEta pStarHi ^ 2 - 2 * depolB pStarHi) -
            32 * depolA pStarHi * depolB pStarHi * depolS pStarHi / depolEta pStarHi ^ 2)) *
      (depolA pStarHi * depolB pStarHi / depolEta pStarHi) := by
    unfold depolA depolB depolEta depolS pStarHi; norm_num
  have hmul : depolA pStarHi * depolB pStarHi * Real.log u / depolEta pStarHi =
      (depolA pStarHi * depolB pStarHi / depolEta pStarHi) * Real.log u := by ring
  change 0 < _ * (depolA pStarHi * depolB pStarHi * Real.log u / depolEta pStarHi) + _
  rw [hmul, ← mul_assoc]
  have hbound : (0 : ℝ) <
      (-32 * ((4 / 5 : ℝ) * (depolEta pStarHi ^ 2 - 2 * depolB pStarHi) +
          16 * depolA pStarHi * depolB pStarHi * depolS pStarHi ^ 3 / depolEta pStarHi ^ 4 +
          16 * depolA pStarHi * depolB pStarHi * depolS pStarHi / (3 * depolEta pStarHi ^ 2))
        - 32 * depolS pStarHi ^ 4 / depolEta pStarHi ^ 4 * (4 * (depolEta pStarHi ^ 2 - 2 * depolB pStarHi))
        - 32 * depolS pStarHi ^ 2 / depolEta pStarHi ^ 2 *
          (-(8 / 3 : ℝ) * (depolEta pStarHi ^ 2 - 2 * depolB pStarHi) -
            32 * depolA pStarHi * depolB pStarHi * depolS pStarHi / depolEta pStarHi ^ 2)) *
      (depolA pStarHi * depolB pStarHi / depolEta pStarHi) *
      (6 * (4054651081081643819 / 10 ^ 19 : ℝ) + (-1569161327276921116 / 10 ^ 19 : ℝ)) +
      (4 * ((4 / 5 : ℝ) * (depolEta pStarHi ^ 2 - 2 * depolB pStarHi) +
          16 * depolA pStarHi * depolB pStarHi * depolS pStarHi ^ 3 / depolEta pStarHi ^ 4 +
          16 * depolA pStarHi * depolB pStarHi * depolS pStarHi / (3 * depolEta pStarHi ^ 2)) *
        (4 * (depolEta pStarHi ^ 2 - 2 * depolB pStarHi)) -
        (-(8 / 3 : ℝ) * (depolEta pStarHi ^ 2 - 2 * depolB pStarHi) -
          32 * depolA pStarHi * depolB pStarHi * depolS pStarHi / depolEta pStarHi ^ 2) ^ 2) := by
    unfold depolA depolB depolEta depolS pStarHi; norm_num
  nlinarith

/-- Continuity of `discriminantG` on `[pStarLo, pStarHi]`. -/
lemma discriminantG_continuousOn : ContinuousOn discriminantG (Set.Icc pStarLo pStarHi) := by
  have hsub : Set.Icc pStarLo pStarHi ⊆ Set.Ioo (0 : ℝ) (3 / 4) := fun p hp => by
    unfold pStarLo pStarHi at hp; constructor <;> linarith [hp.1, hp.2]
  have hA : ContinuousOn depolA (Set.Icc pStarLo pStarHi) := by unfold depolA; fun_prop
  have hB : ContinuousOn depolB (Set.Icc pStarLo pStarHi) := by unfold depolB; fun_prop
  have hEta : ContinuousOn depolEta (Set.Icc pStarLo pStarHi) := by unfold depolEta; fun_prop
  have hS : ContinuousOn depolS (Set.Icc pStarLo pStarHi) := by unfold depolS; fun_prop
  have hEta_ne : ∀ p ∈ Set.Icc pStarLo pStarHi, depolEta p ≠ 0 := fun p hp => by
    have := (hsub hp).2; unfold depolEta; linarith
  have hB_ne : ∀ p ∈ Set.Icc pStarLo pStarHi, depolB p ≠ 0 := fun p hp => by
    have := (hsub hp).1; unfold depolB; linarith
  have hL : ContinuousOn (fun p => logMeanStar (depolA p) (depolB p)) (Set.Icc pStarLo pStarHi) := by
    have hlog : ContinuousOn (fun p => depolA p * depolB p * Real.log (depolA p / depolB p) / depolEta p)
        (Set.Icc pStarLo pStarHi) := by
      refine ((hA.mul hB).mul ?_).div hEta hEta_ne
      refine ContinuousOn.log (hA.div hB hB_ne) fun p hp => ?_
      have h1 := hsub hp
      exact div_ne_zero (by unfold depolA; linarith [h1.2]) (hB_ne p hp)
    exact hlog.congr fun p hp => logMeanStar_depol_eq_log (hsub hp).1 (hsub hp).2
  have hE2 : ContinuousOn (fun p => depolEta p ^ 2 - 2 * depolB p) (Set.Icc pStarLo pStarHi) :=
    (hEta.pow 2).sub (continuousOn_const.mul hB)
  have hQ2 : ContinuousOn Q2 (Set.Icc pStarLo pStarHi) := by
    change ContinuousOn (fun p => 4 * ((depolEta p ^ 2 - 2 * depolB p) - 2 * logMeanStar (depolA p) (depolB p))) _
    exact continuousOn_const.mul (hE2.sub (continuousOn_const.mul hL))
  have hQ1 : ContinuousOn Q1 (Set.Icc pStarLo pStarHi) := by
    change ContinuousOn (fun p =>
      -(8 / 3 : ℝ) * (depolEta p ^ 2 - 2 * depolB p)
        - 32 * depolA p * depolB p * depolS p / depolEta p ^ 2
        + 16 * depolS p ^ 2 * logMeanStar (depolA p) (depolB p) / depolEta p ^ 2) _
    have ht1 : ContinuousOn (fun p => -(8 / 3 : ℝ) * (depolEta p ^ 2 - 2 * depolB p)) (Set.Icc pStarLo pStarHi) :=
      continuousOn_const.mul hE2
    have ht2 : ContinuousOn (fun p => 32 * depolA p * depolB p * depolS p / depolEta p ^ 2) (Set.Icc pStarLo pStarHi) :=
      (((continuousOn_const.mul hA).mul hB).mul hS).div (hEta.pow 2) fun p hp => pow_ne_zero 2 (hEta_ne p hp)
    have ht3 : ContinuousOn (fun p => 16 * depolS p ^ 2 * logMeanStar (depolA p) (depolB p) / depolEta p ^ 2) (Set.Icc pStarLo pStarHi) :=
      ((continuousOn_const.mul (hS.pow 2)).mul hL).div (hEta.pow 2) fun p hp => pow_ne_zero 2 (hEta_ne p hp)
    exact (ht1.sub ht2).add ht3
  have hQ0 : ContinuousOn Q0 (Set.Icc pStarLo pStarHi) := by
    change ContinuousOn (fun p =>
      (4 / 5 : ℝ) * (depolEta p ^ 2 - 2 * depolB p)
        - 8 * depolS p ^ 4 * logMeanStar (depolA p) (depolB p) / depolEta p ^ 4
        + 16 * depolA p * depolB p * depolS p ^ 3 / depolEta p ^ 4
        + 16 * depolA p * depolB p * depolS p / (3 * depolEta p ^ 2)) _
    have ht1 : ContinuousOn (fun p => (4 / 5 : ℝ) * (depolEta p ^ 2 - 2 * depolB p)) (Set.Icc pStarLo pStarHi) :=
      continuousOn_const.mul hE2
    have ht2 : ContinuousOn (fun p => 8 * depolS p ^ 4 * logMeanStar (depolA p) (depolB p) / depolEta p ^ 4) (Set.Icc pStarLo pStarHi) :=
      ((continuousOn_const.mul (hS.pow 4)).mul hL).div (hEta.pow 4) fun p hp => pow_ne_zero 4 (hEta_ne p hp)
    have ht3 : ContinuousOn (fun p => 16 * depolA p * depolB p * depolS p ^ 3 / depolEta p ^ 4) (Set.Icc pStarLo pStarHi) :=
      (((continuousOn_const.mul hA).mul hB).mul (hS.pow 3)).div (hEta.pow 4) fun p hp => pow_ne_zero 4 (hEta_ne p hp)
    have ht4 : ContinuousOn (fun p => 16 * depolA p * depolB p * depolS p / (3 * depolEta p ^ 2)) (Set.Icc pStarLo pStarHi) :=
      (((continuousOn_const.mul hA).mul hB).mul hS).div (continuousOn_const.mul (hEta.pow 2))
        fun p hp => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hEta_ne p hp))
    exact ((ht1.sub ht2).add ht3).add ht4
  unfold discriminantG
  exact ((continuousOn_const.mul hQ0).mul hQ2).sub (hQ1.pow 2)

/-- **Theorem 2, Part 2 (existence & 16-digit enclosure of `p_*`)**:
There exists `p_* ∈ [0.2355448120816156, 0.2355448120816157]` with `g(p_*) = 0`. -/
theorem exists_pStar : ∃ pStar ∈ Set.Icc pStarLo pStarHi, discriminantG pStar = 0 := by
  have hle : pStarLo ≤ pStarHi := by unfold pStarLo pStarHi; norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc (discriminantG pStarLo) (discriminantG pStarHi) :=
    ⟨discriminantG_pStarLo_neg.le, discriminantG_pStarHi_pos.le⟩
  exact intermediate_value_Icc hle discriminantG_continuousOn h0

/-! ### Section 3: Separable Two-Qubit Family, Extended Channels, and Zero-Manifold Vanishing -/

/-- Two-parameter separable state `σ_{ε_z, ε_x}` on `ℂ^2_R ⊗ ℂ^2_A` (Eq. (20)). -/
noncomputable def sigmaEps (ez ex : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 4 : ℝ) : ℂ) •
    ((pauliI ⊗ₖ pauliI) + (ez : ℂ) • (pauliZ ⊗ₖ pauliI) + (ex : ℂ) • (pauliX ⊗ₖ pauliX))

/-- Perturbation `X_{ε_z, ε_x}` on `ℂ^2_R ⊗ ℂ^2_A` (Eq. (20)). -/
noncomputable def X_Eps (ez ex β : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    ((pauliX ⊗ₖ pauliI) + (ex : ℂ) • (pauliI ⊗ₖ pauliX) + ((β * ez * ex : ℝ) : ℂ) • (pauliZ ⊗ₖ pauliX))

/-- Extended depolarizing channel `(id_R ⊗ D_p)(M)` on `ℂ^2_R ⊗ ℂ^2_A`. -/
noncomputable def depolRApply (p : ℝ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun ⟨r1, b1⟩ ⟨r2, b2⟩ =>
    (depolEta p : ℂ) * M (r1, b1) (r2, b2) +
      if b1 = b2 then (((2 * p / 3 : ℝ) : ℂ)) * (M (r1, 0) (r2, 0) + M (r1, 1) (r2, 1)) else 0

/-- Kraus operator `K_e` of `D_p` for `e : Fin 4`:
`K_0 = √a I`, `K_1 = √b X`, `K_2 = √b Y`, `K_3 = √b Z`. -/
noncomputable def depolKraus (p : ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => (Real.sqrt (depolA p) : ℂ) • pauliI
  | 1 => (Real.sqrt (depolB p) : ℂ) • pauliX
  | 2 => (Real.sqrt (depolB p) : ℂ) • pauliY
  | 3 => (Real.sqrt (depolB p) : ℂ) • pauliZ

/-- Extended complementary depolarizing channel `(id_R ⊗ D_p^c)(M)` on `ℂ^2_R ⊗ ℂ^4_E`:
`((id_R ⊗ D_p^c)(M))_{(r1,e1),(r2,e2)} = ∑_{b,a1,a2} (K_{e1})_{b,a1} M_{(r1,a1),(r2,a2)} (K_{e2}^†)_{a2,b}`. -/
noncomputable def depolCompRApply (p : ℝ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  Matrix.of fun ⟨r1, e1⟩ ⟨r2, e2⟩ =>
    ∑ b : Fin 2, ∑ a1 : Fin 2, ∑ a2 : Fin 2,
      depolKraus p e1 b a1 * M (r1, a1) (r2, a2) * (depolKraus p e2)ᴴ a2 b

/-- BKM difference `ΔJ(ε_z, ε_x; β)` (Theorem 2). -/
noncomputable def deltaJ (p ez ex β : ℝ) : ℝ :=
  bkmMetric (depolRApply p (X_Eps ez ex β)) (depolRApply p (sigmaEps ez ex)) -
    bkmMetric (depolCompRApply p (X_Eps ez ex β)) (depolCompRApply p (sigmaEps ez ex))

/-- Depolarizing semigroup / composition law `D_q = D_r ∘ D_p` for `0 ≤ p ≤ q < 3/4`
with `r = (q - p) / (1 - 4p/3)` (used in Theorem 2 Part 3 and Theorem 3). -/
theorem depolRApply_comp {p q : ℝ} (hp : p < 3 / 4) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    let r := (q - p) / (1 - 4 * p / 3)
    depolRApply q M = depolRApply r (depolRApply p M) := by
  intro r
  have hden : (1 - 4 * p / 3 : ℝ) ≠ 0 := by linarith
  have h3 : (3 - 4 * p : ℝ) ≠ 0 := by linarith
  have heta : depolEta r * depolEta p = depolEta q := by
    dsimp only [r]; unfold depolEta; field_simp [hden, h3]; ring
  have hmix : depolEta r * (2 * p / 3) + (2 * r / 3) * (depolEta p + 2 * (2 * p / 3)) = 2 * q / 3 := by
    dsimp only [r]; unfold depolEta; field_simp [hden, h3]; ring
  have hc1 : ((depolEta r : ℂ) * (depolEta p : ℂ)) = (depolEta q : ℂ) := by
    rw [← Complex.ofReal_mul, heta]
  have hc2 : ((depolEta r : ℂ) * ((2 * p / 3 : ℝ) : ℂ) +
      ((2 * r / 3 : ℝ) : ℂ) * ((depolEta p : ℂ) + 2 * ((2 * p / 3 : ℝ) : ℂ))) =
      ((2 * q / 3 : ℝ) : ℂ) := by
    have : (depolEta r * (2 * p / 3) + (2 * r / 3) * (depolEta p + 2 * (2 * p / 3)) : ℝ) = 2 * q / 3 := hmix
    exact_mod_cast this
  ext ⟨r1, b1⟩ ⟨r2, b2⟩
  simp only [depolRApply, Matrix.of_apply]
  fin_cases b1 <;> fin_cases b2 <;> simp only [↓reduceIte, Fin.zero_eta, Fin.mk_one,
    Fin.reduceEq, add_zero]
  · linear_combination -M (r1, 0) (r2, 0) * hc1 - (M (r1, 0) (r2, 0) + M (r1, 1) (r2, 1)) * hc2
  · linear_combination -M (r1, 0) (r2, 1) * hc1
  · linear_combination -M (r1, 1) (r2, 0) * hc1
  · linear_combination -M (r1, 1) (r2, 1) * hc1 - (M (r1, 0) (r2, 0) + M (r1, 1) (r2, 1)) * hc2

/-- Action of `id_R ⊗ D_p` on a Kronecker product `A ⊗ₖ B`. -/
lemma depolRApply_kronecker (p : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    depolRApply p (A ⊗ₖ B) = A ⊗ₖ depolApply p B := by
  rw [depolApply_eq_eta_add_trace]
  ext ⟨r1, b1⟩ ⟨r2, b2⟩
  simp only [depolRApply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pauliI, Matrix.trace, Matrix.diag,
    Fin.sum_univ_two]
  fin_cases b1 <;> fin_cases b2 <;> simp <;> unfold depolEta <;> push_cast <;> ring

/-- Action of `id_R ⊗ D_p^c` on `A ⊗ₖ (1/2 • I)`. -/
lemma depolCompRApply_kronecker_halfI {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    depolCompRApply p (A ⊗ₖ (((1 / 2 : ℝ) : ℂ) • pauliI)) =
      A ⊗ₖ Matrix.diagonal (fun e : Fin 4 =>
        if e = 0 then (depolA p : ℂ) else (depolB p : ℂ)) := by
  have ha0 : 0 ≤ depolA p := by unfold depolA; linarith
  have hb0 : 0 ≤ depolB p := by unfold depolB; linarith
  have hsqA : (Real.sqrt (depolA p) : ℂ) * (Real.sqrt (depolA p) : ℂ) = (depolA p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha0]
  have hsqB : (Real.sqrt (depolB p) : ℂ) * (Real.sqrt (depolB p) : ℂ) = (depolB p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hb0]
  have hsqA2 : (Real.sqrt (depolA p) : ℂ) ^ 2 = (depolA p : ℂ) := by rw [sq, hsqA]
  have hsqB2 : (Real.sqrt (depolB p) : ℂ) ^ 2 = (depolB p : ℂ) := by rw [sq, hsqB]
  ext ⟨r1, e1⟩ ⟨r2, e2⟩
  simp only [depolCompRApply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  fin_cases e1 <;> fin_cases e2 <;>
    simp [depolKraus, Matrix.conjTranspose_smul, Matrix.conjTranspose_apply,
      pauliI, pauliX, pauliY, pauliZ, Complex.conj_ofReal, Complex.conj_I]
  · linear_combination A r1 r2 * hsqA2
  · linear_combination A r1 r2 * hsqB2
  · ring_nf; rw [Complex.I_sq, hsqB2]; ring
  · linear_combination A r1 r2 * hsqB2

/-- Strict positivity of `((1/2) • (I + ez Z))` for `|ez| < 1`. -/
lemma isStrictlyPos_half_blochZ {ez : ℝ} (hlo : -1 < ez) (hhi : ez < 1) :
    IsStrictlyPos (((1 / 2 : ℝ) : ℂ) • (pauliI + (ez : ℂ) • pauliZ)) := by
  have heq : ((1 / 2 : ℝ) : ℂ) • (pauliI + (ez : ℂ) • pauliZ) =
      Matrix.diagonal (fun i : Fin 2 =>
        if i = 0 then (((1 + ez) / 2 : ℝ) : ℂ) else (((1 - ez) / 2 : ℝ) : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI, pauliZ] <;> push_cast <;> ring
  rw [heq]
  set D : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal (fun i : Fin 2 =>
      if i = 0 then (((1 + ez) / 2 : ℝ) : ℂ) else (((1 - ez) / 2 : ℝ) : ℂ))
  have hHD : D.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.conjTranspose_apply]
  have hlam : ∀ i : Fin 2, (0 : ℝ) < if i = 0 then (1 + ez) / 2 else (1 - ez) / 2 := fun i => by
    fin_cases i <;> simp <;> linarith
  have hquad : ∀ w : Fin 2 → ℂ,
      star w ⬝ᵥ D.mulVec w =
        ((∑ i : Fin 2, (if i = 0 then (1 + ez) / 2 else (1 - ez) / 2) * ‖w i‖ ^ 2 : ℝ) : ℂ) := fun w => by
    rw [Complex.ofReal_sum]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, D, Fin.sum_univ_two]
    have h0 : star (w 0) * ((((1 + ez) / 2 : ℝ) : ℂ) * w 0) =
        ((((1 + ez) / 2 : ℝ) * ‖w 0‖ ^ 2 : ℝ) : ℂ) := by
      have : star (w 0) * ((((1 + ez) / 2 : ℝ) : ℂ) * w 0) =
          (((1 + ez) / 2 : ℝ) : ℂ) * (w 0 * star (w 0)) := by ring
      rw [this, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.normSq_eq_norm_sq]
    have h1 : star (w 1) * ((((1 - ez) / 2 : ℝ) : ℂ) * w 1) =
        ((((1 - ez) / 2 : ℝ) * ‖w 1‖ ^ 2 : ℝ) : ℂ) := by
      have : star (w 1) * ((((1 - ez) / 2 : ℝ) : ℂ) * w 1) =
          (((1 - ez) / 2 : ℝ) : ℂ) * (w 1 * star (w 1)) := by ring
      rw [this, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.normSq_eq_norm_sq]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
    rw [h0, h1]
  have hpsd : D.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHD, fun w => ?_⟩
    rw [hquad w, Complex.le_def]
    simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im, and_true]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hlam i).le (sq_nonneg _)
  refine ⟨hpsd, fun k => ?_⟩
  let w : Fin 2 → ℂ := fun i => (hHD.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) i k
  have hw_norm : star w ⬝ᵥ w = 1 := eigenvec_norm_one hHD k
  have hsum : ∑ i : Fin 2, ‖w i‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hw_norm
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at hre
    have hn : ∀ i, (star (w i) * w i).re = ‖w i‖ ^ 2 := fun i => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hn] at hre; exact hre
  have hq : (star w ⬝ᵥ D.mulVec w).re = hHD.eigenvalues k := by
    rw [eigenvec_mulVec hHD k, dotProduct_smul, hw_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
  change 0 < hHD.eigenvalues k
  rw [← hq, hquad w, Complex.ofReal_re]
  have hne : ∃ i : Fin 2, ‖w i‖ ^ 2 ≠ 0 := by
    by_contra hall; push Not at hall
    have : ∑ i : Fin 2, ‖w i‖ ^ 2 = 0 := Finset.sum_eq_zero fun i _ => hall i
    linarith
  obtain ⟨i0, hi0⟩ := hne
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hlam i).le (sq_nonneg _))
    ⟨i0, Finset.mem_univ i0, mul_pos (hlam i0) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hi0))⟩

/-- **Theorem 2, Part 1a (Product-manifold vanishing at `ε_x = 0`)**:
For every `p ∈ (0, 1)`, `ez ∈ (-1, 1)`, and `β : ℝ`, `ΔJ(ez, 0; β) = 0`. -/
theorem deltaJ_ex_zero {p ez : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hlo : -1 < ez) (hhi : ez < 1) (β : ℝ) :
    deltaJ p ez 0 β = 0 := by
  have hsig : sigmaEps ez 0 =
      (((1 / 2 : ℝ) : ℂ) • (pauliI + (ez : ℂ) • pauliZ)) ⊗ₖ (((1 / 2 : ℝ) : ℂ) • pauliI) := by
    ext ⟨r1, a1⟩ ⟨r2, a2⟩
    fin_cases r1 <;> fin_cases a1 <;> fin_cases r2 <;> fin_cases a2 <;>
      simp [sigmaEps, pauliI, pauliZ, pauliX, Matrix.kroneckerMap_apply] <;> ring
  have hX : X_Eps ez 0 β = (pauliX) ⊗ₖ (((1 / 2 : ℝ) : ℂ) • pauliI) := by
    ext ⟨r1, a1⟩ ⟨r2, a2⟩
    fin_cases r1 <;> fin_cases a1 <;> fin_cases r2 <;> fin_cases a2 <;>
      simp [X_Eps, pauliI, pauliZ, pauliX, Matrix.kroneckerMap_apply] <;> ring
  have hτ : IsStrictlyPos (((1 / 2 : ℝ) : ℂ) • (pauliI + (ez : ℂ) • pauliZ)) :=
    isStrictlyPos_half_blochZ hlo hhi
  have hHH : pauliX.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]
  have hνB_eq : depolApply p (((1 / 2 : ℝ) : ℂ) • pauliI) = (((1 / 2 : ℝ) : ℂ) • pauliI) := by
    rw [depolApply_eq_eta_add_trace]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [depolEta, pauliI, Matrix.trace, Matrix.diag] <;> push_cast <;> ring
  have hνB_pos : IsStrictlyPos (((1 / 2 : ℝ) : ℂ) • pauliI) := by
    simpa [pauliZ] using isStrictlyPos_half_blochZ (ez := 0) (by norm_num) (by norm_num)
  have hνB_tr : (((1 / 2 : ℝ) : ℂ) • pauliI).trace = 1 := by
    simp [Matrix.trace, Matrix.diag, pauliI]; ring
  set νE : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.diagonal (fun e : Fin 4 => if e = 0 then (depolA p : ℂ) else (depolB p : ℂ))
  have hνE_pos : IsStrictlyPos νE := by
    have hH : νE.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [νE, Matrix.conjTranspose_apply]
    have hlam : ∀ e : Fin 4, (0 : ℝ) < if e = 0 then depolA p else depolB p := fun e => by
      fin_cases e <;> simp [depolA, depolB] <;> linarith
    have hquad : ∀ w : Fin 4 → ℂ,
        star w ⬝ᵥ νE.mulVec w =
          ((∑ e : Fin 4, (if e = 0 then depolA p else depolB p) * ‖w e‖ ^ 2 : ℝ) : ℂ) := fun w => by
      rw [Complex.ofReal_sum]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, νE]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h1 : star (w e) * ((if e = 0 then (depolA p : ℂ) else (depolB p : ℂ)) * w e) =
          (((if e = 0 then depolA p else depolB p : ℝ) : ℂ)) * (w e * star (w e)) := by
        split_ifs <;> ring
      rw [h1, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.normSq_eq_norm_sq]
    have hpsd : νE.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hH, fun w => ?_⟩
      rw [hquad w, Complex.le_def]
      simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im, and_true]
      exact Finset.sum_nonneg fun e _ => mul_nonneg (hlam e).le (sq_nonneg _)
    refine ⟨hpsd, fun k => ?_⟩
    let w : Fin 4 → ℂ := fun e => (hH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ) e k
    have hw_norm : star w ⬝ᵥ w = 1 := eigenvec_norm_one hH k
    have hsum : ∑ e : Fin 4, ‖w e‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hw_norm
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at hre
      have hn : ∀ e, (star (w e) * w e).re = ‖w e‖ ^ 2 := fun e => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp_rw [hn] at hre; exact hre
    have hq : (star w ⬝ᵥ νE.mulVec w).re = hH.eigenvalues k := by
      rw [eigenvec_mulVec hH k, dotProduct_smul, hw_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
    change 0 < hH.eigenvalues k
    rw [← hq, hquad w, Complex.ofReal_re]
    have hne : ∃ e : Fin 4, ‖w e‖ ^ 2 ≠ 0 := by
      by_contra hall; push Not at hall
      have : ∑ e : Fin 4, ‖w e‖ ^ 2 = 0 := Finset.sum_eq_zero fun e _ => hall e
      linarith
    obtain ⟨e0, he0⟩ := hne
    exact Finset.sum_pos' (fun e _ => mul_nonneg (hlam e).le (sq_nonneg _))
      ⟨e0, Finset.mem_univ e0, mul_pos (hlam e0) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm he0))⟩
  have hνE_tr : νE.trace = 1 := by
    simp only [νE, Matrix.trace, Matrix.diag, Matrix.diagonal_apply, ↓reduceIte, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    unfold depolA depolB; push_cast; ring
  unfold deltaJ
  rw [hsig, hX, depolRApply_kronecker, depolRApply_kronecker, hνB_eq,
      depolCompRApply_kronecker_halfI hp0.le hp1.le,
      depolCompRApply_kronecker_halfI hp0.le hp1.le]
  rw [bkmMetric_kronecker_right hHH hτ hνB_pos hνB_tr,
      bkmMetric_kronecker_right hHH hτ hνE_pos hνE_tr, sub_self]

/-- Helper: `depolRApply` and `depolCompRApply` commute with left/right multiplication by `L ⊗ₖ I`. -/
lemma depolRApply_left_mul_kron_I (p : ℝ) (L : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    depolRApply p ((L ⊗ₖ pauliI) * M) = (L ⊗ₖ pauliI) * depolRApply p M := by
  ext ⟨r1, b1⟩ ⟨r2, b2⟩
  simp only [depolRApply, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Fin.sum_univ_two]
  fin_cases b1 <;> fin_cases b2 <;> simp [pauliI] <;> ring

lemma depolRApply_right_mul_kron_I (p : ℝ) (L : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    depolRApply p (M * (L ⊗ₖ pauliI)) = depolRApply p M * (L ⊗ₖ pauliI) := by
  ext ⟨r1, b1⟩ ⟨r2, b2⟩
  simp only [depolRApply, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Fin.sum_univ_two]
  fin_cases b1 <;> fin_cases b2 <;> simp [pauliI] <;> ring

lemma depolCompRApply_left_mul_kron_I (p : ℝ) (L : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    depolCompRApply p ((L ⊗ₖ pauliI) * M) = (L ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * depolCompRApply p M := by
  have hmul : ∀ (r1 a1 r2 a2 : Fin 2),
      ((L ⊗ₖ pauliI) * M) (r1, a1) (r2, a2) = ∑ r' : Fin 2, L r1 r' * M (r', a1) (r2, a2) := fun r1 a1 r2 a2 => by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Fin.sum_univ_two]
    fin_cases a1 <;> simp [pauliI]
  ext ⟨r1, e1⟩ ⟨r2, e2⟩
  conv_lhs => simp only [depolCompRApply, Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def, hmul, Fin.sum_univ_two]
  conv_rhs =>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, depolCompRApply, Fin.sum_univ_two]
  ring

lemma depolCompRApply_right_mul_kron_I (p : ℝ) (L : Matrix (Fin 2) (Fin 2) ℂ)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    depolCompRApply p (M * (L ⊗ₖ pauliI)) = depolCompRApply p M * (L ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
  have hmul : ∀ (r1 a1 r2 a2 : Fin 2),
      (M * (L ⊗ₖ pauliI)) (r1, a1) (r2, a2) = ∑ r' : Fin 2, M (r1, a1) (r', a2) * L r' r2 := fun r1 a1 r2 a2 => by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Fin.sum_univ_two]
    fin_cases a2 <;> simp [pauliI]
  ext ⟨r1, e1⟩ ⟨r2, e2⟩
  conv_lhs => simp only [depolCompRApply, Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def, hmul, Fin.sum_univ_two]
  conv_rhs =>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, depolCompRApply, Fin.sum_univ_two]
  ring

/-- **Theorem 2, Part 1b (Commuting-manifold vanishing at `ε_z = 0`)**:
Whenever `depolRApply p (sigmaEps 0 ex)` and `depolCompRApply p (sigmaEps 0 ex)` are strictly
positive, `ΔJ(0, ex; β) = 0` identically via `bkmMetric_commuting`. -/
theorem deltaJ_ez_zero {p ex : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hBpos : IsStrictlyPos (depolRApply p (sigmaEps 0 ex)))
    (hEpos : IsStrictlyPos (depolCompRApply p (sigmaEps 0 ex))) (β : ℝ) :
    deltaJ p 0 ex β = 0 := by
  set L2 : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • pauliX
  have hX_eq : X_Eps 0 ex β = (L2 ⊗ₖ pauliI) * sigmaEps 0 ex := by
    ext ⟨r1, a1⟩ ⟨r2, a2⟩
    fin_cases r1 <;> fin_cases a1 <;> fin_cases r2 <;> fin_cases a2 <;>
      simp [X_Eps, sigmaEps, L2, pauliI, pauliX, pauliZ, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, Fin.sum_univ_two] <;> ring
  have hcomm_in : (L2 ⊗ₖ pauliI) * sigmaEps 0 ex = sigmaEps 0 ex * (L2 ⊗ₖ pauliI) := by
    ext ⟨r1, a1⟩ ⟨r2, a2⟩
    fin_cases r1 <;> fin_cases a1 <;> fin_cases r2 <;> fin_cases a2 <;>
      simp [sigmaEps, L2, pauliI, pauliX, pauliZ, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, Fin.sum_univ_two] <;> ring
  have hLB_H : (L2 ⊗ₖ pauliI).IsHermitian := by
    ext ⟨r1, a1⟩ ⟨r2, a2⟩
    fin_cases r1 <;> fin_cases a1 <;> fin_cases r2 <;> fin_cases a2 <;>
      simp [L2, pauliI, pauliX, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  have hLE_H : (L2 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)).IsHermitian := by
    ext ⟨r1, e1⟩ ⟨r2, e2⟩
    fin_cases r1 <;> fin_cases r2 <;> fin_cases e1 <;> fin_cases e2 <;>
      simp [L2, pauliX, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  have hcomm_B : (L2 ⊗ₖ pauliI) * depolRApply p (sigmaEps 0 ex) =
      depolRApply p (sigmaEps 0 ex) * (L2 ⊗ₖ pauliI) := by
    rw [← depolRApply_left_mul_kron_I, hcomm_in, depolRApply_right_mul_kron_I]
  have hcomm_E : (L2 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * depolCompRApply p (sigmaEps 0 ex) =
      depolCompRApply p (sigmaEps 0 ex) * (L2 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [← depolCompRApply_left_mul_kron_I, hcomm_in, depolCompRApply_right_mul_kron_I]
  have hXB : depolRApply p (X_Eps 0 ex β) = (L2 ⊗ₖ pauliI) * depolRApply p (sigmaEps 0 ex) := by
    rw [hX_eq, depolRApply_left_mul_kron_I]
  have hXE : depolCompRApply p (X_Eps 0 ex β) =
      (L2 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * depolCompRApply p (sigmaEps 0 ex) := by
    rw [hX_eq, depolCompRApply_left_mul_kron_I]
  unfold deltaJ
  rw [hXB, hXE, bkmMetric_commuting hBpos hLB_H hcomm_B, bkmMetric_commuting hEpos hLE_H hcomm_E]
  have hsq_B : (L2 ⊗ₖ pauliI) * (L2 ⊗ₖ pauliI) = (4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    ext ⟨r1, a1⟩ ⟨r2, a2⟩
    fin_cases r1 <;> fin_cases a1 <;> fin_cases r2 <;> fin_cases a2 <;>
      simp [L2, pauliI, pauliX, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Fin.sum_univ_two] <;> ring
  have hsq_E : (L2 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) * (L2 ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
      (4 : ℂ) • (1 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) := by
    ext ⟨r1, e1⟩ ⟨r2, e2⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two]
    fin_cases r1 <;> fin_cases r2 <;> by_cases he : e1 = e2 <;>
      simp [L2, pauliX, he, Prod.mk.injEq] <;> ring
  rw [hsq_B, hsq_E, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_smul]
  have htrB : (depolRApply p (sigmaEps 0 ex)).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two,
      depolRApply, sigmaEps, Matrix.of_apply, Matrix.kroneckerMap_apply, pauliI, pauliX, pauliZ,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, depolEta, ↓reduceIte]
    simp; ring
  have htrE : (depolCompRApply p (sigmaEps 0 ex)).trace = 1 := by
    have ha0 : 0 ≤ depolA p := by unfold depolA; linarith
    have hb0 : 0 ≤ depolB p := by unfold depolB; linarith
    have hsqA : (Real.sqrt (depolA p) : ℂ) ^ 2 = (depolA p : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt ha0]
    have hsqB : (Real.sqrt (depolB p) : ℂ) ^ 2 = (depolB p : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hb0]
    have htp : ∀ (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        (depolCompRApply p M).trace = M.trace := fun M => by
      simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
        depolCompRApply, depolKraus, pauliI, pauliX, pauliY, pauliZ,
        Complex.conj_ofReal, Complex.conj_I]
      have hsum_ab : (depolA p : ℂ) + 3 * (depolB p : ℂ) = 1 := by
        unfold depolA depolB; push_cast; ring
      ring_nf; rw [Complex.I_sq, hsqA, hsqB]
      linear_combination (M (0, 0) (0, 0) + M (0, 1) (0, 1) + M (1, 0) (1, 0) + M (1, 1) (1, 1)) * hsum_ab
    rw [htp]
    simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two,
      sigmaEps, pauliI, pauliX, pauliZ]
    ring
  rw [htrB, htrE, sub_self]

/-! ### Section 4: Closed-Form Appendix A Evaluation & Exact Fourth-Order Limit -/

/-- Closed-form receiver BKM `J_B(p, ε, β)` from Appendix A (Eq. (36)) at `ε_z = ε_x = ε`. -/
noncomputable def J_B_closed (p ε β : ℝ) : ℝ :=
  let η := depolEta p
  let r := Real.sqrt (ε ^ 2 + η ^ 2 * ε ^ 2)
  let M0 := η * ε / 2
  let Mpar := η * ε * (1 + β * ε ^ 2) / (2 * r)
  let Mperp := ε * (1 - η ^ 2 * β * ε ^ 2) / (2 * r)
  8 * ((2 * (M0 ^ 2 + Mpar ^ 2) - 4 * r * M0 * Mpar) / (1 - r ^ 2) + 2 * Mperp ^ 2 * psiFn (r ^ 2))

/-- Closed-form orthogonal environment BKM `J_{E,orth}(p, ε, β)` from Appendix A at `ε_z = ε_x = ε`. -/
noncomputable def J_Eorth_closed (p ε β : ℝ) : ℝ :=
  let b := depolB p
  let r := Real.sqrt (ε ^ 2 + ε ^ 2)
  let M0 := ε / 2
  let Mpar := ε * (1 + β * ε ^ 2) / (2 * r)
  let Mperp := ε * (1 - β * ε ^ 2) / (2 * r)
  16 * b * ((2 * (M0 ^ 2 + Mpar ^ 2) - 4 * r * M0 * Mpar) / (1 - r ^ 2) + 2 * Mperp ^ 2 * psiFn (r ^ 2))

/-- Exact expansion of `psiFn (r ^ 2)` around `r = 0`:
`psiFn (r^2) = 1 + r^2 / 3 + r^4 / 5 + O(r^6)` (from `psiFn_taylor_bounds 3`). -/
lemma psiFn_fourth_order_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 + r ^ 2 / 3 + r ^ 4 / 5 ≤ psiFn (r ^ 2) ∧
      psiFn (r ^ 2) ≤ 1 + r ^ 2 / 3 + r ^ 4 / 5 + r ^ 6 / (7 * (1 - r ^ 2)) := by
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith
  have hb := psiFn_taylor_bounds 3 hr2_0 hr2_1
  have hsum : ∑ k ∈ Finset.range 3, (r ^ 2) ^ k / (2 * (k : ℝ) + 1) =
      1 + r ^ 2 / 3 + r ^ 4 / 5 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num; ring
  have hrem : (r ^ 2) ^ 3 / ((2 * ((3 : ℕ) : ℝ) + 1) * (1 - r ^ 2)) = r ^ 6 / (7 * (1 - r ^ 2)) := by
    norm_num; ring
  rw [hsum, hrem] at hb
  exact hb

/-- Exact fourth-order limit of `J_B_closed p ε β - 4 * psiFn (ε ^ 2)`:
`(J_B_closed p ε β - 4 * psiFn (ε ^ 2)) / ε^4 → cB_coeff p β` as `ε → 0⁺`. -/
theorem tendsto_JB_closed_sub_four_psiFn {p : ℝ} (hp : p < 3 / 4) (β : ℝ) :
    Tendsto (fun ε : ℝ => (J_B_closed p ε β - 4 * psiFn (ε ^ 2)) / ε ^ 4) (𝓝[>] 0) (𝓝 (cB_coeff p β)) := by
  set η := depolEta p
  have hη_pos : 0 < η := by unfold η depolEta; linarith
  have h1η : 0 < 1 + η ^ 2 := by positivity
  have h1η_ne : 1 + η ^ 2 ≠ 0 := h1η.ne'
  set s := 1 + η ^ 2
  let c3 : ℝ := (4 * η ^ 2 * (β ^ 2 - 2 * s * β) * s + 4 * η ^ 2 * (2 * β - s) * s ^ 2 +
      4 * η ^ 4 * β ^ 2 * s / 3 - 8 * η ^ 2 * β * s ^ 2 / 5) / s
  let c4 : ℝ := (4 * η ^ 2 * (β ^ 2 - 2 * s * β) * s ^ 2 + 4 * η ^ 4 * β ^ 2 * s ^ 2 / 5) / s
  have hpoly_id : ∀ ε : ℝ, ε ≠ 0 →
      (4 * η ^ 2 * ((1 + β * ε ^ 2) ^ 2 - s * ε ^ 2 * (1 + 2 * β * ε ^ 2)) / s *
          (1 + s * ε ^ 2 + (s * ε ^ 2) ^ 2) +
        4 * (1 - η ^ 2 * β * ε ^ 2) ^ 2 / s *
          (1 + s * ε ^ 2 / 3 + (s * ε ^ 2) ^ 2 / 5) -
        4 * (1 + ε ^ 2 / 3 + ε ^ 4 / 5)) / ε ^ 4 =
      cB_coeff p β + c3 * ε ^ 2 + c4 * ε ^ 4 := fun ε hε => by
    have hη_eq : depolEta p = η := rfl
    unfold cB_coeff c3 c4
    rw [hη_eq]
    have hs_eq : s = 1 + η ^ 2 := rfl
    have hs_ne : s ≠ 0 := h1η_ne
    field_simp [hs_ne, hε]
    rw [hs_eq]; ring
  let g_main : ℝ → ℝ := fun ε => cB_coeff p β + c3 * ε ^ 2 + c4 * ε ^ 4
  let g_rat : ℝ → ℝ := fun ε =>
    4 * η ^ 2 * ((1 + β * ε ^ 2) ^ 2 - s * ε ^ 2 * (1 + 2 * β * ε ^ 2)) / s *
      (s ^ 3 * ε ^ 2 / (1 - s * ε ^ 2))
  let g_psi_hi : ℝ → ℝ := fun ε =>
    4 * (1 - η ^ 2 * β * ε ^ 2) ^ 2 / s * (s ^ 3 * ε ^ 2 / (7 * (1 - s * ε ^ 2)))
  let g_psi_lo : ℝ → ℝ := fun ε =>
    -(4 * ε ^ 2 / (7 * (1 - ε ^ 2)))
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he2 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hid.pow 2
  have he4 : Tendsto (fun ε : ℝ => ε ^ 4) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hid.pow 4
  have hmain_lim : Tendsto g_main (𝓝[>] 0) (𝓝 (cB_coeff p β)) := by
    have h := ((tendsto_const_nhds (x := cB_coeff p β)).add (he2.const_mul c3)).add (he4.const_mul c4)
    simpa [g_main] using h
  have hrat_lim : Tendsto g_rat (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => 4 * η ^ 2 * ((1 + β * ε ^ 2) ^ 2 - s * ε ^ 2 * (1 + 2 * β * ε ^ 2)) / s)
        (𝓝[>] 0) (𝓝 (4 * η ^ 2 / s)) := by
      have ha := ((tendsto_const_nhds (x := (1 : ℝ))).add (he2.const_mul β)).pow 2
      have hb := (he2.const_mul s).mul ((tendsto_const_nhds (x := (1 : ℝ))).add (he2.const_mul (2 * β)))
      simpa using ((ha.sub hb).const_mul (4 * η ^ 2)).div_const s
    have h2 : Tendsto (fun ε : ℝ => s ^ 3 * ε ^ 2 / (1 - s * ε ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have hnum := he2.const_mul (s ^ 3)
      have hden := (tendsto_const_nhds (x := (1 : ℝ))).sub (he2.const_mul s)
      have h := hnum.div hden (by norm_num)
      rw [mul_zero, mul_zero, sub_zero, zero_div] at h
      exact h
    have hm := h1.mul h2
    rw [mul_zero] at hm; exact hm
  have hpsi_hi_lim : Tendsto g_psi_hi (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => 4 * (1 - η ^ 2 * β * ε ^ 2) ^ 2 / s) (𝓝[>] 0) (𝓝 (4 / s)) := by
      simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).sub (he2.const_mul (η ^ 2 * β))).pow 2).const_mul 4).div_const s
    have h2 : Tendsto (fun ε : ℝ => s ^ 3 * ε ^ 2 / (7 * (1 - s * ε ^ 2))) (𝓝[>] 0) (𝓝 0) := by
      have hnum := he2.const_mul (s ^ 3)
      have hden := ((tendsto_const_nhds (x := (1 : ℝ))).sub (he2.const_mul s)).const_mul 7
      have h := hnum.div hden (by norm_num)
      rw [mul_zero, mul_zero, sub_zero, mul_one, zero_div] at h
      exact h
    have hm := h1.mul h2
    rw [mul_zero] at hm; exact hm
  have hpsi_lo_lim : Tendsto g_psi_lo (𝓝[>] 0) (𝓝 0) := by
    have hnum := he2.const_mul 4
    have hden := ((tendsto_const_nhds (x := (1 : ℝ))).sub he2).const_mul 7
    have h := (hnum.div hden (by norm_num)).neg
    simpa [g_psi_lo] using h
  have hlo_lim : Tendsto (fun ε => g_main ε + g_rat ε + g_psi_lo ε) (𝓝[>] 0) (𝓝 (cB_coeff p β)) := by
    simpa using (hmain_lim.add hrat_lim).add hpsi_lo_lim
  have hhi_lim : Tendsto (fun ε => g_main ε + g_rat ε + g_psi_hi ε) (𝓝[>] 0) (𝓝 (cB_coeff p β)) := by
    simpa using (hmain_lim.add hrat_lim).add hpsi_hi_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * Real.sqrt s) by positivity)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε2 : ε ^ 2 < 1 / (4 * s) := by
      have hsq : ε ^ 2 < (1 / (2 * Real.sqrt s)) ^ 2 := pow_lt_pow_left₀ hε.2 hε0.le (by norm_num)
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt h1η.le] at hsq; linarith
    have hs1 : 1 < s := by unfold s; nlinarith [sq_pos_of_pos hη_pos]
    have hε2_lt : ε ^ 2 < 1 / 4 := lt_trans hε2 (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hε_lt1 : ε < 1 := by nlinarith
    set r : ℝ := Real.sqrt (ε ^ 2 + η ^ 2 * ε ^ 2)
    have hr2 : r ^ 2 = s * ε ^ 2 := by unfold r s; rw [Real.sq_sqrt (by positivity)]; ring
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hε0])
    have hr2_lt : r ^ 2 < 1 / 4 := by
      rw [hr2]
      have h := mul_lt_mul_of_pos_left hε2 h1η
      have hsimp : s * (1 / (4 * s)) = 1 / 4 := by field_simp [h1η_ne]
      linarith
    have hr_lt1 : r < 1 := by nlinarith
    have h1r2_ne : 1 - r ^ 2 ≠ 0 := by linarith
    have h1e2_ne : 1 - ε ^ 2 ≠ 0 := by linarith
    have hpsi_r := (psiFn_fourth_order_bounds hr_pos.le hr_lt1).1
    have hpsi_e := (psiFn_fourth_order_bounds hε0.le hε_lt1).2
    have hJB_eq : J_B_closed p ε β =
        4 * η ^ 2 * ((1 + β * ε ^ 2) ^ 2 - s * ε ^ 2 * (1 + 2 * β * ε ^ 2)) / s * (1 - r ^ 2)⁻¹ +
        4 * (1 - η ^ 2 * β * ε ^ 2) ^ 2 / s * psiFn (r ^ 2) := by
      have hη_eq : depolEta p = η := rfl
      unfold J_B_closed; dsimp only; rw [hη_eq]
      change 8 * ((2 * ((η * ε / 2) ^ 2 + (η * ε * (1 + β * ε ^ 2) / (2 * r)) ^ 2) -
          4 * r * (η * ε / 2) * (η * ε * (1 + β * ε ^ 2) / (2 * r))) / (1 - r ^ 2) +
          2 * (ε * (1 - η ^ 2 * β * ε ^ 2) / (2 * r)) ^ 2 * psiFn (r ^ 2)) = _
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have hε_ne : ε ≠ 0 := hε0.ne'
      field_simp [hr_ne, h1r2_ne, hε_ne, h1η_ne]
      rw [hr2]; unfold s; ring
    have hgeom : (1 - r ^ 2)⁻¹ = 1 + r ^ 2 + r ^ 4 + r ^ 6 / (1 - r ^ 2) := by
      field_simp [h1r2_ne]; ring
    have hJB_ge :
        4 * η ^ 2 * ((1 + β * ε ^ 2) ^ 2 - s * ε ^ 2 * (1 + 2 * β * ε ^ 2)) / s *
          (1 + r ^ 2 + r ^ 4 + r ^ 6 / (1 - r ^ 2)) +
        4 * (1 - η ^ 2 * β * ε ^ 2) ^ 2 / s * (1 + r ^ 2 / 3 + r ^ 4 / 5) -
        4 * (1 + ε ^ 2 / 3 + ε ^ 4 / 5 + ε ^ 6 / (7 * (1 - ε ^ 2))) ≤ J_B_closed p ε β - 4 * psiFn (ε ^ 2) := by
      rw [hJB_eq, hgeom]
      have hcoef : 0 ≤ 4 * (1 - η ^ 2 * β * ε ^ 2) ^ 2 / s := by positivity
      linarith [mul_le_mul_of_nonneg_left hpsi_r hcoef]
    have hε4_pos : 0 < ε ^ 4 := pow_pos hε0 4
    refine le_trans ?_ (div_le_div_of_nonneg_right hJB_ge hε4_pos.le)
    have hr4 : r ^ 4 = (s * ε ^ 2) ^ 2 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]
    have hr6 : r ^ 6 = (s * ε ^ 2) ^ 3 := by rw [show r ^ 6 = (r ^ 2) ^ 3 by ring, hr2]
    have hp_eq := hpoly_id ε hε0.ne'
    have h1se2 : 1 - s * ε ^ 2 ≠ 0 := by rw [← hr2]; exact h1r2_ne
    rw [hr2, hr4, hr6]
    have hsplit :
        (4 * η ^ 2 * ((1 + β * ε ^ 2) ^ 2 - s * ε ^ 2 * (1 + 2 * β * ε ^ 2)) / s *
          (1 + s * ε ^ 2 + (s * ε ^ 2) ^ 2 + (s * ε ^ 2) ^ 3 / (1 - s * ε ^ 2)) +
        4 * (1 - η ^ 2 * β * ε ^ 2) ^ 2 / s * (1 + s * ε ^ 2 / 3 + (s * ε ^ 2) ^ 2 / 5) -
        4 * (1 + ε ^ 2 / 3 + ε ^ 4 / 5 + ε ^ 6 / (7 * (1 - ε ^ 2)))) / ε ^ 4 =
        (4 * η ^ 2 * ((1 + β * ε ^ 2) ^ 2 - s * ε ^ 2 * (1 + 2 * β * ε ^ 2)) / s *
          (1 + s * ε ^ 2 + (s * ε ^ 2) ^ 2) +
        4 * (1 - η ^ 2 * β * ε ^ 2) ^ 2 / s * (1 + s * ε ^ 2 / 3 + (s * ε ^ 2) ^ 2 / 5) -
        4 * (1 + ε ^ 2 / 3 + ε ^ 4 / 5)) / ε ^ 4 + g_rat ε + g_psi_lo ε := by
      unfold g_rat g_psi_lo
      field_simp [hε0.ne', h1η_ne, h1se2, h1e2_ne]; ring
    rw [hsplit, hp_eq]
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * Real.sqrt s) by positivity)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε2 : ε ^ 2 < 1 / (4 * s) := by
      have hsq : ε ^ 2 < (1 / (2 * Real.sqrt s)) ^ 2 := pow_lt_pow_left₀ hε.2 hε0.le (by norm_num)
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt h1η.le] at hsq; linarith
    have hs1 : 1 < s := by unfold s; nlinarith [sq_pos_of_pos hη_pos]
    have hε2_lt : ε ^ 2 < 1 / 4 := lt_trans hε2 (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hε_lt1 : ε < 1 := by nlinarith
    set r : ℝ := Real.sqrt (ε ^ 2 + η ^ 2 * ε ^ 2)
    have hr2 : r ^ 2 = s * ε ^ 2 := by unfold r s; rw [Real.sq_sqrt (by positivity)]; ring
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hε0])
    have hr2_lt : r ^ 2 < 1 / 4 := by
      rw [hr2]
      have h := mul_lt_mul_of_pos_left hε2 h1η
      have hsimp : s * (1 / (4 * s)) = 1 / 4 := by field_simp [h1η_ne]
      linarith
    have hr_lt1 : r < 1 := by nlinarith
    have h1r2_ne : 1 - r ^ 2 ≠ 0 := by linarith
    have hpsi_r := (psiFn_fourth_order_bounds hr_pos.le hr_lt1).2
    have hpsi_e := (psiFn_fourth_order_bounds hε0.le hε_lt1).1
    have hJB_eq : J_B_closed p ε β =
        4 * η ^ 2 * ((1 + β * ε ^ 2) ^ 2 - s * ε ^ 2 * (1 + 2 * β * ε ^ 2)) / s * (1 - r ^ 2)⁻¹ +
        4 * (1 - η ^ 2 * β * ε ^ 2) ^ 2 / s * psiFn (r ^ 2) := by
      have hη_eq : depolEta p = η := rfl
      unfold J_B_closed; dsimp only; rw [hη_eq]
      change 8 * ((2 * ((η * ε / 2) ^ 2 + (η * ε * (1 + β * ε ^ 2) / (2 * r)) ^ 2) -
          4 * r * (η * ε / 2) * (η * ε * (1 + β * ε ^ 2) / (2 * r))) / (1 - r ^ 2) +
          2 * (ε * (1 - η ^ 2 * β * ε ^ 2) / (2 * r)) ^ 2 * psiFn (r ^ 2)) = _
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have hε_ne : ε ≠ 0 := hε0.ne'
      field_simp [hr_ne, h1r2_ne, hε_ne, h1η_ne]
      rw [hr2]; unfold s; ring
    have hgeom : (1 - r ^ 2)⁻¹ = 1 + r ^ 2 + r ^ 4 + r ^ 6 / (1 - r ^ 2) := by
      field_simp [h1r2_ne]; ring
    have hJB_le : J_B_closed p ε β - 4 * psiFn (ε ^ 2) ≤
        4 * η ^ 2 * ((1 + β * ε ^ 2) ^ 2 - s * ε ^ 2 * (1 + 2 * β * ε ^ 2)) / s *
          (1 + r ^ 2 + r ^ 4 + r ^ 6 / (1 - r ^ 2)) +
        4 * (1 - η ^ 2 * β * ε ^ 2) ^ 2 / s *
          (1 + r ^ 2 / 3 + r ^ 4 / 5 + r ^ 6 / (7 * (1 - r ^ 2))) -
        4 * (1 + ε ^ 2 / 3 + ε ^ 4 / 5) := by
      rw [hJB_eq, hgeom]
      have hcoef : 0 ≤ 4 * (1 - η ^ 2 * β * ε ^ 2) ^ 2 / s := by positivity
      linarith [mul_le_mul_of_nonneg_left hpsi_r hcoef]
    have hε4_pos : 0 < ε ^ 4 := pow_pos hε0 4
    refine le_trans (div_le_div_of_nonneg_right hJB_le hε4_pos.le) ?_
    have hr4 : r ^ 4 = (s * ε ^ 2) ^ 2 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]
    have hr6 : r ^ 6 = (s * ε ^ 2) ^ 3 := by rw [show r ^ 6 = (r ^ 2) ^ 3 by ring, hr2]
    have hp_eq := hpoly_id ε hε0.ne'
    have h1se2 : 1 - s * ε ^ 2 ≠ 0 := by rw [← hr2]; exact h1r2_ne
    rw [hr2, hr4, hr6]
    have hsplit :
        (4 * η ^ 2 * ((1 + β * ε ^ 2) ^ 2 - s * ε ^ 2 * (1 + 2 * β * ε ^ 2)) / s *
          (1 + s * ε ^ 2 + (s * ε ^ 2) ^ 2 + (s * ε ^ 2) ^ 3 / (1 - s * ε ^ 2)) +
        4 * (1 - η ^ 2 * β * ε ^ 2) ^ 2 / s *
          (1 + s * ε ^ 2 / 3 + (s * ε ^ 2) ^ 2 / 5 + (s * ε ^ 2) ^ 3 / (7 * (1 - s * ε ^ 2))) -
        4 * (1 + ε ^ 2 / 3 + ε ^ 4 / 5)) / ε ^ 4 =
        (4 * η ^ 2 * ((1 + β * ε ^ 2) ^ 2 - s * ε ^ 2 * (1 + 2 * β * ε ^ 2)) / s *
          (1 + s * ε ^ 2 + (s * ε ^ 2) ^ 2) +
        4 * (1 - η ^ 2 * β * ε ^ 2) ^ 2 / s * (1 + s * ε ^ 2 / 3 + (s * ε ^ 2) ^ 2 / 5) -
        4 * (1 + ε ^ 2 / 3 + ε ^ 4 / 5)) / ε ^ 4 + g_rat ε + g_psi_hi ε := by
      unfold g_rat g_psi_hi
      field_simp [hε0.ne', h1η_ne, h1se2]; ring
    rw [hsplit, hp_eq]

/-- Exact fourth-order limit of `J_Eorth_closed p ε β - 8 * depolB p * psiFn (ε ^ 2)`:
`(J_Eorth_closed p ε β - 8 * b * psiFn (ε ^ 2)) / ε^4 → cE_orth_coeff p β` as `ε → 0⁺`. -/
theorem tendsto_JEorth_closed_sub_8b_psiFn (p β : ℝ) :
    Tendsto (fun ε : ℝ => (J_Eorth_closed p ε β - 8 * depolB p * psiFn (ε ^ 2)) / ε ^ 4)
      (𝓝[>] 0) (𝓝 (cE_orth_coeff p β)) := by
  have h0 := tendsto_JB_closed_sub_four_psiFn (p := 0) (by norm_num) β
  have h0_eq : ∀ ε : ℝ, J_Eorth_closed p ε β - 8 * depolB p * psiFn (ε ^ 2) =
      (2 * depolB p) * (J_B_closed 0 ε β - 4 * psiFn (ε ^ 2)) := fun ε => by
    unfold J_Eorth_closed J_B_closed depolEta
    norm_num; ring
  have h0_cB : (2 * depolB p) * cB_coeff 0 β = cE_orth_coeff p β := by
    unfold cB_coeff cE_orth_coeff depolEta; ring
  have hrew : (fun ε : ℝ => (J_Eorth_closed p ε β - 8 * depolB p * psiFn (ε ^ 2)) / ε ^ 4) =
      fun ε => (2 * depolB p) * ((J_B_closed 0 ε β - 4 * psiFn (ε ^ 2)) / ε ^ 4) := by
    ext ε; rw [h0_eq ε]; ring
  rw [hrew, ← h0_cB]
  exact h0.const_mul (2 * depolB p)

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
