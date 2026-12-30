import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.Optimizer
import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.CRDual
import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Attain
import Mathlib.Analysis.PSeries

/-!
# The dual bound `c ≤ U` and the exactness criterion

`Q_s = e^{-h_{s+1}} ρ^{s+1}` is normalized by a unique `ρ ∈ (0,1)`; every row has divergence
`D(W_r ‖ Q) = U (r+1)` with `U = -(1+p) log ρ`, so `c(p) ≤ U`.  The triangular system
`B W = Q` has a unique real solution `B`, and `c(p) = U` holds exactly when `B ≥ 0`, in which
case `B` is the capacity-achieving law.
-/

open scoped BigOperators ENNReal
open Finset Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.SingleDuplicationStickyCapacity

open InfoTheory.Problems.BinaryDuplicationChannel
open InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity (klt kt D klt_nonneg kt_of_pos
  eq_of_D_eq_zero P_hasSum mean_hasSum one_le_mean tonelli pm mean_pm PosIntDist_ext
  summable_succ_pow_mul_geom)

variable {p : ℝ}

lemma ebL_le (h0 : 0 < p) (h1 : p < 1) (s : ℕ) : Real.exp (bL p s) ≤ 1 := by
  rw [Real.exp_le_one_iff, ← bL_zero p]; exact bL_antitone h0 h1 (Nat.zero_le s)

/-- Partial sums of `e^{-h_L}` diverge. -/
lemma partial_diverge (h0 : 0 < p) (h1 : p < 1) (A : ℝ) :
    ∃ N : ℕ, A < ∑ s ∈ range N, Real.exp (bL p (s + 1)) := by
  have hd := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N, hN⟩ := (hd.eventually (eventually_gt_atTop A)).exists
  refine ⟨N, hN.trans_le ?_⟩
  rw [mul_sum]
  refine sum_le_sum fun s _ => le_trans ?_ (exp_bL_ge h0 h1 s)
  rw [div_mul_div_comm, one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  push_cast; linarith [Nat.cast_nonneg (α := ℝ) s]

/-- The dual output law `Q_s = e^{-h_{s+1}} ρ^{s+1}`. -/
noncomputable def Qd (p ρ : ℝ) (s : ℕ) : ℝ := Real.exp (bL p (s + 1)) * ρ ^ (s + 1)

/-- The normalizing series. -/
noncomputable def Zf (p x : ℝ) : ℝ := ∑' s : ℕ, Real.exp (bL p (s + 1)) * x ^ (s + 1)

lemma Zf_summable (h0 : 0 < p) (h1 : p < 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable fun s : ℕ => Real.exp (bL p (s + 1)) * x ^ (s + 1) := by
  refine Summable.of_nonneg_of_le (fun s => by positivity) (fun s => ?_)
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hx0 hx1))
  have := mul_le_mul_of_nonneg_right (ebL_le h0 h1 (s + 1)) (pow_nonneg hx0 (s + 1))
  linarith

lemma Zf_strictMono (h0 : 0 < p) (h1 : p < 1) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) :
    Zf p x < Zf p y := by
  refine Summable.tsum_lt_tsum (i := 0) (fun s => ?_) ?_ (Zf_summable h0 h1 hx (hxy.trans hy))
    (Zf_summable h0 h1 (hx.trans hxy.le) hy)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le _) (Real.exp_pos _).le
  · simpa using mul_lt_mul_of_pos_left hxy (Real.exp_pos (bL p 1))

lemma Zf_continuousOn (h0 : 0 < p) (h1 : p < 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ContinuousOn (Zf p) (Set.Icc 0 x) := by
  refine continuousOn_tsum (u := fun s : ℕ => x ^ (s + 1)) (fun s => by fun_prop)
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hx0 hx1)) fun s y hy => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hy.1 _))]
  have h2 := mul_le_mul (ebL_le h0 h1 (s + 1)) (pow_le_pow_left₀ hy.1 hy.2 (s + 1))
    (pow_nonneg hy.1 _) zero_le_one
  linarith

lemma Qd_hasSum_iff (h0 : 0 < p) (h1 : p < 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (Qd p x) 1 ↔ Zf p x = 1 := by
  have h2 : HasSum (Qd p x) (Zf p x) := (Zf_summable h0 h1 hx0 hx1).hasSum
  exact ⟨fun h => h2.unique h, fun h => h ▸ h2⟩

/-- **Existence and uniqueness of the normalizing root `ρ`.** -/
theorem exists_unique_root (h0 : 0 < p) (h1 : p < 1) :
    ∃! ρ : ℝ, (0 < ρ ∧ ρ < 1) ∧ HasSum (Qd p ρ) 1 := by
  obtain ⟨N, hN⟩ := partial_diverge h0 h1 1
  have hc : Continuous fun x : ℝ => ∑ s ∈ range N, Real.exp (bL p (s + 1)) * x ^ (s + 1) := by
    fun_prop
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), (1 : ℝ) <
      ∑ s ∈ range N, Real.exp (bL p (s + 1)) * x ^ (s + 1) :=
    (hc.tendsto 1).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds (by simpa using hN))
  obtain ⟨x₁, hx₁, hx₁0, hx₁1⟩ := (hev.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  have hbig : 1 < Zf p x₁ := hx₁.trans_le
    ((Zf_summable h0 h1 hx₁0.le hx₁1).sum_le_tsum _ fun s _ => by positivity)
  have hz0 : Zf p 0 = 0 := by simp [Zf]
  obtain ⟨ρ, hρ, hρe⟩ := intermediate_value_Icc hx₁0.le (Zf_continuousOn h0 h1 hx₁0.le hx₁1)
    (show (1 : ℝ) ∈ Set.Icc (Zf p 0) (Zf p x₁) from ⟨by rw [hz0]; norm_num, hbig.le⟩)
  have hρ1 : ρ < 1 := hρ.2.trans_lt hx₁1
  have hρ0 : 0 < ρ := by
    rcases hρ.1.eq_or_lt with h | h
    · rw [← h, hz0] at hρe; norm_num at hρe
    · exact h
  refine ⟨ρ, ⟨⟨hρ0, hρ1⟩, (Qd_hasSum_iff h0 h1 hρ0.le hρ1).2 hρe⟩, ?_⟩
  rintro y ⟨⟨y0, y1⟩, hy⟩
  have hy' := (Qd_hasSum_iff h0 h1 y0.le y1).1 hy
  rcases lt_trichotomy y ρ with h | h | h
  · have := Zf_strictMono h0 h1 y0.le h hρ1; linarith
  · exact h
  · have := Zf_strictMono h0 h1 hρ0.le h y1; linarith

/-- The dual value `U = -(1+p) log ρ` (nats per input bit). -/
noncomputable def Uf (p ρ : ℝ) : ℝ := -(1 + p) * Real.log ρ

/-- **Zero divergence gap**: `D(W_r ‖ Q) = U (r+1)` on every row. -/
lemma row_div (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hQ : HasSum (Qd p ρ) 1) (r : ℕ) :
    D (W p r) (Qd p ρ) = ENNReal.ofReal (Uf p ρ * ((r + 1 : ℕ) : ℝ)) ∧
      0 ≤ Uf p ρ * ((r + 1 : ℕ) : ℝ) := by
  have hQ0 : ∀ s, 0 < Qd p ρ s := fun s => by unfold Qd; positivity
  obtain ⟨h, a1, a2, -⟩ := bL_row h0 h1 r
  have hs : HasSum (fun s => klt (W p r s) (Qd p ρ s)) (Uf p ρ * ((r + 1 : ℕ) : ℝ)) := by
    have := (((a1.sub a2).sub ((W_mean (p := p) r).mul_right (Real.log ρ))).sub
      (W_hasSum (p := p) r)).add hQ
    convert this using 1
    · funext s
      unfold klt
      rcases (W_nonneg h0 h1 r s).eq_or_lt with hw | hw
      · rw [← hw]; simp
      · have : Real.log (Qd p ρ s) = bL p (s + 1) + ((s + 1 : ℕ) : ℝ) * Real.log ρ := by
          unfold Qd
          rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
        rw [Real.log_div hw.ne' (hQ0 s).ne', this]; ring
    · unfold Uf; ring
  refine ⟨?_, hs.nonneg fun s => klt_nonneg (W_nonneg h0 h1 r s) (hQ0 s)⟩
  unfold D
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun s => klt_nonneg (W_nonneg h0 h1 r s) (hQ0 s)) hs.summable]
  exact tsum_congr fun s => kt_of_pos (hQ0 s)

lemma Uf_pos {ρ : ℝ} (h0 : 0 < p) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < Uf p ρ := by
  unfold Uf
  have := Real.log_neg hρ0 hρ1
  nlinarith

/-- **Weak duality**: `c(p) ≤ U = -(1+p) log ρ`. -/
theorem cap_le_U (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hQ : HasSum (Qd p ρ) 1) :
    cap 0 p ≤ Uf p ρ :=
  cap_le_of_dual h0 h1 (fun s => show 0 ≤ Qd p ρ s by unfold Qd; positivity)
    (fun r => by simpa using (row_div h0 h1 hρ0 hQ r).2)
    (fun r => by simpa using (row_div h0 h1 hρ0 hQ r).1.le)

/-- Averaged divergence to the dual output. -/
lemma avgD_Qd (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hQ : HasSum (Qd p ρ) 1)
    (P : PosIntDist) : avgD p P (Qd p ρ) = ENNReal.ofReal (Uf p ρ * meanRunLen P) := by
  have hrow := row_div h0 h1 hρ0 hQ
  have hs : HasSum (fun r : ℕ => P.pmf r * (Uf p ρ * ((r + 1 : ℕ) : ℝ))) (Uf p ρ * meanRunLen P) := by
    have := (mean_hasSum P).mul_left (Uf p ρ)
    exact this.congr_fun fun r => by ring
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun r => mul_nonneg (P.nonneg r) (hrow r).2) hs.summable]
  refine tsum_congr fun r => ?_
  rw [(hrow r).1, ENNReal.ofReal_mul (P.nonneg r)]

/-! ### The formal inverse -/

/-- The unique real solution of the triangular system `Σ_{r ≤ s} B_r W_r(s) = Q_s`. -/
noncomputable def Binv (p : ℝ) (Q : ℕ → ℝ) (s : ℕ) : ℝ :=
  (Q s - ∑ r : Fin s, Binv p Q r * W p r s) / W p s s
termination_by s
decreasing_by exact r.isLt

lemma Binv_eq (p : ℝ) (Q : ℕ → ℝ) (s : ℕ) :
    Binv p Q s = (Q s - ∑ r ∈ range s, Binv p Q r * W p r s) / W p s s := by
  rw [Binv, Fin.sum_univ_eq_sum_range (fun r => Binv p Q r * W p r s) s]

lemma W_diag_ne (h1 : p < 1) (s : ℕ) : W p s s ≠ 0 := by
  rw [W_diag]; exact pow_ne_zero _ (by linarith)

/-- `B W = Q`. -/
lemma Binv_out (h1 : p < 1) (Q : ℕ → ℝ) (s : ℕ) :
    ∑ r ∈ range (s + 1), Binv p Q r * W p r s = Q s := by
  rw [sum_range_succ, Binv_eq p Q s, div_mul_cancel₀ _ (W_diag_ne h1 s)]; ring

/-- Uniqueness of the solution of `B W = Q`. -/
lemma Binv_unique (h1 : p < 1) {Q B : ℕ → ℝ}
    (h : ∀ s, ∑ r ∈ range (s + 1), B r * W p r s = Q s) : B = Binv p Q := by
  funext r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have h2 := h r
    rw [← Binv_out h1 Q r, sum_range_succ, sum_range_succ, sum_congr rfl fun i hi => by
      rw [ih i (mem_range.1 hi)]] at h2
    exact mul_right_cancel₀ (W_diag_ne h1 r) (add_left_cancel h2)

/-- A law with output `Q` has `pmf = Binv`. -/
lemma pmf_eq_Binv (h1 : p < 1) {Q : ℕ → ℝ} {P : PosIntDist} (h : out p P = Q) :
    P.pmf = Binv p Q :=
  Binv_unique h1 fun s => by rw [← h]; rfl

/-- **Exactness criterion.**  `c(p) = U` if and only if the formal inverse `B = Q W^{-1}` is
nonnegative; in that case `B` is the unique capacity-achieving input law and its output is `Q`. -/
theorem exact_iff (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hQ : HasSum (Qd p ρ) 1) :
    (cap 0 p = Uf p ρ ↔ ∀ r, 0 ≤ Binv p (Qd p ρ) r) ∧
      ((∀ r, 0 ≤ Binv p (Qd p ρ) r) →
        ∃ P : PosIntDist, P.pmf = Binv p (Qd p ρ) ∧ IsOpt 0 p P ∧ out p P = Qd p ρ) := by
  set Q := Qd p ρ with hQdef
  set B := Binv p Q with hBdef
  have hQ0 : ∀ s, 0 < Q s := fun s => by simp only [Q, Qd]; positivity
  have hle : cap 0 p ≤ Uf p ρ := cap_le_U h0 h1 hρ0 hQ
  have hU := Uf_pos h0 hρ0 hρ1
  -- the sufficiency direction, with the optimizer
  have suff : (∀ r, 0 ≤ B r) →
      ∃ P : PosIntDist, P.pmf = B ∧ IsOpt 0 p P ∧ out p P = Q ∧ cap 0 p = Uf p ρ := by
    intro hB
    have hcol : ∀ s, HasSum (fun r => B r * W p r s) (Q s) := fun s => by
      rw [show Q s = _ from (Binv_out h1 Q s).symm]
      apply hasSum_sum_of_ne_finset_zero
      intro r hr; rw [W_zero (by simpa using hr), mul_zero]
    have hB1 : HasSum B 1 :=
      tonelli (G := fun s r => B r * W p r s)
        (fun s r => mul_nonneg (hB r) (W_nonneg h0 h1 r s)) hcol
        (fun r => by simpa using (W_hasSum (p := p) r).mul_left (B r)) hQ
    have hQm : Summable fun s : ℕ => ((s + 1 : ℕ) : ℝ) * Q s := by
      have h2 := (summable_succ_pow_mul_geom 1 hρ0 hρ1).mul_left ρ
      refine Summable.of_nonneg_of_le (fun s => mul_nonneg (by positivity) (hQ0 s).le)
        (fun s => ?_) h2
      have h3 := ebL_le h0 h1 (s + 1)
      simp only [Q, Qd]
      calc ((s + 1 : ℕ) : ℝ) * (Real.exp (bL p (s + 1)) * ρ ^ (s + 1))
          ≤ ((s + 1 : ℕ) : ℝ) * (1 * ρ ^ (s + 1)) := by gcongr
        _ = _ := by push_cast; ring
    have hBm : HasSum (fun r : ℕ => B r * (((r + 1 : ℕ) : ℝ) * (1 + p)))
        (∑' s : ℕ, ((s + 1 : ℕ) : ℝ) * Q s) :=
      tonelli (G := fun s r => ((s + 1 : ℕ) : ℝ) * (B r * W p r s))
        (fun s r => mul_nonneg (by positivity) (mul_nonneg (hB r) (W_nonneg h0 h1 r s)))
        (fun s => (hcol s).mul_left _)
        (fun r => by
          refine ((W_mean (p := p) r).mul_left (B r)).congr_fun fun s => by ring) hQm.hasSum
    let P : PosIntDist := ⟨B, hB, hB1.summable, hB1.tsum_eq, by
      refine (hBm.summable.mul_right (1 + p)⁻¹).congr fun r => ?_
      have : (1 + p) ≠ 0 := by linarith
      field_simp⟩
    have hout : out p P = Q := funext fun s => Binv_out h1 Q s
    have hinfo : (info p P).toReal = Uf p ρ * meanRunLen P := by
      have h2 : info p P = avgD p P Q := by rw [← hout]; rfl
      rw [h2, avgD_Qd h0 h1 hρ0 hQ, ENNReal.toReal_ofReal
        (mul_nonneg hU.le (mean_pos P).le)]
    have hrate : rate 0 p P = Uf p ρ := by
      rw [rate, hinfo, add_zero, mul_div_assoc, div_self (mean_pos P).ne', mul_one]
    have hcap : cap 0 p = Uf p ρ := le_antisymm hle (hrate ▸ rate_le_cap h0 h1 0 P)
    exact ⟨P, rfl, hrate.trans hcap.symm, hout, hcap⟩
  refine ⟨⟨fun hc => ?_, fun hB => by obtain ⟨-, -, -, -, h⟩ := suff hB; exact h⟩, fun hB => ?_⟩
  · -- necessity: the optimizer's output is `Q`
    obtain ⟨P, hP⟩ := exists_opt h0 h1 (cap_pos h0 h1 le_rfl)
    have g := golden h0 h1 P (fun s => (hQ0 s).le)
    rw [avgD_Qd h0 h1 hρ0 hQ] at g
    have hi := hP.info_eq
    rw [add_zero, hc] at hi
    have hfin : D (out p P) Q ≠ ⊤ := by
      intro h; rw [h, add_top] at g; exact ENNReal.ofReal_ne_top g
    have g2 := congrArg ENNReal.toReal g
    rw [ENNReal.toReal_ofReal (mul_nonneg hU.le (mean_pos P).le),
      ENNReal.toReal_add (info_ne_top h0 h1 P) hfin, hi] at g2
    have hD : D (out p P) Q = 0 := by
      have : (D (out p P) Q).toReal = 0 := by linarith
      rcases ENNReal.toReal_eq_zero_iff _ |>.1 this with h | h
      · exact h
      · exact absurd h hfin
    have hout := eq_of_D_eq_zero (out_nonneg h0 h1 P) (fun s => (hQ0 s).le) hD
    intro r
    rw [hBdef, ← pmf_eq_Binv h1 hout]
    exact P.nonneg r
  · obtain ⟨P, a, b, c, -⟩ := suff hB
    exact ⟨P, a, b, c⟩

end InfoTheory.PaperProofs.SingleDuplicationStickyCapacity
