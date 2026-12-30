import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Exponent
import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.OneShotUpperTwo
import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.OneShotLower

/-!
# Theorem 2: the exact quenched exponent
-/

open scoped BigOperators
open Finset Real Filter Topology

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- `E[D_α(Q_{C_n} ‖ P_Y^{⊗n})]` for the i.i.d. ensemble with `M_n = ⌈2^{nR}⌉`. -/
noncomputable def qseq (P : X → ℝ) (W : X → Y → ℝ) (α R : ℝ) (n : ℕ) : ℝ :=
  quenched (prodP P n) (prodW W n) α (Msize R n)

/-- The exponent `[min_{r∈{2,α}} max_{s∈[0,1]} φ_r(s;R)]_+`. -/
noncomputable def Eiid (P : X → ℝ) (W : X → Y → ℝ) (α R : ℝ) : ℝ :=
  max (min (Edual P W 2 R) (Edual P W α R)) 0

theorem eventually_logb_div_lt (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (A + Real.logb 2 n) / n < ε := by
  have h1 : Tendsto (fun n : ℕ => A * (1 / (n:ℝ))) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat A)
    simpa [div_eq_mul_inv] using this
  have h2 : Tendsto (fun n : ℕ => (1 / Real.log 2) * (Real.log (n:ℝ) ^ 1 / (1 * (n:ℝ) + 0)))
      atTop (𝓝 0) := by
    have := ((tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).const_mul (1 / Real.log 2)
    simpa using this
  have h3 := h1.add h2
  rw [add_zero] at h3
  have h4 : Tendsto (fun n : ℕ => (A + Real.logb 2 n) / n) atTop (𝓝 0) := by
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    unfold Real.logb
    field_simp
    ring
  exact h4.eventually (gt_mem_nhds hε)

section Main

variable (P : X → ℝ) (hP : ∀ x, 0 < P x) (hP1 : ∑ x, P x = 1)
  (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1)
  (hν : ∀ y, 0 < outLaw P W y)

include hP hP1 hW hW1 hν

/-- At a complementary-slackness point the dual value is attained. -/
theorem saddle_Edual {r : ℝ} (hr : 2 ≤ r) (R : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hsl : max (r * R - hfun P W r (tilt P W r s)) 0 = s * (r * R - hfun P W r (tilt P W r s))) :
    Edual P W r R = phi P W r R s := by
  have he : primalObj P W r R (tilt P W r s) - R = phi P W r R s := by
    unfold primalObj phi
    rw [hsl, klb_tilt P hP hP1 W hW hW1 hν hr s]
    ring
  have hG : IsGreatest (phi P W r R '' Set.Icc 0 1) (phi P W r R s) := by
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [← he]
    exact weak_duality P hP hP1 W hW hW1 hν hr ht (tilt_mem P hP hP1 W hW hW1 hν hr s)
  exact hG.csSup_eq

theorem qseq_upper {α R : ℝ} (hα : 2 ≤ α) (hR : 0 ≤ R) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ n : ℕ,
      qseq P W α R n ≤ C * (1 + n * K) * (2:ℝ) ^ (-((n:ℝ) * Eiid P W α R)) := by
  have hP0 : ∀ x, 0 ≤ P x := fun x => (hP x).le
  obtain ⟨y0, -, hy0⟩ := Finset.exists_min_image Finset.univ (outLaw P W) (by
    rw [Finset.univ_nonempty_iff]
    by_contra h; rw [not_nonempty_iff] at h
    have := outLaw_sum P hP0 hP1 W hW hW1; simp at this)
  set m := outLaw P W y0
  have hm : 0 < m := hν y0
  have hmν : ∀ y, m ≤ outLaw P W y := fun y => hy0 y (Finset.mem_univ y)
  have hm1 : m ≤ 1 := outLaw_le_one P hP0 hP1 W hW hW1 hν y0
  set K := Real.logb 2 (1 / m)
  have hK : 0 ≤ K := Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hm]; linarith)
  have hCup : 0 < Cup α := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨4 * Cup α, K, mul_pos (by norm_num) hCup, hK, fun n => ?_⟩
  obtain ⟨s2, hs2, -, he2, -⟩ := Edual_isGreatest P hP hP1 W hW hW1 hν le_rfl R
  obtain ⟨sa, hsa, -, hea, -⟩ := Edual_isGreatest P hP hP1 W hW hW1 hν hα R
  have hB2 := B_upper P hP hP1 W hW hW1 hν le_rfl hR hs2 n
  have hBa := B_upper P hP hP1 W hW hW1 hν hα hR hsa n
  rw [← he2] at hB2
  rw [← hea] at hBa
  have hup := oneshot_upper_ge_two (prodP P n) (prodP_nonneg P hP0 n) (prodP_sum P hP1 n)
    (prodW W n) (prodW_nonneg W hW n) (prodW_sum W hW1 n) (prod_outLaw_pos P W hν n) hα
    (m := m ^ n) (pow_pos hm n) (prod_outLaw_ge P W hm.le hmν n) (Msize_pos R n)
  have hlog : Real.logb 2 (1 / m ^ n) = n * K := by
    rw [← one_div_pow, Real.logb_pow]
  rw [hlog] at hup
  set e := min (Edual P W 2 R) (Edual P W α R)
  have hE : Eiid P W α R = max e 0 := rfl
  have hmin : min 1 (Bfun (prodP P n) (prodW W n) 2 (Msize R n) +
      Bfun (prodP P n) (prodW W n) α (Msize R n)) ≤ 4 * (2:ℝ) ^ (-((n:ℝ) * Eiid P W α R)) := by
    have hnn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rcases le_total 0 e with he | he
    · rw [hE, max_eq_left he]
      have h2 : (2:ℝ) ^ (-((n:ℝ) * Edual P W 2 R)) ≤ (2:ℝ) ^ (-((n:ℝ) * e)) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by
          have := min_le_left (Edual P W 2 R) (Edual P W α R); nlinarith)
      have ha : (2:ℝ) ^ (-((n:ℝ) * Edual P W α R)) ≤ (2:ℝ) ^ (-((n:ℝ) * e)) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by
          have := min_le_right (Edual P W 2 R) (Edual P W α R); nlinarith)
      exact (min_le_right _ _).trans (by linarith)
    · rw [hE, max_eq_right he, mul_zero, neg_zero, rpow_zero]
      exact (min_le_left _ _).trans (by norm_num)
  have hcoef : 0 ≤ Cup α * (1 + n * K) :=
    mul_nonneg hCup.le (by have := mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hK; linarith)
  calc qseq P W α R n ≤ Cup α * (1 + n * K) * min 1 (Bfun (prodP P n) (prodW W n) 2 (Msize R n) +
        Bfun (prodP P n) (prodW W n) α (Msize R n)) := hup
    _ ≤ Cup α * (1 + n * K) * (4 * (2:ℝ) ^ (-((n:ℝ) * Eiid P W α R))) :=
        mul_le_mul_of_nonneg_left hmin hcoef
    _ = _ := by ring

theorem qseq_lower (hnd : NonDegenerate P W) {α R : ℝ} (hα : 2 ≤ α) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N,
      c * (2:ℝ) ^ (-((n:ℝ) * (Eiid P W α R + 2 * δ))) ≤ qseq P W α R n := by
  have hP0 : ∀ x, 0 ≤ P x := fun x => (hP x).le
  -- choose the minimizing branch
  obtain ⟨r, hr, hrr, hEr⟩ : ∃ r, (r = 2 ∨ r = α) ∧ 2 ≤ r ∧
      Edual P W r R = min (Edual P W 2 R) (Edual P W α R) := by
    rcases le_total (Edual P W 2 R) (Edual P W α R) with h | h
    · exact ⟨2, Or.inl rfl, le_rfl, (min_eq_left h).symm⟩
    · exact ⟨α, Or.inr rfl, hα, (min_eq_right h).symm⟩
  obtain ⟨s, hs, hsl⟩ := exists_saddle P hP hP1 W hW hW1 hν hrr R
  have hEs := saddle_Edual P hP hP1 W hW hW1 hν hrr R hs hsl
  have hα1 : 0 < α - 1 := by linarith
  have hclo : 0 < clo α r := by
    unfold clo
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    apply div_pos (by linarith)
    exact mul_pos (mul_pos (by norm_num) hα1) (by positivity)
  refine ⟨clo α r * ((1 / 2) * (2:ℝ) ^ (-r)), mul_pos hclo (by positivity), fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ := Bprime_lower P hP hP1 W hW hW1 hν hnd hrr hR hs hsl hδ
  refine ⟨N, fun n hn => ?_⟩
  have hB := hN n hn
  rw [← hEs, hEr] at hB
  have hlow := oneshot_lower (prodP P n) (prodP_nonneg P hP0 n) (prodP_sum P hP1 n)
    (prodW W n) (prodW_nonneg W hW n) (prodW_sum W hW1 n) (prod_outLaw_pos P W hν n) hα hr
    (Msize_pos R n)
  have hnn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  set e := min (Edual P W 2 R) (Edual P W α R)
  have hEe : e ≤ Eiid P W α R := le_max_left _ _
  have hE0 : 0 ≤ Eiid P W α R := le_max_right _ _
  have h1 : (2:ℝ) ^ (-((n:ℝ) * (Eiid P W α R + 2 * δ))) ≤ (2:ℝ) ^ (-((n:ℝ) * (e + 2 * δ))) :=
    rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have h2 : (2:ℝ) ^ (-((n:ℝ) * (Eiid P W α R + 2 * δ))) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
  have h3 : (1 / 2) * (2:ℝ) ^ (-r) ≤ 1 := by
    have : (2:ℝ) ^ (-r) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    linarith
  have h4 : 0 ≤ (1 / 2) * (2:ℝ) ^ (-r) := by positivity
  have hm : (1 / 2) * (2:ℝ) ^ (-r) * (2:ℝ) ^ (-((n:ℝ) * (Eiid P W α R + 2 * δ))) ≤
      min 1 (Bprime (prodP P n) (prodW W n) r (Msize R n)) := by
    apply le_min
    · calc (1 / 2) * (2:ℝ) ^ (-r) * (2:ℝ) ^ (-((n:ℝ) * (Eiid P W α R + 2 * δ)))
          ≤ 1 * 1 := mul_le_mul h3 h2 (rpow_nonneg (by norm_num) _) zero_le_one
        _ = 1 := one_mul 1
    · exact le_trans (mul_le_mul_of_nonneg_left h1 h4) hB
  calc clo α r * ((1 / 2) * (2:ℝ) ^ (-r)) * (2:ℝ) ^ (-((n:ℝ) * (Eiid P W α R + 2 * δ)))
      = clo α r * ((1 / 2) * (2:ℝ) ^ (-r) * (2:ℝ) ^ (-((n:ℝ) * (Eiid P W α R + 2 * δ)))) := by
        ring
    _ ≤ clo α r * min 1 (Bprime (prodP P n) (prodW W n) r (Msize R n)) :=
        mul_le_mul_of_nonneg_left hm hclo.le
    _ ≤ qseq P W α R n := hlow

/-- Theorem 2(2) (dual form, Theorem 3(2)): for a non-degenerate pair the limit exists and
`lim -(1/n) log₂ E[D_α(Q_{C_n}‖P_Y^{⊗n})] = [min_{r∈{2,α}} max_{s∈[0,1]} φ_r(s;R)]_+`. -/
theorem exponent_limit (hnd : NonDegenerate P W) {α R : ℝ} (hα : 2 ≤ α) (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => -(1 / (n:ℝ)) * Real.logb 2 (qseq P W α R n)) atTop
      (𝓝 (Eiid P W α R)) := by
  obtain ⟨C, K, hC, hK, hU⟩ := qseq_upper P hP hP1 W hW hW1 hν hα hR
  obtain ⟨c, hc, hL⟩ := qseq_lower P hP hP1 W hW hW1 hν hnd hα hR
  set E := Eiid P W α R
  -- positivity eventually
  obtain ⟨N1, hN1⟩ := hL 1 one_pos
  rw [tendsto_order]
  constructor
  · intro a ha
    have hev := eventually_logb_div_lt (Real.logb 2 (C * (1 + K))) (sub_pos.mpr ha)
    filter_upwards [hev, eventually_ge_atTop (max N1 1)] with n hn hnN
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hnN
    have hnr : (0:ℝ) < n := by exact_mod_cast hn1
    have hq : 0 < qseq P W α R n :=
      lt_of_lt_of_le (by positivity) (hN1 n (le_trans (le_max_left _ _) hnN))
    have hup := hU n
    have hlog : Real.logb 2 (qseq P W α R n) ≤
        Real.logb 2 (C * (1 + K)) + Real.logb 2 n - n * E := by
      have hb : C * (1 + n * K) * (2:ℝ) ^ (-((n:ℝ) * E)) ≤
          C * (1 + K) * n * (2:ℝ) ^ (-((n:ℝ) * E)) := by
        apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (by norm_num) _)
        have : (1:ℝ) ≤ n := by exact_mod_cast hn1
        nlinarith
      calc Real.logb 2 (qseq P W α R n)
          ≤ Real.logb 2 (C * (1 + K) * n * (2:ℝ) ^ (-((n:ℝ) * E))) :=
            Real.logb_le_logb_of_le (by norm_num) hq (hup.trans hb)
        _ = _ := by
            rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
              (by positivity), Real.logb_rpow (by norm_num) (by norm_num)]
            ring
    have : (Real.logb 2 (C * (1 + K)) + Real.logb 2 n) / n < E - a := hn
    rw [div_lt_iff₀ hnr] at this
    have e : -(1 / (n:ℝ)) * Real.logb 2 (qseq P W α R n) =
        -(Real.logb 2 (qseq P W α R n)) / n := by ring
    rw [e, lt_div_iff₀ hnr]
    nlinarith
  · intro b hb
    set δ := (b - E) / 4
    have hδ : 0 < δ := by simp only [δ]; linarith
    obtain ⟨N, hN⟩ := hL δ hδ
    have hev : ∀ᶠ n : ℕ in atTop, -Real.logb 2 c / n < (b - E) / 2 := by
      have := tendsto_const_div_atTop_nhds_zero_nat (-Real.logb 2 c)
      exact this.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev, eventually_ge_atTop (max N 1)] with n hn hnN
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hnN
    have hnr : (0:ℝ) < n := by exact_mod_cast hn1
    have hlow := hN n (le_trans (le_max_left _ _) hnN)
    have hpos : 0 < c * (2:ℝ) ^ (-((n:ℝ) * (E + 2 * δ))) := by positivity
    have hlog : Real.logb 2 c - n * (E + 2 * δ) ≤ Real.logb 2 (qseq P W α R n) := by
      calc Real.logb 2 c - n * (E + 2 * δ) = Real.logb 2 (c * (2:ℝ) ^ (-((n:ℝ) * (E + 2 * δ)))) := by
            rw [Real.logb_mul hc.ne' (by positivity), Real.logb_rpow (by norm_num) (by norm_num)]
            ring
        _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) hpos hlow
    rw [div_lt_iff₀ hnr] at hn
    have e : -(1 / (n:ℝ)) * Real.logb 2 (qseq P W α R n) =
        -(Real.logb 2 (qseq P W α R n)) / n := by ring
    rw [e, div_lt_iff₀ hnr]
    rw [show δ = (b - E) / 4 from rfl] at hlog
    nlinarith

/-- Theorem 2(2), primal form: `E = [min(F_2(R), F_α(R)) - R]_+`. -/
theorem exponent_limit_primal (hnd : NonDegenerate P W) {α R : ℝ} (hα : 2 ≤ α) (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => -(1 / (n:ℝ)) * Real.logb 2 (qseq P W α R n)) atTop
      (𝓝 (max (min (Fprimal P W 2 R) (Fprimal P W α R) - R) 0)) := by
  have h2 := (primal_dual P hP hP1 W hW hW1 hν le_rfl R).1
  have ha := (primal_dual P hP hP1 W hW hW1 hν hα R).1
  have : min (Fprimal P W 2 R) (Fprimal P W α R) - R = min (Edual P W 2 R) (Edual P W α R) := by
    rw [← h2, ← ha, min_sub_sub_right]
  rw [this]
  exact exponent_limit P hP hP1 W hW hW1 hν hnd hα hR

/-- Theorem 2(1): for a degenerate pair the divergence vanishes identically. -/
theorem degenerate_zero (hdeg : ∀ x y, W x y = outLaw P W y) {α R : ℝ} (n : ℕ) :
    qseq P W α R n = 0 := by
  have hP0 : ∀ x, 0 ≤ P x := fun x => (hP x).le
  unfold qseq quenched
  have hM : 0 < Msize R n := Msize_pos R n
  have hpt : ∀ c : Fin (Msize R n) → (Fin n → X),
      renyiDiv α (codeOut (prodW W n) c) (outLaw (prodP P n) (prodW W n)) = 0 := by
    intro c
    have hco : ∀ y, codeOut (prodW W n) c y = outLaw (prodP P n) (prodW W n) y := by
      intro y
      rw [prod_outLaw]
      unfold codeOut prodW
      simp_rw [hdeg]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (0:ℝ) < Msize R n := by exact_mod_cast hM
      field_simp
    unfold renyiDiv
    simp_rw [hco]
    have : ∀ y, outLaw (prodP P n) (prodW W n) y *
        (outLaw (prodP P n) (prodW W n) y / outLaw (prodP P n) (prodW W n) y) ^ α =
        outLaw (prodP P n) (prodW W n) y := by
      intro y
      rw [div_self (prod_outLaw_pos P W hν n y).ne', one_rpow, mul_one]
    simp_rw [this]
    rw [outLaw_sum (prodP P n) (prodP_nonneg P hP0 n) (prodP_sum P hP1 n) (prodW W n)
      (prodW_nonneg W hW n) (prodW_sum W hW1 n)]
    simp
  unfold iidExp
  simp [hpt]

end Main

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
