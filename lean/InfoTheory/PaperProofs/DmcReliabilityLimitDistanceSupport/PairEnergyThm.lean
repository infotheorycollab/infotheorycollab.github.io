import InfoTheory.PaperProofs.DmcReliabilityLimitDistanceSupport.RandomCoding

/-!
# Theorem 2 (low-rate pair-energy equivalence and exact pairwise asymptotics)
-/

open scoped BigOperators
open Filter Topology Set

universe uα uβ

namespace InfoTheory.PaperProofs.DmcReliabilityLimitDistance

open InfoTheory InfoTheory.Problems.DmcReliabilityLimitExistence

variable {α : Type uα} {β : Type uβ} [Fintype α] [Fintype β]

/-- Minimum pair-energy exponent `F_n(W, R) = -(1/n) log₂ min_C S(C)`. -/
noncomputable def Fn (W : DMC α β) [Nonempty α] (R : ℝ) (n : ℕ) : ℝ :=
  -Real.logb 2 (minS W n (Mn n R)) / n

/-- `min_C T₂(C)` over codebooks of size `M`. -/
noncomputable def minT2 (W : DMC α β) [Nonempty α] (n M : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun C : Fin M → Fin n → α => T2 W C)

lemma T3_nonneg (W : DMC α β) {n M : ℕ} (C : Fin M → Fin n → α) : 0 ≤ T3 W C := by
  unfold T3
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => ?_)
  split_ifs
  · exact Finset.sum_nonneg fun y _ => le_min (le_min (law_nonneg W _ _) (law_nonneg W _ _))
      (law_nonneg W _ _)
  · exact le_rfl

lemma minS_pos (W : DMC α β) [Nonempty α] [Nonempty β] (hW : W.IsPositive) {n M : ℕ}
    (hM : 2 ≤ M) : 0 < minS W n M := by
  obtain ⟨C, hC⟩ := exists_minS W n M
  rw [← hC]; exact pairEnergy_pos W hW hM C

lemma Mn_le_two_mul {n : ℕ} {R : ℝ} (hR : 0 < R) :
    (Mn n R : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hR.le)
  linarith [Mn_lt (n := n) (R := R)]

lemma logb_Mn_le {n : ℕ} {R : ℝ} (hR : 0 < R) :
    Real.logb 2 (Mn n R) ≤ (n : ℝ) * R + 1 := by
  have h := Mn_le_two_mul (n := n) hR
  have hpos : (0 : ℝ) < Mn n R := by exact_mod_cast Mn_pos
  have : (2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * R) = (2 : ℝ) ^ ((n : ℝ) * R + 1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  rw [this] at h
  calc Real.logb 2 (Mn n R) ≤ Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) * R + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) hpos h
    _ = _ := Real.logb_rpow (by norm_num) (by norm_num)

/-- `log₂(1/c_n) = log₂(1/c_W) + q(q-1)v log₂(n+1)`. -/
lemma logb_inv_cn [Nonempty α] [Nonempty β] (W : DMC α β) (n : ℕ) :
    Real.logb 2 (1 / cn W n) = Real.logb 2 (1 / cW W) + Kexp α β * Real.logb 2 (n + 1) := by
  have h1 := cW_pos W
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  unfold cn
  rw [one_div, Real.logb_inv, Real.logb_mul h1.ne' (Real.rpow_pos_of_pos hn1 _).ne',
    Real.logb_rpow_eq_mul_logb_of_pos hn1, one_div, Real.logb_inv]
  ring

/-- Random coding: `min_C S(C) < 2^{nR - nG(W)}`. -/
lemma minS_lt [DecidableEq α] [Nonempty α] [Nonempty β] (W : DMC α β) (hW : W.IsPositive)
    {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) :
    minS W n (Mn n R) < (2 : ℝ) ^ ((n : ℝ) * R + (-(n : ℝ) * GW W)) := by
  obtain ⟨Q, hQ, hQG⟩ := exists_GW W hW
  have hb := bhattQ_pos W hW hQ
  have hbG : bhattQ W Q = (2 : ℝ) ^ (-GW W) := by
    rw [← hQG, neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hb]
  set M := Mn n R
  have hM : 2 ≤ M := two_le_Mn hn hR
  haveI : NeZero M := ⟨by omega⟩
  have h1 := minS_le_bhatt W hW hQ (n := n) (M := M)
  have hM1 : (M : ℝ) - 1 < (2 : ℝ) ^ ((n : ℝ) * R) := by linarith [Mn_lt (n := n) (R := R)]
  have hbn : bhattQ W Q ^ n = (2 : ℝ) ^ (-(n : ℝ) * GW W) := by
    rw [hbG, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  rw [Real.rpow_add (by norm_num)]
  calc minS W n M ≤ ((M : ℝ) - 1) / 2 * bhattQ W Q ^ n := h1
    _ ≤ ((M : ℝ) - 1) * bhattQ W Q ^ n := by
        have : 0 ≤ ((M : ℝ) - 1) * bhattQ W Q ^ n := mul_nonneg
          (by have : (2 : ℝ) ≤ M := by exact_mod_cast hM
              linarith) (pow_nonneg hb.le _)
        linarith
    _ < _ := by rw [hbn]; exact mul_lt_mul_of_pos_right hM1 (by positivity)

/-- Random coding gives `F_n > G(W) - R`. -/
lemma Fn_gt [DecidableEq α] [Nonempty α] [Nonempty β] (W : DMC α β) (hW : W.IsPositive)
    {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) : GW W - R < Fn W R n := by
  have hM : 2 ≤ Mn n R := two_le_Mn hn hR
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hS := minS_pos W hW (n := n) hM
  have h2 := minS_lt W hW hR hn
  have h3 := Real.logb_lt_logb (b := 2) (by norm_num) hS h2
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at h3
  unfold Fn
  rw [lt_div_iff₀ hn_r]
  linarith

section Main

variable (hTC : TypeClassLowerBound.{0, uβ}) [DecidableEq α] [DecidableEq β] [Nonempty α]
  [Nonempty β] (W : DMC α β) (hW : W.IsPositive) {a : ℝ} (ha1 : 1 / 3 < a) (ha2 : a ≤ 1 / 2)
  (hgain : ∀ (n : ℕ) (x₁ x₂ x₃ : Fin n → α), overlap3 W x₁ x₂ x₃ ≤
      (chernoffCoeff W x₁ x₂ * chernoffCoeff W x₁ x₃ * chernoffCoeff W x₂ x₃) ^ a)

include hTC hW ha1 ha2 hgain

/-- Inequality (P-lower-S) for an ML-optimal codebook, in terms of `min_C S(C)`. -/
lemma dmcMinError_ge_minS {n M : ℕ} (hM : 2 ≤ M) :
    (1 / 2) * cn W n ^ 2 * min (minS W n M) ((minS W n M / M) ^ (2 - 3 * a)) ≤
      dmcMinError W n M := by
  haveI : NeZero M := ⟨by omega⟩
  obtain ⟨C, hC⟩ := exists_mlError_eq W n M
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have rm := rank_moment W C
  obtain ⟨h1, -⟩ := T2_sandwich hTC W hW C
  have h3 := T3_le W hW ha1 ha2 hgain C
  have hS := pairEnergy_pos W hW hM C
  have key := mlError_ge_of_bounds (P := mlError W C) (κ := 2 - 3 * a) hS hMpos (cn_pos W n)
    (cn_le_one W hW n) (by linarith) rm.1 h1 (by rw [show 2 - (2 - 3 * a) = 3 * a by ring]; exact h3)
    (T3_nonneg W C)
  rw [hC] at key
  refine le_trans ?_ key
  have hm0 := (minS_pos W hW (n := n) hM).le
  refine mul_le_mul_of_nonneg_left (min_le_min (minS_le W C) ?_) (by positivity)
  exact Real.rpow_le_rpow (div_nonneg hm0 hMpos.le)
    (div_le_div_of_nonneg_right (minS_le W C) hMpos.le) (by linarith)

/-- `P_e* ≤ min_C T₂(C) ≤ min_C S(C)`. -/
lemma dmcMinError_le_minT2 {n M : ℕ} (hM : 2 ≤ M) :
    dmcMinError W n M ≤ minT2 W n M ∧ minT2 W n M ≤ minS W n M := by
  haveI : NeZero M := ⟨by omega⟩
  constructor
  · obtain ⟨C, -, hC⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun C : Fin M → Fin n → α => T2 W C)
    unfold minT2; rw [hC]
    exact (dmcMinError_le_mlError W n M C).trans (rank_moment W C).2.1
  · obtain ⟨C, hC⟩ := exists_minS W n M
    rw [← hC]
    exact (Finset.inf'_le _ (Finset.mem_univ C)).trans (T2_sandwich hTC W hW C).2

/-- **Theorem 2(a)**: `F_n ≤ e_n ≤ max{F_n, κ(F_n + R)} + (1 + κ + 2 log₂(1/c_n))/n`. -/
theorem pair_energy_sandwich {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) :
    Fn W R n ≤ en W R n ∧
      en W R n ≤ max (Fn W R n) ((2 - 3 * a) * (Fn W R n + R)) +
        (1 + (2 - 3 * a) + 2 * Real.logb 2 (1 / cn W n)) / n := by
  set κ := 2 - 3 * a with hκ
  set M := Mn n R
  have hM : 2 ≤ M := two_le_Mn hn hR
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  haveI : NeZero M := ⟨by omega⟩
  have hP := dmcMinError_pos W hW (n := n) hM
  set P := dmcMinError W n M
  set S := minS W n M
  have hS := minS_pos W hW (n := n) hM
  have hPS : P ≤ S := (dmcMinError_le_minT2 hTC W hW ha1 ha2 hgain hM).1.trans
    (dmcMinError_le_minT2 hTC W hW ha1 ha2 hgain hM).2
  have hc := cn_pos W n
  have hc1 := cn_le_one W hW n
  unfold Fn en
  constructor
  · apply div_le_div_of_nonneg_right _ hn_r.le
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hP hPS
    linarith
  · have hlow := dmcMinError_ge_minS hTC W hW ha1 ha2 hgain (n := n) hM
    set L := (1 / 2) * cn W n ^ 2 * min S ((S / M) ^ κ)
    have hmin_pos : 0 < min S ((S / M) ^ κ) := lt_min hS (by positivity)
    have hL : 0 < L := by positivity
    have hlogP : Real.logb 2 L ≤ Real.logb 2 P := Real.logb_le_logb_of_le (by norm_num) hL hlow
    have hlogL : Real.logb 2 L = -1 + 2 * Real.logb 2 (cn W n) +
        Real.logb 2 (min S ((S / M) ^ κ)) := by
      simp only [L]
      rw [Real.logb_mul (by positivity) hmin_pos.ne', Real.logb_mul (by norm_num) (by positivity),
        Real.logb_pow, one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
      push_cast; ring
    have hinvc : Real.logb 2 (1 / cn W n) = -Real.logb 2 (cn W n) := by
      rw [one_div, Real.logb_inv]
    have hmin : -Real.logb 2 (min S ((S / M) ^ κ)) ≤
        max (-Real.logb 2 S) (κ * (-Real.logb 2 S + Real.logb 2 M)) := by
      rcases min_choice S ((S / M) ^ κ) with h | h
      · rw [h]; exact le_max_left _ _
      · rw [h, Real.logb_rpow_eq_mul_logb_of_pos (div_pos hS hMpos),
          Real.logb_div hS.ne' hMpos.ne']
        refine le_trans (le_of_eq (by ring)) (le_max_right _ _)
    have hlogM := logb_Mn_le (n := n) hR
    have hκ0 : 0 ≤ κ := by linarith
    have hFn : -Real.logb 2 S = n * (-Real.logb 2 S / n) := by field_simp
    set F := -Real.logb 2 S / n
    rw [div_le_iff₀ hn_r]
    have hmax : max (-Real.logb 2 S) (κ * (-Real.logb 2 S + Real.logb 2 M)) ≤
        n * max F (κ * (F + R)) + κ := by
      rw [mul_max_of_nonneg _ _ hn_r.le]
      apply max_le
      · rw [hFn]; linarith [le_max_left (n * F) (n * (κ * (F + R)))]
      · have : κ * (-Real.logb 2 S + Real.logb 2 M) ≤ n * (κ * (F + R)) + κ := by
          rw [hFn]
          have := mul_le_mul_of_nonneg_left hlogM hκ0
          nlinarith
        linarith [le_max_right (n * F) (n * (κ * (F + R)))]
    have : (max F (κ * (F + R)) + (1 + κ + 2 * Real.logb 2 (1 / cn W n)) / n) * n =
        n * max F (κ * (F + R)) + (1 + κ + 2 * Real.logb 2 (1 / cn W n)) := by
      field_simp
    rw [this, hinvc]
    linarith

/-- **Theorem 2(b)**: for `R ∈ (0, (1-κ)G(W)]`,
`0 ≤ e_n - F_n ≤ (1 + κ + 2q(q-1)v log₂(n+1) + 2 log₂(1/c_W))/n`. -/
theorem pair_energy_lowrate {R : ℝ} (hR : 0 < R) (hRG : R ≤ (1 - (2 - 3 * a)) * GW W)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ en W R n - Fn W R n ∧
      en W R n - Fn W R n ≤ (1 + (2 - 3 * a) + 2 * Kexp α β * Real.logb 2 (n + 1) +
        2 * Real.logb 2 (1 / cW W)) / n := by
  obtain ⟨hlo, hup⟩ := pair_energy_sandwich hTC W hW ha1 ha2 hgain hR hn
  have hF := Fn_gt W hW hR hn
  refine ⟨by linarith, ?_⟩
  have hmax : max (Fn W R n) ((2 - 3 * a) * (Fn W R n + R)) = Fn W R n := by
    apply max_eq_left
    have h1 : 0 < 1 - (2 - 3 * a) := by linarith
    -- (1-κ)(G - R) ≥ κ R and F > G - R
    have h2 : (2 - 3 * a) * R ≤ (1 - (2 - 3 * a)) * (GW W - R) := by nlinarith
    have h3 : (1 - (2 - 3 * a)) * (GW W - R) ≤ (1 - (2 - 3 * a)) * Fn W R n :=
      mul_le_mul_of_nonneg_left hF.le h1.le
    nlinarith
  rw [hmax, logb_inv_cn W] at hup
  have : (1 + (2 - 3 * a) + 2 * (Real.logb 2 (1 / cW W) + Kexp α β * Real.logb 2 (n + 1))) / n
      = (1 + (2 - 3 * a) + 2 * Kexp α β * Real.logb 2 (n + 1) + 2 * Real.logb 2 (1 / cW W)) / n :=
    by ring
  linarith

end Main

/-- If `v ≤ u ≤ v + δ_n` with `δ_n → 0` and both bounded, the lower and upper limits agree. -/
lemma liminf_limsup_eq_of_close {u v δ : ℕ → ℝ} {A B : ℝ}
    (hv : ∀ n, 1 ≤ n → A ≤ v n) (hu : ∀ n, 1 ≤ n → u n ≤ B)
    (hvu : ∀ n, 1 ≤ n → v n ≤ u n) (huv : ∀ n, 1 ≤ n → u n ≤ v n + δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    liminf u atTop = liminf v atTop ∧ limsup u atTop = limsup v atTop := by
  have ev : ∀ {p : ℕ → Prop}, (∀ n, 1 ≤ n → p n) → ∀ᶠ n in atTop, p n :=
    fun h => eventually_atTop.2 ⟨1, h⟩
  have bu1 : IsBoundedUnder (· ≤ ·) atTop u := ⟨B, eventually_map.2 (ev hu)⟩
  have bu2 : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨A, eventually_map.2 (ev fun n hn => (hv n hn).trans (hvu n hn))⟩
  have bv1 : IsBoundedUnder (· ≤ ·) atTop v :=
    ⟨B, eventually_map.2 (ev fun n hn => (hvu n hn).trans (hu n hn))⟩
  have bv2 : IsBoundedUnder (· ≥ ·) atTop v := ⟨A, eventually_map.2 (ev hv)⟩
  have hclose : ∀ ε > 0, ∀ᶠ n in atTop, u n ≤ v n + ε := by
    intro ε hε
    have := (hδ.eventually (gt_mem_nhds hε))
    filter_upwards [this, ev huv] with n h1 h2
    linarith
  have bvε : ∀ ε : ℝ, IsBoundedUnder (· ≤ ·) atTop (fun n => v n + ε) := fun ε =>
    ⟨B + ε, eventually_map.2 (ev fun n hn => by linarith [hvu n hn, hu n hn])⟩
  have bvε' : ∀ ε : ℝ, IsBoundedUnder (· ≥ ·) atTop (fun n => v n + ε) := fun ε =>
    ⟨A + ε, eventually_map.2 (ev fun n hn => by linarith [hv n hn])⟩
  constructor
  · apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [← liminf_add_const atTop v ε bv1.isCoboundedUnder_flip bv2]
      exact liminf_le_liminf (hclose ε hε) bu2 (bvε ε).isCoboundedUnder_flip
    · exact liminf_le_liminf (ev hvu) bv2 bu1.isCoboundedUnder_flip
  · apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [← limsup_add_const atTop v ε bv1 bv2.isCoboundedUnder_flip]
      exact limsup_le_limsup (hclose ε hε) bu2.isCoboundedUnder_flip (bvε ε)
    · exact limsup_le_limsup (ev hvu) bv2.isCoboundedUnder_flip bu1

lemma tendsto_err (A B : ℝ) :
    Tendsto (fun n : ℕ => (A + B * Real.logb 2 (n + 1)) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => A / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun x : ℝ => Real.log x ^ 1 / (1 * x + (-1))) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h4 := (h2.comp h3).const_mul (B / Real.log 2)
  have h5 : Tendsto (fun n : ℕ => B * Real.logb 2 (n + 1) / n) atTop (𝓝 0) := by
    rw [mul_zero] at h4
    refine h4.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    simp only [Function.comp, pow_one, one_mul, Real.logb]
    have : ((n : ℝ) + 1 + -1) = n := by ring
    rw [this]; field_simp
  have := h1.add h5
  rw [add_zero] at this
  refine this.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  simp only; ring

section Limits

variable (hTC : TypeClassLowerBound.{0, uβ}) [DecidableEq α] [DecidableEq β] [Nonempty α]
  [Nonempty β] (W : DMC α β) (hW : W.IsPositive) {a : ℝ} (ha1 : 1 / 3 < a) (ha2 : a ≤ 1 / 2)
  (hgain : ∀ (n : ℕ) (x₁ x₂ x₃ : Fin n → α), overlap3 W x₁ x₂ x₃ ≤
      (chernoffCoeff W x₁ x₂ * chernoffCoeff W x₁ x₃ * chernoffCoeff W x₂ x₃) ^ a)

include hTC hW ha1 ha2 hgain

/-- **Theorem 2(b), limit form**: `E_-(W,R) = liminf F_n`, `E_+(W,R) = limsup F_n`, so the
reliability limit exists iff `liminf F_n = limsup F_n`. -/
theorem pair_energy_limits {R : ℝ} (hR : 0 < R) (hRG : R ≤ (1 - (2 - 3 * a)) * GW W) :
    reliabilityFunction W R = liminf (Fn W R) atTop ∧
      upperReliabilityFunction W R = limsup (Fn W R) atTop ∧
      (reliabilityFunction W R = upperReliabilityFunction W R ↔
        liminf (Fn W R) atTop = limsup (Fn W R) atTop) := by
  obtain ⟨K, hK⟩ := en_bounds W hW hR
  have hlr := fun n (hn : 1 ≤ n) => pair_energy_lowrate hTC W hW ha1 ha2 hgain hR hRG hn
  have key := liminf_limsup_eq_of_close (u := en W R) (v := Fn W R) (A := GW W - R) (B := K)
    (δ := fun n : ℕ => (1 + (2 - 3 * a) + 2 * Kexp α β * Real.logb 2 (n + 1) +
      2 * Real.logb 2 (1 / cW W)) / n)
    (fun n hn => (Fn_gt W hW hR hn).le) (fun n hn => (hK n hn).2)
    (fun n hn => by linarith [(hlr n hn).1]) (fun n hn => by linarith [(hlr n hn).2])
    (by
      have := tendsto_err (1 + (2 - 3 * a) + 2 * Real.logb 2 (1 / cW W)) (2 * Kexp α β)
      refine this.congr' (Eventually.of_forall fun n => ?_)
      simp only; ring_nf)
  rw [reliabilityFunction_eq_liminf W hW hR, upperReliabilityFunction_eq_limsup W hW hR,
    key.1, key.2]
  exact ⟨rfl, rfl, Iff.rfl⟩

end Limits

/-- Log-domain arithmetic behind Theorem 2(c). -/
lemma ratio_log_bound {κ L2 lc lM lS lε N G R : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hL2 : 0 < L2)
    (hlc : lc ≤ 0) (hN : 0 ≤ N) (hRG : R ≤ (1 - κ) * G) (hlM : lM ≤ L2 + N * R * L2)
    (hlε : lε = -(N * (G - R) * L2))
    (hcase : lS ≤ L2 + lε - 2 * lc ∨ κ * (lS - lM) ≤ L2 + lε - 2 * lc) :
    κ * lM + (1 - κ) * lS ≤ L2 / κ - (2 * (1 - κ) / κ) * lc - N * ((1 - κ) * G - R) * L2 := by
  have hη : 0 ≤ N * ((1 - κ) * G - R) * L2 := by
    apply mul_nonneg (mul_nonneg hN (by linarith)) hL2.le
  have hR' : (1 - κ) * (N * ((R - (1 - κ) * G) * L2)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
    apply mul_nonpos_of_nonneg_of_nonpos hN
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hL2.le
  have hRHS : κ * (L2 / κ - (2 * (1 - κ) / κ) * lc - N * ((1 - κ) * G - R) * L2) =
      L2 - 2 * (1 - κ) * lc - κ * (N * ((1 - κ) * G - R) * L2) := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hκ0
  rw [hRHS]
  rcases hcase with hA | hB
  · have h1 : κ * lM ≤ κ * (L2 + N * R * L2) := mul_le_mul_of_nonneg_left hlM hκ0.le
    have h2 : (1 - κ) * lS ≤ (1 - κ) * (L2 + lε - 2 * lc) :=
      mul_le_mul_of_nonneg_left hA (by linarith)
    have hZ : κ * lM + (1 - κ) * lS ≤ L2 - 2 * (1 - κ) * lc - N * ((1 - κ) * G - R) * L2 := by
      rw [hlε] at h2; nlinarith
    have h3 : κ * (κ * lM + (1 - κ) * lS) ≤
        κ * (L2 - 2 * (1 - κ) * lc - N * ((1 - κ) * G - R) * L2) :=
      mul_le_mul_of_nonneg_left hZ hκ0.le
    have h4 : 0 ≤ (1 - κ) * L2 := mul_nonneg (by linarith) hL2.le
    have h5 : 0 ≤ (1 - κ) * (1 - κ) * (-lc) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith
  · have hB' : lS - lM ≤ (L2 + lε - 2 * lc) / κ := by
      rw [le_div_iff₀ hκ0]; linarith
    have h1 : (1 - κ) * (lS - lM) ≤ (1 - κ) * ((L2 + lε - 2 * lc) / κ) :=
      mul_le_mul_of_nonneg_left hB' (by linarith)
    have h2 : κ * ((1 - κ) * ((L2 + lε - 2 * lc) / κ)) = (1 - κ) * (L2 + lε - 2 * lc) := by
      field_simp
    have h3 : κ * ((1 - κ) * (lS - lM)) ≤ (1 - κ) * (L2 + lε - 2 * lc) := by
      rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hκ0.le
    have h4 : κ * lM ≤ κ * (L2 + N * R * L2) := mul_le_mul_of_nonneg_left hlM hκ0.le
    rw [hlε] at h3
    nlinarith

section Exact

variable (hTC : TypeClassLowerBound.{0, uβ}) [DecidableEq α] [DecidableEq β] [Nonempty α]
  [Nonempty β] (W : DMC α β) (hW : W.IsPositive) {a : ℝ} (ha1 : 1 / 3 < a) (ha2 : a ≤ 1 / 2)
  (hgain : ∀ (n : ℕ) (x₁ x₂ x₃ : Fin n → α), overlap3 W x₁ x₂ x₃ ≤
      (chernoffCoeff W x₁ x₂ * chernoffCoeff W x₁ x₃ * chernoffCoeff W x₂ x₃) ^ a)

include hTC hW ha1 ha2 hgain

/-- **Theorem 2(c)**: for `R ∈ (0, (1-κ)G(W))` and `η₀ = (1-κ)G(W) - R`,
`(1 - 2^{(1-κ)/κ} c_n^{-(2-κ)/κ} 2^{-nη₀})_+ min_C T₂(C) ≤ P_e*(W,n,M_n(R)) ≤ min_C T₂(C)`. -/
theorem pair_energy_exact {κ : ℝ} (hκ : κ = 2 - 3 * a) {R : ℝ} (hR : 0 < R)
    (hRG : R < (1 - κ) * GW W) {n : ℕ} (hn : 1 ≤ n) :
    max 0 (1 - (2 : ℝ) ^ ((1 - κ) / κ) * cn W n ^ (-(2 - κ) / κ) *
        (2 : ℝ) ^ (-((n : ℝ) * ((1 - κ) * GW W - R)))) * minT2 W n (Mn n R) ≤
      dmcMinError W n (Mn n R) ∧ dmcMinError W n (Mn n R) ≤ minT2 W n (Mn n R) := by
  set M := Mn n R
  have hM : 2 ≤ M := two_le_Mn hn hR
  haveI : NeZero M := ⟨by omega⟩
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have hκ1 : κ < 1 := by rw [hκ]; linarith
  obtain ⟨hPT, -⟩ := dmcMinError_le_minT2 hTC W hW ha1 ha2 hgain (n := n) hM
  refine ⟨?_, hPT⟩
  set c := cn W n
  have hc := cn_pos W n
  have hc1 := cn_le_one W hW n
  set X := (2 : ℝ) ^ ((1 - κ) / κ) * c ^ (-(2 - κ) / κ) *
    (2 : ℝ) ^ (-((n : ℝ) * ((1 - κ) * GW W - R))) with hX
  have hXpos : 0 < X := by positivity
  obtain ⟨C, hC⟩ := exists_mlError_eq W n M
  have rm := rank_moment W C
  obtain ⟨hT2S, -⟩ := T2_sandwich hTC W hW C
  have hT3 := T3_le W hW ha1 ha2 hgain C
  rw [show 3 * a = 2 - κ by rw [hκ]; ring, show (2 : ℝ) - (2 - κ) = κ by ring] at hT3
  set S := pairEnergy W C
  have hS := pairEnergy_pos W hW hM C
  -- P* ≤ ε := 2^{nR - nG}
  set ε := (2 : ℝ) ^ ((n : ℝ) * R + (-(n : ℝ) * GW W)) with hε
  have hεpos : 0 < ε := by positivity
  have hPε : dmcMinError W n M ≤ ε :=
    hPT.trans ((dmcMinError_le_minT2 hTC W hW ha1 ha2 hgain (n := n) hM).2.trans
      (minS_lt W hW hR hn).le)
  have hlow := mlError_ge_of_bounds (P := mlError W C) (κ := κ) hS hMpos hc hc1 hκ0 rm.1 hT2S
    hT3 (T3_nonneg W C)
  rw [hC] at hlow
  have hmin : min S ((S / M) ^ κ) ≤ 2 * ε / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  -- logs
  set L2 := Real.log 2
  have hL2 : 0 < L2 := Real.log_pos one_lt_two
  have hlc : Real.log c ≤ 0 := Real.log_nonpos hc.le hc1
  have hlε : Real.log ε = -((n : ℝ) * (GW W - R) * L2) := by
    rw [hε, Real.log_rpow (by norm_num)]; ring
  have hlog2ε : Real.log (2 * ε / c ^ 2) = L2 + Real.log ε - 2 * Real.log c := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hεpos.ne',
      Real.log_pow]; push_cast; ring
  have hlM : Real.log M ≤ L2 + (n : ℝ) * R * L2 := by
    have h := Mn_le_two_mul (n := n) hR
    have := Real.log_le_log hMpos h
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by norm_num)] at this
    linarith
  have hcase : Real.log S ≤ L2 + Real.log ε - 2 * Real.log c ∨
      κ * (Real.log S - Real.log M) ≤ L2 + Real.log ε - 2 * Real.log c := by
    rw [← hlog2ε]
    rcases min_choice S ((S / M) ^ κ) with h | h
    · left; rw [h] at hmin; exact Real.log_le_log hS hmin
    · right; rw [h] at hmin
      have := Real.log_le_log (by positivity) hmin
      rwa [Real.log_rpow (div_pos hS hMpos), Real.log_div hS.ne' hMpos.ne'] at this
  have hkey := ratio_log_bound hκ0 hκ1 hL2 hlc hN hRG.le hlM hlε hcase
  -- (1/2) M^κ S^{2-κ} ≤ X c S
  have hmid : (1 / 2) * (M : ℝ) ^ κ * S ^ (2 - κ) ≤ X * c * S := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_rpow hMpos, Real.log_rpow hS, one_div, Real.log_inv,
      Real.log_mul (by positivity) hS.ne', Real.log_mul hXpos.ne' hc.ne', hX,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by norm_num), Real.log_rpow hc, Real.log_rpow (by norm_num)]
    have e1 : L2 + (1 - κ) / κ * L2 = L2 / κ := by field_simp; ring
    have e2 : -(2 - κ) / κ * Real.log c + Real.log c = -(2 * (1 - κ) / κ) * Real.log c := by
      field_simp; ring
    nlinarith [e1, e2, hkey]
  have hT3X : T3 W C ≤ X * T2 W C := by
    calc T3 W C ≤ (1 / 2) * (M : ℝ) ^ κ * S ^ (2 - κ) := hT3
      _ ≤ X * (c * S) := by rw [← mul_assoc]; exact hmid
      _ ≤ X * T2 W C := mul_le_mul_of_nonneg_left hT2S hXpos.le
  rcases le_total (1 - X) 0 with h0 | h0
  · rw [max_eq_left h0, zero_mul]
    exact (dmcMinError_pos W hW hM).le
  · rw [max_eq_right h0]
    have hminT2 : minT2 W n M ≤ T2 W C := Finset.inf'_le _ (Finset.mem_univ C)
    calc (1 - X) * minT2 W n M ≤ (1 - X) * T2 W C := mul_le_mul_of_nonneg_left hminT2 h0
      _ ≤ T2 W C - T3 W C := by nlinarith
      _ ≤ mlError W C := rm.2.2
      _ = _ := hC

end Exact

end InfoTheory.PaperProofs.DmcReliabilityLimitDistance
