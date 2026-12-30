import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.Normalizer

/-! Output weights for the capacity upper bound: a recursive sub-probability vector on output
blocks, and a pathwise bound on its logarithm. -/

noncomputable section
namespace InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
open Set
open scoped ENNReal NNReal

/-- Parameters of the output weights. -/
structure Params where
  (l0 p0 p1 A r d eta Z B M : ℝ)
  psi : ℝ → ℝ
  (T G : ℕ)

namespace Params

/-- Estimate of the current normalized input from the output `y` and the previous estimate. -/
def nxt (P : Params) (s : ℝ) (y : ℕ) : ℝ := clip (xi P.l0 P.p0 P.p1 P.A s ((y : ℝ) + 1))

/-- The unnormalized main weight. -/
def raw (P : Params) (s : ℝ) (y : ℕ) : ℝ :=
  if P.l0 + P.p1 * (P.A * s) - P.d ≤ (y : ℝ) + 1 ∧
      (y : ℝ) + 1 ≤ P.l0 + P.p1 * (P.A * s) + P.p0 * P.A + P.d then
    (Real.sqrt ((y : ℝ) + 1))⁻¹ * P.psi (P.nxt s y) else 0

/-- One-step output weight. -/
def wt (P : Params) (s : ℝ) (y : ℕ) : ℝ :=
  (1 - P.eta) * ((P.psi s * P.Z)⁻¹ * P.raw s y) + P.eta * (((y : ℝ) + 1) * ((y : ℝ) + 2))⁻¹

/-- Output weights for a block, restarted from a uniform grid every `T` steps. -/
def wP (P : Params) : (n : ℕ) → ℝ → ℕ → (Fin n → ℕ) → ℝ
  | 0 => fun _ _ _ => 1
  | n + 1 => fun s c y => P.wt s (y 0) *
      (if c + 1 = P.T then ((P.G : ℝ) + 1)⁻¹ *
          ∑ g ∈ Finset.range (P.G + 1), P.wP n ((g : ℝ) / P.G) 0 (Fin.tail y)
        else P.wP n (P.nxt s (y 0)) (c + 1) (Fin.tail y))

/-- The oscillation of `log psi`. -/
def osc (P : Params) : ℝ := Real.log (P.psi 0) - Real.log (P.psi 1)

/-- Penalty rate for an inaccurate state estimate. -/
def kap (P : Params) : ℝ := P.B * (P.p0 * P.A) / P.d

/-- Cost of a restart. -/
def rst (P : Params) : ℝ := Real.log ((P.G : ℝ) + 1) + P.osc + P.kap * P.T / P.G

/-- Pointwise cost for large means. -/
def big (P : Params) (m : ℝ) (y : ℕ) : ℝ :=
  -Real.log (1 - P.eta) + Real.log P.Z + 1 / 2 * Real.log ((y : ℝ) + 1) +
    2 * |(y : ℝ) - m| / (P.M + 2)

/-- Pointwise cost for small means. -/
def small (P : Params) (y : ℕ) : ℝ := -Real.log P.eta + P.osc + 2 * Real.log ((y : ℝ) + 2)

/-- Pointwise cost of one step; the threshold `m0` separates small and large means. -/
def cost (P : Params) (m0 m : ℝ) (y : ℕ) : ℝ :=
  (if m0 < m then P.big m y else P.small y) + P.kap * P.T * ((|(y : ℝ) - m| + 1) / (P.p0 * P.A))

/-- Standing assumptions on the parameters. -/
structure Good (P : Params) : Prop where
  perron : PerronPair P.p0 P.p1 P.r P.psi
  h0 : 0 < P.p0
  h1 : 0 ≤ P.p1
  h01 : P.p1 ≤ P.p0
  hl : 0 ≤ P.l0
  hA : 0 < P.A
  hd : 1 ≤ P.d
  eta0 : 0 < P.eta
  eta1 : P.eta < 1
  hZ1 : 1 ≤ P.Z
  hZ : P.p0 * Real.sqrt P.A * P.r + 4 * Real.sqrt (2 * P.d) * (P.psi 0 / P.psi 1) ≤ P.Z
  hM : P.l0 + (P.p0 + P.p1) * P.A ≤ P.M
  hB : -Real.log P.eta + P.osc + 2 * Real.log (P.M + 2) ≤ P.B
  hT : 0 < P.T
  hG : 0 < P.G

variable {P : Params}

lemma nxt_mem (s : ℝ) (y : ℕ) : P.nxt s y ∈ Icc (0 : ℝ) 1 := clip_mem _

lemma raw_nonneg (h : P.Good) (s : ℝ) (y : ℕ) : 0 ≤ P.raw s y := by
  have := h.perron.pos (P.nxt s y)
  unfold raw; split_ifs <;> positivity

lemma Good.M0 (h : P.Good) : 0 ≤ P.M := by
  have := h.h0; have := h.h1; have := h.hl; have := h.hA
  exact le_trans (by positivity) h.hM

lemma Good.osc0 (h : P.Good) : 0 ≤ P.osc :=
  sub_nonneg.mpr (Real.log_le_log (h.perron.pos 1)
    (h.perron.le_zero h.h0 h.h1 ⟨zero_le_one, le_rfl⟩))

lemma Good.B0 (h : P.Good) : 0 ≤ P.B := by
  have h1 := Real.log_nonpos h.eta0.le h.eta1.le
  have h2 : 0 ≤ Real.log (P.M + 2) := Real.log_nonneg (by linarith [h.M0])
  linarith [h.hB, h.osc0]

lemma Good.kap0 (h : P.Good) : 0 ≤ P.kap := by
  have := h.B0; have := h.h0; have := h.hA; have : 0 < P.d := by linarith [h.hd]
  unfold kap; positivity

lemma Good.rst0 (h : P.Good) : 0 ≤ P.rst := by
  have := h.kap0; have := h.osc0
  have : 0 ≤ Real.log ((P.G : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) P.G])
  unfold rst; positivity

lemma osc_ge (h : P.Good) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.log (P.psi t) - Real.log (P.psi s) ≤ P.osc := by
  have h1 := Real.log_le_log (h.perron.pos t) (h.perron.le_zero h.h0 h.h1 ht)
  have h2 := Real.log_le_log (h.perron.pos 1) (h.perron.one_le h.h0 h.h1 hs)
  unfold osc; linarith

lemma wt_pos (h : P.Good) {s : ℝ} (y : ℕ) : 0 < P.wt s y := by
  have h1 := raw_nonneg h s y
  have h2 := h.perron.pos s
  have h3 := h.eta0
  have h4 : 0 < 1 - P.eta := by linarith [h.eta1]
  have h5 : 0 < P.Z := by linarith [h.hZ1]
  unfold wt; positivity

lemma tsum_tail_le : ∑' y : ℕ, ENNReal.ofReal (((y : ℝ) + 1) * ((y : ℝ) + 2))⁻¹ ≤ 1 := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => by positivity]
  have : ∀ n : ℕ, ∑ y ∈ Finset.range n, (((y : ℝ) + 1) * ((y : ℝ) + 2))⁻¹ =
      1 - ((n : ℝ) + 1)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp; ring
  rw [this, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by
    linarith [show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity])

lemma tsum_wt_le (h : P.Good) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∑' y : ℕ, ENNReal.ofReal (P.wt s y) ≤ 1 := by
  have h2 := h.perron.pos s
  have h3 := h.eta0
  have h4 : 0 < 1 - P.eta := by linarith [h.eta1]
  have h5 : 0 < P.Z := by linarith [h.hZ1]
  have hraw : ∑' y : ℕ, ENNReal.ofReal (P.raw s y) ≤ ENNReal.ofReal (P.psi s * P.Z) := by
    refine (normalizer h.perron h.h0 h.h1 h.hl h.hA hs (by linarith [h.hd]) h.hd _ rfl).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h6 := h.perron.pos 1
    have h7 := h.perron.pos 0
    have h8 : P.psi 0 ≤ P.psi s * (P.psi 0 / P.psi 1) := by
      rw [mul_div_assoc', le_div_iff₀ h6, mul_comm]
      exact mul_le_mul_of_nonneg_right (h.perron.one_le h.h0 h.h1 hs) h7.le
    have h9 := mul_le_mul_of_nonneg_left h.hZ h2.le
    have h10 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 4 * Real.sqrt (2 * P.d) by positivity)
    nlinarith
  have e : ∀ y : ℕ, ENNReal.ofReal (P.wt s y) =
      ENNReal.ofReal ((1 - P.eta) * (P.psi s * P.Z)⁻¹) * ENNReal.ofReal (P.raw s y) +
        ENNReal.ofReal P.eta * ENNReal.ofReal (((y : ℝ) + 1) * ((y : ℝ) + 2))⁻¹ := by
    intro y
    have h1 := raw_nonneg h s y
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h3.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; unfold wt; ring
  simp_rw [e]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  calc _ ≤ ENNReal.ofReal ((1 - P.eta) * (P.psi s * P.Z)⁻¹) * ENNReal.ofReal (P.psi s * P.Z) +
        ENNReal.ofReal P.eta * 1 := by gcongr; exact tsum_tail_le
    _ = 1 := by
        rw [mul_one, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) h3.le, ← ENNReal.ofReal_one]
        congr 1; field_simp; ring

lemma wP_pos (h : P.Good) (n : ℕ) : ∀ (s : ℝ) (c : ℕ) (y : Fin n → ℕ), 0 < P.wP n s c y := by
  induction n with
  | zero => intro s c y; exact one_pos
  | succ n ih =>
    intro s c y
    refine mul_pos (wt_pos h _) ?_
    split_ifs
    · exact mul_pos (by positivity) (Finset.sum_pos (fun g _ => ih _ _ _)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩)
    · exact ih _ _ _

lemma grid_mem (h : P.Good) {g : ℕ} (hg : g ∈ Finset.range (P.G + 1)) :
    (g : ℝ) / P.G ∈ Icc (0 : ℝ) 1 := by
  have hG : (0 : ℝ) < P.G := by exact_mod_cast h.hG
  refine ⟨by positivity, (div_le_one hG).mpr ?_⟩
  exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hg)

/-- The block weights form a sub-probability vector. -/
lemma tsum_wP_le (h : P.Good) (n : ℕ) : ∀ s ∈ Icc (0 : ℝ) 1, ∀ c : ℕ,
    ∑' y : Fin n → ℕ, ENNReal.ofReal (P.wP n s c y) ≤ 1 := by
  induction n with
  | zero => intro s _ c; simp [wP]
  | succ n ih =>
    intro s hs c
    rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq, ENNReal.tsum_prod']
    refine le_trans (ENNReal.tsum_le_tsum fun k => ?_) (tsum_wt_le h hs)
    have hG1 : (0 : ℝ) < (P.G : ℝ) + 1 := by positivity
    set rest : (Fin n → ℕ) → ℝ := fun y =>
      if c + 1 = P.T then ((P.G : ℝ) + 1)⁻¹ *
          ∑ g ∈ Finset.range (P.G + 1), P.wP n ((g : ℝ) / P.G) 0 y
        else P.wP n (P.nxt s k) (c + 1) y with hrest
    have e : ∀ y : Fin n → ℕ, P.wP (n + 1) s c ((Fin.consEquiv fun _ => ℕ) (k, y)) =
        P.wt s k * rest y := fun y => rfl
    simp_rw [e, ENNReal.ofReal_mul (wt_pos h (s := s) k).le]
    rw [ENNReal.tsum_mul_left]
    refine mul_le_of_le_one_right' ?_
    simp only [hrest]
    split_ifs
    · simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr hG1.le),
        ENNReal.ofReal_sum_of_nonneg fun g _ => (wP_pos h n _ _ _).le]
      rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      calc _ ≤ ENNReal.ofReal ((P.G : ℝ) + 1)⁻¹ * ∑ g ∈ Finset.range (P.G + 1), 1 := by
            gcongr with g hg
            exact ih _ (grid_mem h hg) 0
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_one]
            congr 1; push_cast; field_simp
    · exact ih _ (nxt_mem s k) _

/-- Conditional mean for normalized inputs `u'` (previous) and `u` (current). -/
def mean (P : Params) (u' u : ℝ) : ℝ := P.l0 + P.p0 * (P.A * u) + P.p1 * (P.A * u')

lemma mean_nonneg (h : P.Good) {u' u : ℝ} (hu' : u' ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ P.mean u' u := by
  have := h.h0; have := h.h1; have := h.hl; have := h.hA; have := hu.1; have := hu'.1
  unfold mean; positivity

lemma mean_le (h : P.Good) {u' u : ℝ} (hu' : u' ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    P.mean u' u ≤ P.M := by
  refine le_trans ?_ h.hM
  have h2 := mul_le_mul_of_nonneg_left hu.2 (mul_nonneg h.h0.le h.hA.le)
  have h3 := mul_le_mul_of_nonneg_left hu'.2 (mul_nonneg h.h1 h.hA.le)
  unfold mean; nlinarith

/-- Error propagation of the state estimate; this is where `p1 ≤ p0` enters. -/
lemma nxt_error (h : P.Good) {s u' u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (y : ℕ) :
    |P.nxt s y - u| ≤ |s - u'| + (|(y : ℝ) - P.mean u' u| + 1) / (P.p0 * P.A) := by
  have h0 := h.h0
  have hA := h.hA
  have hpA : 0 < P.p0 * P.A := by positivity
  have e : xi P.l0 P.p0 P.p1 P.A s ((y : ℝ) + 1) - u =
      ((y : ℝ) - P.mean u' u + 1 + P.p1 * P.A * (u' - s)) / (P.p0 * P.A) := by
    unfold xi mean; field_simp; ring
  have h1 : |P.nxt s y - u| ≤ |xi P.l0 P.p0 P.p1 P.A s ((y : ℝ) + 1) - u| := by
    conv_lhs => rw [← clip_of_mem hu]
    exact clip_abs_sub_le _ _
  refine h1.trans ?_
  rw [e, abs_div, abs_of_pos hpA, div_le_iff₀ hpA, add_mul, div_mul_cancel₀ _ hpA.ne']
  have h2 : |(y : ℝ) - P.mean u' u + 1 + P.p1 * P.A * (u' - s)| ≤
      |(y : ℝ) - P.mean u' u| + 1 + P.p1 * P.A * |s - u'| := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (by simp)) ?_)
    rw [abs_mul, abs_of_nonneg (mul_nonneg h.h1 hA.le), abs_sub_comm]
  have h3 : P.p1 * P.A * |s - u'| ≤ |s - u'| * (P.p0 * P.A) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.h01 hA.le) (abs_nonneg _)
  linarith

/-- **Pointwise one-step bound.** -/
lemma neg_log_wt_le (h : P.Good) {s u' u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hu' : u' ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (m0 : ℝ) (y : ℕ) :
    -Real.log (P.wt s y) ≤ (if m0 < P.mean u' u then P.big (P.mean u' u) y else P.small y) +
      P.kap * ((|(y : ℝ) - P.mean u' u| + 1) / (P.p0 * P.A)) +
      Real.log (P.psi s) - Real.log (P.psi (P.nxt s y)) + P.kap * |s - u'| := by
  set m := P.mean u' u with hm
  have h0 := h.h0
  have hA := h.hA
  have hpA : 0 < P.p0 * P.A := by positivity
  have he0 := h.eta0
  have he1 : 0 < 1 - P.eta := by linarith [h.eta1]
  have hZ0 : 0 < P.Z := by linarith [h.hZ1]
  have hps := h.perron.pos s
  have hpn := h.perron.pos (P.nxt s y)
  have hraw := raw_nonneg h s y
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  have hk := h.kap0
  have hd : 0 < P.d := by linarith [h.hd]
  have hE : 0 ≤ P.kap * ((|(y : ℝ) - m| + 1) / (P.p0 * P.A)) := by positivity
  have hE' : 0 ≤ P.kap * |s - u'| := by positivity
  -- the heavy-tailed component
  have htail : -Real.log (P.wt s y) ≤ -Real.log P.eta + 2 * Real.log ((y : ℝ) + 2) := by
    have h1 : P.eta * (((y : ℝ) + 2) ^ 2)⁻¹ ≤ P.wt s y := by
      have h2 : P.eta * (((y : ℝ) + 2) ^ 2)⁻¹ ≤ P.eta * (((y : ℝ) + 1) * ((y : ℝ) + 2))⁻¹ := by
        gcongr; nlinarith
      have h3 : 0 ≤ (1 - P.eta) * ((P.psi s * P.Z)⁻¹ * P.raw s y) := by positivity
      unfold wt; linarith
    have h4 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul he0.ne' (by positivity), Real.log_inv, Real.log_pow] at h4
    push_cast at h4; linarith
  have hosc := osc_ge h hs (nxt_mem (P := P) s y)
  split_ifs with hcase
  · by_cases hw : P.l0 + P.p1 * (P.A * s) - P.d ≤ (y : ℝ) + 1 ∧
        (y : ℝ) + 1 ≤ P.l0 + P.p1 * (P.A * s) + P.p0 * P.A + P.d
    · -- inside the window
      have hrw : P.raw s y = (Real.sqrt ((y : ℝ) + 1))⁻¹ * P.psi (P.nxt s y) := by
        unfold raw; rw [if_pos hw]
      have h1 : (1 - P.eta) * ((P.psi s * P.Z)⁻¹ *
          ((Real.sqrt ((y : ℝ) + 1))⁻¹ * P.psi (P.nxt s y))) ≤ P.wt s y := by
        have : 0 ≤ P.eta * (((y : ℝ) + 1) * ((y : ℝ) + 2))⁻¹ := by positivity
        unfold wt; rw [hrw]; linarith
      have hsq : 0 < Real.sqrt ((y : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul he1.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_inv, Real.log_mul hps.ne' hZ0.ne', Real.log_mul (by positivity) hpn.ne',
        Real.log_inv, Real.log_sqrt (by positivity)] at h2
      have h3 : 0 ≤ 2 * |(y : ℝ) - m| / (P.M + 2) := by have := h.M0; positivity
      unfold big; linarith
    · -- outside the window the estimate or the noise is large
      have hfar : P.d ≤ |(y : ℝ) - m| + 1 + P.p0 * P.A * |s - u'| := by
        have e : (y : ℝ) + 1 - (P.l0 + P.p1 * (P.A * s)) =
            ((y : ℝ) - m) + 1 + P.p0 * P.A * u + P.p1 * P.A * (u' - s) := by
          rw [hm]; unfold mean; ring
        have h1 : |P.p1 * P.A * (u' - s)| ≤ P.p0 * P.A * |s - u'| := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg h.h1 hA.le), abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.h01 hA.le) (abs_nonneg _)
        have h2 := abs_le.mp h1
        have h3 := abs_le.mp (le_refl |(y : ℝ) - m|)
        have h4 : 0 ≤ P.p0 * P.A * u := mul_nonneg hpA.le hu.1
        have h5 : P.p0 * P.A * u ≤ P.p0 * P.A := by nlinarith [hu.2]
        by_contra hcon
        push Not at hcon
        exact hw ⟨by linarith [h2.1, h3.1], by linarith [h2.2, h3.2]⟩
      have hpay : P.B ≤ P.kap * ((|(y : ℝ) - m| + 1) / (P.p0 * P.A)) + P.kap * |s - u'| := by
        have e : P.kap * ((|(y : ℝ) - m| + 1) / (P.p0 * P.A)) + P.kap * |s - u'| =
            P.B * ((|(y : ℝ) - m| + 1 + P.p0 * P.A * |s - u'|) / P.d) := by
          unfold kap; field_simp
        rw [e]
        exact le_mul_of_one_le_right h.B0 ((one_le_div hd).mpr hfar)
      have hlog : Real.log ((y : ℝ) + 2) ≤ Real.log (P.M + 2) + |(y : ℝ) - m| / (P.M + 2) := by
        have hM2 : 0 < P.M + 2 := by linarith [h.M0]
        have h1 := Real.log_le_sub_one_of_pos (show 0 < ((y : ℝ) + 2) / (P.M + 2) by positivity)
        rw [Real.log_div (by positivity) hM2.ne'] at h1
        have h2 : ((y : ℝ) + 2) / (P.M + 2) - 1 ≤ |(y : ℝ) - m| / (P.M + 2) := by
          rw [div_sub_one hM2.ne']
          gcongr
          have := le_abs_self ((y : ℝ) - m)
          have := mean_le h hu' hu
          linarith
        linarith
      have h1 : 0 ≤ -Real.log (1 - P.eta) := by
        have := Real.log_nonpos he1.le (by linarith); linarith
      have h2 : 0 ≤ Real.log P.Z := Real.log_nonneg h.hZ1
      have h3 : 0 ≤ Real.log ((y : ℝ) + 1) := Real.log_nonneg (by linarith)
      have h4 := h.hB
      have h5 : 2 * |(y : ℝ) - m| / (P.M + 2) = 2 * (|(y : ℝ) - m| / (P.M + 2)) := by ring
      unfold big; rw [h5]; linarith
  · unfold small; linarith

/-- **Pathwise bound** for the block weights. -/
theorem neg_log_wP_le (h : P.Good) (m0 : ℝ) (n : ℕ) : ∀ (c : ℕ), c < P.T →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ u0 ∈ Icc (0 : ℝ) 1, ∀ u : Fin n → ℝ, (∀ t, u t ∈ Icc (0 : ℝ) 1) →
    ∀ y : Fin n → ℕ, -Real.log (P.wP n s c y) ≤
      ∑ t, P.cost m0 (P.mean ((Fin.cons u0 u : Fin (n + 1) → ℝ) t.castSucc) (u t)) (y t) +
        Real.log (P.psi s) - Real.log (P.psi 1) + P.kap * ((P.T : ℝ) - c) * |s - u0| +
          P.rst * ((c + n : ℝ) / P.T) := by
  have hk := h.kap0
  have hR := h.rst0
  have hT : (0 : ℝ) < P.T := by exact_mod_cast h.hT
  have hG : (0 : ℝ) < P.G := by exact_mod_cast h.hG
  induction n with
  | zero =>
    intro c hc s hs u0 _ u _ y
    have h1 := Real.log_le_log (h.perron.pos 1) (h.perron.one_le h.h0 h.h1 hs)
    have h2 : (0 : ℝ) ≤ (P.T : ℝ) - c := by
      have : (c : ℝ) ≤ P.T := by exact_mod_cast hc.le
      linarith
    have h3 : 0 ≤ P.kap * ((P.T : ℝ) - c) * |s - u0| := by positivity
    have h4 : 0 ≤ P.rst * ((c + (0 : ℕ) : ℝ) / P.T) := by positivity
    simp only [wP, Real.log_one, neg_zero, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    linarith
  | succ n ih =>
    intro c hc s hs u0 hu0 u hu y
    have hcT : (c : ℝ) + 1 ≤ P.T := by exact_mod_cast hc
    set m := P.mean u0 (u 0) with hm
    set e := (|((y 0 : ℕ) : ℝ) - m| + 1) / (P.p0 * P.A) with he
    have he0 : 0 ≤ e := by have := h.h0; have := h.hA; positivity
    have hsum : ∑ t, P.cost m0 (P.mean ((Fin.cons u0 u : Fin (n + 1 + 1) → ℝ) t.castSucc) (u t))
        (y t) = P.cost m0 m (y 0) + ∑ t, P.cost m0 (P.mean
          ((Fin.cons (u 0) (Fin.tail u) : Fin (n + 1) → ℝ) t.castSucc) (Fin.tail u t))
            (Fin.tail y t) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.castSucc_succ, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero,
        Fin.cons_self_tail]
      rfl
    have hstep := neg_log_wt_le h hs hu0 (hu 0) m0 (y 0)
    rw [← hm, ← he] at hstep
    have hcost : P.cost m0 m (y 0) = (if m0 < m then P.big m (y 0) else P.small (y 0)) +
        P.kap * P.T * e := rfl
    have hwt := wt_pos h (s := s) (y 0)
    rw [hsum]
    have hq : 0 ≤ P.kap * |s - u0| := by positivity
    by_cases hreset : c + 1 = P.T
    · -- restart from the grid
      have hcR : (c : ℝ) + 1 = P.T := by exact_mod_cast hreset
      set g := ⌊u 0 * P.G⌋₊ with hg
      have hgG : g ∈ Finset.range (P.G + 1) := by
        rw [Finset.mem_range, Nat.lt_succ_iff]
        refine Nat.floor_le_of_le ?_
        nlinarith [(hu 0).2]
      have hdist : |(g : ℝ) / P.G - u 0| ≤ 1 / P.G := by
        have h1 := Nat.floor_le (mul_nonneg (hu 0).1 hG.le)
        have h2 := Nat.lt_floor_add_one (u 0 * P.G)
        rw [← hg] at h1 h2
        have e1 : (g : ℝ) / P.G - u 0 = ((g : ℝ) - u 0 * P.G) / P.G := by field_simp
        rw [e1, abs_div, abs_of_pos hG]
        gcongr
        rw [abs_le]; constructor <;> linarith
      have hih := ih 0 h.hT _ (grid_mem h hgG) (u 0) (hu 0) (Fin.tail u) (fun t => hu t.succ)
        (Fin.tail y)
      have hle : ((P.G : ℝ) + 1)⁻¹ * P.wP n ((g : ℝ) / P.G) 0 (Fin.tail y) ≤
          ((P.G : ℝ) + 1)⁻¹ * ∑ g ∈ Finset.range (P.G + 1),
            P.wP n ((g : ℝ) / P.G) 0 (Fin.tail y) := by
        gcongr
        exact Finset.single_le_sum (f := fun g : ℕ => P.wP n ((g : ℝ) / P.G) 0 (Fin.tail y))
          (fun g _ => (wP_pos h n _ _ _).le) hgG
      have hw := wP_pos h n ((g : ℝ) / P.G) 0 (Fin.tail y)
      have hlog := Real.log_le_log (by positivity) hle
      rw [Real.log_mul (by positivity) hw.ne', Real.log_inv] at hlog
      have hval : Real.log (P.wP (n + 1) s c y) = Real.log (P.wt s (y 0)) +
          Real.log (((P.G : ℝ) + 1)⁻¹ * ∑ g ∈ Finset.range (P.G + 1),
            P.wP n ((g : ℝ) / P.G) 0 (Fin.tail y)) := by
        rw [← Real.log_mul hwt.ne' (lt_of_lt_of_le (by positivity) hle).ne']
        simp only [wP, if_pos hreset]
      rw [hval]
      have hosc := osc_ge h (nxt_mem (P := P) s (y 0)) (grid_mem h hgG)
      have h1 : P.kap * ((P.T : ℝ) - (0 : ℕ)) * |(g : ℝ) / P.G - u 0| ≤ P.kap * P.T / P.G := by
        rw [Nat.cast_zero, sub_zero, div_eq_mul_one_div (P.kap * P.T)]
        exact mul_le_mul_of_nonneg_left hdist (by positivity)
      have h2 : P.rst * ((c + (n + 1 : ℕ) : ℝ) / P.T) =
          P.rst + P.rst * (((0 : ℕ) + n : ℝ) / P.T) := by
        push_cast
        rw [show (c : ℝ) + (n + 1) = P.T + n by linarith]; field_simp; ring
      have h3 : P.kap * e ≤ P.kap * P.T * e := by
        have : (1 : ℝ) ≤ P.T := by exact_mod_cast h.hT
        have h4 : 0 ≤ P.kap * e := by positivity
        nlinarith
      have h5 : P.kap * ((P.T : ℝ) - c) * |s - u0| = P.kap * |s - u0| := by
        rw [show (P.T : ℝ) - c = 1 by linarith, mul_one]
      rw [h2, h5, hcost]
      have hrst : P.rst = Real.log ((P.G : ℝ) + 1) + P.osc + P.kap * P.T / P.G := rfl
      linarith
    · have hc' : c + 1 < P.T := lt_of_le_of_ne hc hreset
      have hih := ih (c + 1) hc' _ (nxt_mem (P := P) s (y 0)) (u 0) (hu 0) (Fin.tail u)
        (fun t => hu t.succ) (Fin.tail y)
      have hw := wP_pos h n (P.nxt s (y 0)) (c + 1) (Fin.tail y)
      have hval : Real.log (P.wP (n + 1) s c y) = Real.log (P.wt s (y 0)) +
          Real.log (P.wP n (P.nxt s (y 0)) (c + 1) (Fin.tail y)) := by
        rw [← Real.log_mul hwt.ne' hw.ne']
        simp only [wP, if_neg hreset]
      rw [hval]
      have herr := nxt_error h (s := s) (u' := u0) (hu 0) (y 0)
      rw [← hm, ← he] at herr
      have hc2 : 0 ≤ (P.T : ℝ) - ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h1 := mul_le_mul_of_nonneg_left herr (mul_nonneg hk hc2)
      have h2 : P.rst * ((c + (n + 1 : ℕ) : ℝ) / P.T) =
          P.rst * ((((c + 1 : ℕ) : ℝ) + n) / P.T) := by push_cast; ring
      have h3 : P.kap * ((P.T : ℝ) - ((c + 1 : ℕ) : ℝ)) * (|s - u0| + e) + P.kap * |s - u0| +
          P.kap * e ≤ P.kap * ((P.T : ℝ) - c) * |s - u0| + P.kap * P.T * e := by
        have h4 : 0 ≤ P.kap * e * c := by positivity
        push_cast; nlinarith
      rw [h2, hcost]
      linarith

end Params
end InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
