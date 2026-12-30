import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Uniform
import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.EpPos

/-!
# Fixed offsets: limits of the omitted entries (Section IV)
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Filter Topology Finset

lemma tendsto_Tp {φ : ℕ → ℕ → ℝ} {u : ℝ} (h : ∀ q, Tendsto (fun m => φ m q) atTop (𝓝 u)) (i : ℕ) :
    Tendsto (fun m => Tp (φ m) i) atTop (𝓝 (u ^ i / (i.factorial : ℝ))) := by
  unfold Tp
  have hp : Tendsto (fun m => ∏ q ∈ range i, φ m q) atTop (𝓝 (∏ q ∈ range i, u)) :=
    tendsto_finsetProd _ (fun q _ => h q)
  simp only [Finset.prod_const, card_range] at hp
  exact hp.div_const _

lemma tendsto_altP {φ : ℕ → ℕ → ℝ} {u : ℝ} (h : ∀ q, Tendsto (fun m => φ m q) atTop (𝓝 u))
    (p : ℕ) : Tendsto (fun m => altP p (φ m)) atTop (𝓝 (Ep p (-u))) := by
  have e : ∀ m, altP p (φ m) = ∑ i ∈ range (p + 1), (-1 : ℝ) ^ i * Tp (φ m) i :=
    fun m => altP_eq_Tp p (φ m)
  simp_rw [e]
  have hE : Ep p (-u) = ∑ i ∈ range (p + 1), (-1 : ℝ) ^ i * (u ^ i / (i.factorial : ℝ)) := by
    unfold Ep; apply Finset.sum_congr rfl; intro i _; rw [neg_pow]; ring
  rw [hE]
  exact tendsto_finsetSum _ (fun i _ => (tendsto_Tp h i).const_mul _)

/-- Bounded times null is null. -/
lemma bdd_mul_null {a b : ℕ → ℝ} {B : ℝ} (hb : ∀ᶠ m in atTop, |a m| ≤ B)
    (h : Tendsto b atTop (𝓝 0)) : Tendsto (fun m => a m * b m) atTop (𝓝 0) := by
  have h' : Tendsto (fun m => B * |b m|) atTop (𝓝 0) := by
    simpa using (h.abs).const_mul B
  apply squeeze_zero_norm' _ h'
  filter_upwards [hb] with m hm
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)

/-- Positivity of the intersection-side limits. -/
lemma ellI_pos {lam : ℝ} (h0 : 0 < lam) (h2 : lam < 2) {p : ℕ} (hp : p ≠ 1) :
    0 < Ep p (-lam) - (-lam) ^ p / (p.factorial : ℝ) * (max (lam - 1) 0 / lam) := by
  rcases le_or_gt lam 1 with hl | hl
  · rw [max_eq_right (by linarith), zero_div, mul_zero, sub_zero]
    rcases Nat.lt_or_ge p 2 with hp2 | hp2
    · have : p = 0 := by omega
      subst this; simp [Ep]
    · have := Ep_ge_le1 h0.le hl hp2; linarith
  · rw [max_eq_left (by linarith)]
    rcases Nat.lt_or_ge p 5 with hp5 | hp5
    · interval_cases p
      · simp [Ep]; field_simp; linarith
      · exact absurd rfl hp
      · simp [Ep, Finset.sum_range_succ, Nat.factorial]; field_simp; nlinarith
      · simp [Ep, Finset.sum_range_succ, Nat.factorial]; field_simp
        nlinarith [sq_nonneg (lam - 3 / 2)]
      · simp [Ep, Finset.sum_range_succ, Nat.factorial]; field_simp
        nlinarith [mul_pos (sub_pos.2 h2) (show 0 < lam ^ 2 - 2 * lam + 4 by nlinarith [sq_nonneg (lam - 1)])]
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      have hE : Ep (q + 1) (-lam) = Ep q (-lam) + (-lam) ^ (q + 1) / ((q + 1).factorial : ℝ) := by
        unfold Ep; rw [Finset.sum_range_succ]
      have h1 := Ep_ge_ge4 h0.le h2.le (q := q) (by omega)
      have h3 := Ep_ge_ge4 h0.le h2.le (q := q + 1) (by omega)
      have key : Ep (q + 1) (-lam) - (-lam) ^ (q + 1) / ((q + 1).factorial : ℝ) * ((lam - 1) / lam) =
          (1 - 1 / lam) * Ep q (-lam) + (1 / lam) * Ep (q + 1) (-lam) := by
        rw [hE]; field_simp; ring
      rw [key]
      have : 0 < 1 / lam := by positivity
      have : 0 ≤ 1 - 1 / lam := by rw [sub_nonneg, div_le_one h0]; linarith
      nlinarith


lemma PhiH_split (n w k j : ℕ) : PhiH n w k j = altP (j - k) (phiH n w j) -
    ∑ i ∈ range (j - k + 1), (-1 : ℝ) ^ i * Tp (phiH n w j) i * (xc n w k * Rr n w k (j - i)) +
    (-1 : ℝ) ^ (j - k + 1) * Tp (phiH n w j) (j - k + 1) * (yc n w k * Lc n w k) := by
  unfold PhiH
  rw [altP_eq_Tp, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro i _; ring

/-- The fixed-offset Hahn limit as a function of the (bounded) candidate masses. -/
noncomputable def MainH (ξ : ℝ) (l : ℕ) (x y : ℝ) : ℝ :=
  Ep l (-ξ) - (-ξ) ^ l / (l.factorial : ℝ) * (x + y / ((l : ℝ) + 1))

lemma MainH_conv (ξ : ℝ) (l : ℕ) (θ : ℝ) :
    Ep (l + 1) (-ξ) - (-ξ) ^ (l + 1) / ((l + 1).factorial : ℝ) * θ =
      θ * Ep l (-ξ) + (1 - θ) * Ep (l + 1) (-ξ) := by
  have hE : Ep (l + 1) (-ξ) = Ep l (-ξ) + (-ξ) ^ (l + 1) / ((l + 1).factorial : ℝ) := by
    unfold Ep; rw [Finset.sum_range_succ]
  rw [hE]; ring

/-- `g(ξ) = (2-ξ)(ξ²-3ξ+6)/12`. -/
noncomputable def gH (ξ : ℝ) : ℝ := (2 - ξ) * (ξ ^ 2 - 3 * ξ + 6) / 12

lemma gH_pos {ξ : ℝ} (h : ξ < 2) : 0 < gH ξ := by
  unfold gH
  have : 0 < ξ ^ 2 - 3 * ξ + 6 := by nlinarith [sq_nonneg (ξ - 3 / 2)]
  have : 0 < 2 - ξ := by linarith
  positivity


lemma MainH_ge (ξ : ℝ) {l : ℕ} (hl : 1 ≤ l) {x y : ℝ} (hθ0 : 0 ≤ x + y / ((l : ℝ) + 1))
    (hθ1 : x + y / ((l : ℝ) + 1) ≤ 1) {c0 : ℝ} (h1 : c0 ≤ Ep (l - 1) (-ξ)) (h2 : c0 ≤ Ep l (-ξ)) :
    c0 ≤ MainH ξ l x y := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h1
  unfold MainH; rw [MainH_conv]
  nlinarith

lemma MainH_two (ξ x y : ℝ) : MainH ξ 2 x y = 1 - ξ + ξ ^ 2 / 2 - ξ ^ 2 / 2 * (x + y / 3) := by
  unfold MainH Ep; norm_num [Finset.sum_range_succ, Nat.factorial]; ring

lemma MainH_three (ξ x y : ℝ) :
    MainH ξ 3 x y = 1 - ξ + ξ ^ 2 / 2 - ξ ^ 3 / 6 + ξ ^ 3 / 6 * (x + y / 4) := by
  unfold MainH Ep; norm_num [Finset.sum_range_succ, Nat.factorial]; ring

lemma MainH_four (ξ x y : ℝ) :
    MainH ξ 4 x y = 1 - ξ + ξ ^ 2 / 2 - ξ ^ 3 / 6 + ξ ^ 4 / 24 - ξ ^ 4 / 24 * (x + y / 5) := by
  unfold MainH Ep; norm_num [Finset.sum_range_succ, Nat.factorial]; ring

namespace Regime

variable {n w k : ℕ → ℕ} {t c : ℝ} (R : Regime n w k t c)
include R

lemma ev_kge (L : ℕ) : ∀ᶠ m in atTop, L ≤ k m := by
  have h : Tendsto (fun m => (k m : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun m => (k m : ℝ) / w m * w m) atTop atTop :=
      Tendsto.pos_mul_atTop R.ht0 R.hk R.hw
    refine h1.congr' ?_
    filter_upwards [R.w_pos] with m hm; field_simp
  filter_upwards [h.eventually (eventually_ge_atTop (L : ℝ))] with m hm
  exact_mod_cast hm

lemma D_atTop : Tendsto (fun m => Dr (w m) (k m)) atTop atTop := by
  have h1 : Tendsto (fun m => Dr (w m) (k m) / w m * w m) atTop atTop :=
    Tendsto.pos_mul_atTop (by linarith [R.ht1]) R.d_lim R.hw
  refine h1.congr' ?_
  filter_upwards [R.w_pos] with m hm; field_simp

lemma ev_gap (L : ℕ) : ∀ᶠ m in atTop, k m + L ≤ w m := by
  filter_upwards [R.D_atTop.eventually (eventually_ge_atTop ((L : ℝ) + 1))] with m hm
  unfold Dr at hm
  have : ((k m + L : ℕ) : ℝ) ≤ w m := by push_cast; linarith
  exact_mod_cast this

/-- The intersection factors at fixed offset tend to `λ`. -/
lemma phiI_lim (p q : ℕ) :
    Tendsto (fun m => phiI (n m) (w m) (k m - 1 - p) q) atTop (𝓝 (lam t c)) := by
  have hd := R.d_lim.add (R.inv_w.const_mul ((p : ℝ) - q))
  have hden := R.q_lim.add ((R.hk.mul R.inv_w).add ((R.inv_w.pow 2).const_mul (1 + (p : ℝ) - q)))
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hd hden
  have h := (hd.pow 2).div hden R.hc.ne'
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos, R.std, R.ev_kge (p + 1), R.ev_gap (q + 1)] with m hm hs hkp hgap
  simp only [Pi.div_apply]
  have hc : ((k m - 1 - p : ℕ) : ℝ) = (k m : ℝ) - 1 - p := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  unfold phiI
  rw [hc]
  have hpos : 0 < (n m : ℝ) - ((k m : ℝ) - 1 - p) - q := by
    have h1 : ((k m + (q + 1) : ℕ) : ℝ) ≤ w m := by exact_mod_cast hgap
    have h2 : ((2 * w m : ℕ) : ℝ) ≤ n m := by exact_mod_cast hs.hn
    push_cast at h1 h2
    have : (0 : ℝ) ≤ p := by positivity
    linarith
  have e1 : Dr (w m) (k m) / (w m : ℝ) + (p - q) * (1 / (w m : ℝ)) =
      ((w m : ℝ) - ((k m : ℝ) - 1 - p) - q) / w m := by unfold Dr; field_simp; ring
  have e2 : Qr (n m) (k m) / (w m : ℝ) ^ 2 + ((k m : ℝ) / w m * (1 / (w m : ℝ)) +
      (1 + (p : ℝ) - q) * (1 / (w m : ℝ)) ^ 2) =
      ((n m : ℝ) - ((k m : ℝ) - 1 - p) - q) / (w m : ℝ) ^ 2 := by unfold Qr; field_simp; ring
  rw [e1, e2]
  field_simp

/-- The Hahn factors at fixed offset tend to `ξ`. -/
lemma phiH_lim (l q : ℕ) :
    Tendsto (fun m => phiH (n m) (w m) (k m + l) q) atTop (𝓝 (xi t c)) := by
  have ha := R.hk.add (R.inv_w.const_mul ((l : ℝ) - q))
  have hb := R.d_lim.add (R.inv_w.const_mul ((q : ℝ) - l))
  have hden := R.q_lim.add ((R.inv_w.pow 2).const_mul (2 - 2 * (l : ℝ) + q))
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at ha hb hden
  have h := (ha.mul hb).div hden R.hc.ne'
  refine Tendsto.congr' ?_ h
  filter_upwards [R.w_pos, R.std, R.ev_gap (l + 1)] with m hm hs hgap
  simp only [Pi.div_apply, Pi.mul_apply]
  unfold phiH
  push_cast
  have hpos : 0 < (n m : ℝ) + 2 - 2 * ((k m : ℝ) + l) + q := by
    have h1 : ((k m + (l + 1) : ℕ) : ℝ) ≤ w m := by exact_mod_cast hgap
    have h2 : ((2 * w m : ℕ) : ℝ) ≤ n m := by exact_mod_cast hs.hn
    push_cast at h1 h2
    have : (0 : ℝ) ≤ q := by positivity
    linarith
  have e1 : (k m : ℝ) / w m + (l - q) * (1 / (w m : ℝ)) = ((k m : ℝ) + l - q) / w m := by
    field_simp; ring
  have e2 : Dr (w m) (k m) / (w m : ℝ) + (q - l) * (1 / (w m : ℝ)) =
      ((w m : ℝ) - ((k m : ℝ) + l) + q + 1) / w m := by unfold Dr; field_simp; ring
  have e3 : Qr (n m) (k m) / (w m : ℝ) ^ 2 + (2 - 2 * (l : ℝ) + q) * (1 / (w m : ℝ)) ^ 2 =
      ((n m : ℝ) + 2 - 2 * ((k m : ℝ) + l) + q) / (w m : ℝ) ^ 2 := by unfold Qr; field_simp; ring
  rw [e1, e2, e3]
  field_simp
  try ring

lemma sigma_pos : 0 < min (S0 t c) 1 / 2 := by
  have := R.S0_pos; exact div_pos (lt_min this one_pos) two_pos

/-- `x > 0` and `x ≥ σ / max(1, A_k)` eventually. -/
lemma ev_xlow (hξ : xi t c < 2) : ∀ᶠ m in atTop,
    min (S0 t c) 1 / 2 / max 1 (Ac (n m) (w m) (k m) (k m)) ≤ xc (n m) (w m) (k m) ∧
      0 < xc (n m) (w m) (k m) := by
  have hσ := R.sigma_pos
  have hσ1 : min (S0 t c) 1 / 2 ≤ 1 := by have := min_le_right (S0 t c) 1; linarith
  filter_upwards [R.ev_unif hξ (lt_add_one (1 / c)) (lt_add_one (1 / xi t c))
    (lt_add_one |(1 - t) / c * ((1 - t) * (lam t c - 1) / lam t c ^ 2)|) one_pos one_pos]
    with m hm
  obtain ⟨hs, hb, hS, hmf, -⟩ := hm
  have hx := x_lower hs hb hσ hσ1 hS hmf
  have hM : 0 < max 1 (Ac (n m) (w m) (k m) (k m)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact ⟨hx, lt_of_lt_of_le (div_pos hσ hM) hx⟩

lemma inv_wx_lim (hξ : xi t c < 2) (hl : lam t c ≤ 1) :
    Tendsto (fun m => 1 / ((w m : ℝ) * xc (n m) (w m) (k m))) atTop (𝓝 0) := by
  set σ := min (S0 t c) 1 / 2 with hσdef
  have hσ := R.sigma_pos
  have hmax : Tendsto (fun m => max (1 / (w m : ℝ)) (Ac (n m) (w m) (k m) (k m) / w m)) atTop
      (𝓝 (max 0 ((1 - t) * (lam t c - 1) / lam t c ^ 2))) := R.inv_w.max R.Ak_lim
  have hκ : (1 - t) * (lam t c - 1) / lam t c ^ 2 ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [R.ht1]) (by linarith)
  rw [max_eq_left hκ] at hmax
  have hup := hmax.div_const σ
  rw [zero_div] at hup
  apply squeeze_zero' _ _ hup
  · filter_upwards [R.ev_xlow hξ, R.w_pos] with m hx hm
    exact (one_div_pos.2 (mul_pos hm hx.2)).le
  · filter_upwards [R.ev_xlow hξ, R.w_pos] with m hx hm
    obtain ⟨hx1, hx2⟩ := hx
    have hM : 0 < max 1 (Ac (n m) (w m) (k m) (k m)) := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [max_div_div_right hm.le, div_div, div_le_div_iff₀ (mul_pos hm hx2) (mul_pos hm hσ)]
    rw [div_le_iff₀ hM] at hx1
    nlinarith

lemma Ak_atTop (hl : 1 < lam t c) :
    Tendsto (fun m => Ac (n m) (w m) (k m) (k m)) atTop atTop := by
  have hκ : 0 < (1 - t) * (lam t c - 1) / lam t c ^ 2 := by
    have := R.lam_pos
    apply div_pos (mul_pos (by linarith [R.ht1]) (by linarith)) (by positivity)
  have h1 := Tendsto.pos_mul_atTop hκ R.Ak_lim R.hw
  refine h1.congr' ?_
  filter_upwards [R.w_pos] with m hm; field_simp

/-- For `λ > 1` the first row is eventually tight. -/
lemma ev_tight (hξ : xi t c < 2) (hl : 1 < lam t c) : ∀ᶠ m in atTop,
    Ac (n m) (w m) (k m) (k m) * xc (n m) (w m) (k m) +
      Ac (n m) (w m) (k m) 1 * yc (n m) (w m) (k m) = 1 ∧ 1 ≤ Ac (n m) (w m) (k m) (k m) := by
  have hS0 := R.S0_pos
  filter_upwards [R.ev_basic hξ, R.ev_branchOK hξ, R.std,
    (R.Ak_atTop hl).eventually (eventually_gt_atTop (2 / S0 t c + 1))] with m hbas hb hs hA
  obtain ⟨-, -, -, -, -, h6, -⟩ := hbas
  have hA1 : 1 ≤ Ac (n m) (w m) (k m) (k m) := by
    have : 0 ≤ 2 / S0 t c := by positivity
    linarith
  refine ⟨?_, hA1⟩
  by_cases hbr : zc (n m) (w m) (k m) ≤ bc (n m) (w m) (k m)
  · obtain ⟨hx, hy⟩ := branch1_xy hbr
    rw [hy, mul_zero, add_zero, hx]
    have hP : Pc (n m) (w m) (k m) = 1 / Ac (n m) (w m) (k m) (k m) := by
      unfold Pc; rw [max_eq_right hA1]
    have hPS : Pc (n m) (w m) (k m) ≤ Sc (n m) (w m) (k m) := by
      rw [hP, div_le_iff₀ (by linarith)]
      have : 2 / S0 t c < Ac (n m) (w m) (k m) (k m) := by linarith
      rw [div_lt_iff₀ hS0] at this
      nlinarith
    unfold bc; rw [min_eq_left hPS, hP]; field_simp
  · exact (tight_mixed hs hbr (hb.mixed (lt_of_not_ge hbr))).1

/-- `D/(w-s) → 1` at fixed offset. -/
lemma Dws_lim (p : ℕ) :
    Tendsto (fun m => Dr (w m) (k m) / ((w m : ℝ) - ((k m - 1 - p : ℕ) : ℝ))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun m => (p : ℝ) * (Dr (w m) (k m))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp R.D_atTop).const_mul (p : ℝ)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x := (1 : ℝ))).add h0)
    (by norm_num)
  rw [add_zero, div_one] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [R.std, R.ev_kge (p + 1)] with m hs hkp
  have hc : ((k m - 1 - p : ℕ) : ℝ) = (k m : ℝ) - 1 - p := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [hc]
  try simp only [Pi.div_apply]
  have hD := hs.D_ge
  have : (w m : ℝ) - ((k m : ℝ) - 1 - p) = Dr (w m) (k m) + p := by unfold Dr; ring
  rw [this]
  have : (0 : ℝ) ≤ p := by positivity
  field_simp

/-- The correction ratio `ζ = (D/(w-s) - yL)/(w x)`. -/
noncomputable def zeta (n w k p : ℕ) : ℝ :=
  (Dr w k / ((w : ℝ) - ((k - 1 - p : ℕ) : ℝ)) - yc n w k * Lc n w k) / ((w : ℝ) * xc n w k)

lemma zeta_lim (hξ : xi t c < 2) (hlam : lam t c < 2) (p : ℕ) :
    Tendsto (fun m => zeta (n m) (w m) (k m) p) atTop
      (𝓝 (max ((1 - t) * (lam t c - 1) / lam t c ^ 2) 0)) := by
  have hxi := R.xi_pos
  rcases le_or_gt (lam t c) 1 with hl | hl
  · have hκ : (1 - t) * (lam t c - 1) / lam t c ^ 2 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [R.ht1]) (by linarith)
    rw [max_eq_right hκ]
    have hb : ∀ᶠ m in atTop, |Dr (w m) (k m) / ((w m : ℝ) - ((k m - 1 - p : ℕ) : ℝ)) -
        yc (n m) (w m) (k m) * Lc (n m) (w m) (k m)| ≤ 2 + (1 / xi t c + 1) := by
      filter_upwards [(R.Dws_lim p).eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
        (R.Dws_lim p).eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
        R.ev_unif hξ (lt_add_one (1 / c)) (lt_add_one (1 / xi t c))
          (lt_add_one |(1 - t) / c * ((1 - t) * (lam t c - 1) / lam t c ^ 2)|) one_pos one_pos]
        with m h1 h2 hm
      obtain ⟨hs, hb, -, -, -, -, -, -, hLm, -⟩ := hm
      have hy0 := hb.y_nonneg
      have hy1 : yc (n m) (w m) (k m) ≤ 1 := by have := hb.xy_le; have := hb.x_nonneg; linarith
      have hL0 := Lc_nonneg hs
      rw [abs_le]; constructor <;> nlinarith
    have h := bdd_mul_null hb (R.inv_wx_lim hξ hl)
    refine h.congr' ?_
    filter_upwards with m
    unfold zeta; ring
  · rw [max_eq_left (by
      have := R.lam_pos
      exact (div_pos (mul_pos (by linarith [R.ht1]) (by linarith)) (by positivity)).le)]
    set η : ℝ := min 1 (S0 t c / 2) with hη
    have hη0 : 0 < η := lt_min one_pos (by have := R.S0_pos; positivity)
    -- numerator minus denominator tends to zero
    have hLA : Tendsto (fun m => Lc (n m) (w m) (k m) - Ac (n m) (w m) (k m) 1) atTop (𝓝 0) := by
      have := R.L_lim.sub R.A1_lim; rw [sub_self] at this
      refine this.congr' ?_; filter_upwards with m; unfold Lc; rfl
    have hyb : ∀ᶠ m in atTop, |yc (n m) (w m) (k m)| ≤ 1 := by
      filter_upwards [R.ev_branchOK hξ] with m hb
      rw [abs_le]; constructor <;> [linarith [hb.y_nonneg]; linarith [hb.xy_le, hb.x_nonneg]]
    have hd : Tendsto (fun m => (Dr (w m) (k m) / ((w m : ℝ) - ((k m - 1 - p : ℕ) : ℝ)) -
        yc (n m) (w m) (k m) * Lc (n m) (w m) (k m)) -
        (1 - Ac (n m) (w m) (k m) 1 * yc (n m) (w m) (k m))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m => Dr (w m) (k m) / ((w m : ℝ) - ((k m - 1 - p : ℕ) : ℝ)) - 1)
          atTop (𝓝 0) := by simpa using (R.Dws_lim p).sub_const 1
      have h2 := bdd_mul_null hyb hLA
      have := h1.sub h2
      rw [sub_zero] at this
      refine this.congr' ?_; filter_upwards with m; ring
    -- denominator bounded below
    have hden : ∀ᶠ m in atTop, η ≤ 1 - Ac (n m) (w m) (k m) 1 * yc (n m) (w m) (k m) := by
      filter_upwards [R.ev_basic hξ, R.ev_branchOK hξ, R.std] with m hbas hb hs
      obtain ⟨-, -, -, -, -, -, h7⟩ := hbas
      have hyu := y_upper hs hb
      have hA1 := Ac_one_pos hs
      have hG1 := Gc_pos hs (le_refl 1)
      have : Ac (n m) (w m) (k m) 1 * yc (n m) (w m) (k m) ≤
          max 0 (mc (n m) (w m) (k m) * fc (n m) (w m) (k m)) := by
        have h := mul_le_mul_of_nonneg_left hyu hA1.le
        refine h.trans ?_
        rw [mul_max_of_nonneg _ _ hA1.le, mul_zero]
        apply max_le_max le_rfl
        unfold mc; rw [div_mul_eq_mul_div, mul_div_assoc]
      rcases le_total 0 (mc (n m) (w m) (k m) * fc (n m) (w m) (k m)) with h | h
      · rw [max_eq_right h] at this
        have : η ≤ S0 t c / 2 := min_le_right _ _
        linarith
      · rw [max_eq_left h] at this
        have : η ≤ 1 := min_le_left _ _
        linarith
    have hratio : Tendsto (fun m => (Dr (w m) (k m) / ((w m : ℝ) - ((k m - 1 - p : ℕ) : ℝ)) -
        yc (n m) (w m) (k m) * Lc (n m) (w m) (k m)) /
        (1 - Ac (n m) (w m) (k m) 1 * yc (n m) (w m) (k m))) atTop (𝓝 1) := by
      have hq : Tendsto (fun m => ((Dr (w m) (k m) / ((w m : ℝ) - ((k m - 1 - p : ℕ) : ℝ)) -
          yc (n m) (w m) (k m) * Lc (n m) (w m) (k m)) -
          (1 - Ac (n m) (w m) (k m) 1 * yc (n m) (w m) (k m))) *
          (1 / (1 - Ac (n m) (w m) (k m) 1 * yc (n m) (w m) (k m)))) atTop (𝓝 0) := by
        have hb2 : ∀ᶠ m in atTop, |1 / (1 - Ac (n m) (w m) (k m) 1 * yc (n m) (w m) (k m))| ≤ 1 / η := by
          filter_upwards [hden] with m hm
          rw [abs_of_pos (by have := lt_of_lt_of_le hη0 hm; positivity)]
          exact one_div_le_one_div_of_le hη0 hm
        have := bdd_mul_null hb2 hd
        refine this.congr' ?_; filter_upwards with m; ring
      have := hq.add_const 1
      rw [zero_add] at this
      refine this.congr' ?_
      filter_upwards [hden] with m hm
      have : 1 - Ac (n m) (w m) (k m) 1 * yc (n m) (w m) (k m) ≠ 0 := by linarith
      rw [one_div, sub_mul, mul_inv_cancel₀ this]
      ring
    have h := R.Ak_lim.mul hratio
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [R.ev_tight hξ hl, R.w_pos, hden] with m ht hm hd'
    obtain ⟨ht, hA1⟩ := ht
    unfold zeta
    have hx : (w m : ℝ) * xc (n m) (w m) (k m) =
        (w m : ℝ) * (1 - Ac (n m) (w m) (k m) 1 * yc (n m) (w m) (k m)) /
          Ac (n m) (w m) (k m) (k m) := by
      rw [eq_div_iff (by linarith)]; linear_combination (w m : ℝ) * ht
    rw [hx]
    have : 1 - Ac (n m) (w m) (k m) 1 * yc (n m) (w m) (k m) ≠ 0 := by linarith
    have : Ac (n m) (w m) (k m) (k m) ≠ 0 := by linarith
    field_simp

/-- Fixed intersection offsets `p ≠ 1`. -/
theorem fixedI (hξ : xi t c < 2) (hlam : lam t c < 2) {p : ℕ} (hp : p ≠ 1) :
    ∀ᶠ m in atTop, 0 < PhiI (n m) (w m) (k m) (k m - 1 - p) := by
  have hl0 := R.lam_pos
  set ℓ := Ep p (-lam t c) - (-1 : ℝ) ^ p * ((1 - t) / c) * (lam t c ^ p / (p.factorial : ℝ)) *
    max ((1 - t) * (lam t c - 1) / lam t c ^ 2) 0 with hℓ
  have hℓpos : 0 < ℓ := by
    have key : (-1 : ℝ) ^ p * ((1 - t) / c) * (lam t c ^ p / (p.factorial : ℝ)) *
        max ((1 - t) * (lam t c - 1) / lam t c ^ 2) 0 =
        (-lam t c) ^ p / (p.factorial : ℝ) * (max (lam t c - 1) 0 / lam t c) := by
      have hc := R.hc
      have h1t : 1 - t ≠ 0 := by linarith [R.ht1]
      rcases le_or_gt (lam t c) 1 with hl | hl
      · rw [max_eq_right (by
            apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
            exact mul_nonpos_of_nonneg_of_nonpos (by linarith [R.ht1]) (by linarith)),
          max_eq_right (by linarith)]
        ring
      · rw [max_eq_left (div_pos (mul_pos (by linarith [R.ht1]) (by linarith)) (by positivity)).le,
          max_eq_left (by linarith), neg_pow]
        have hLd : (1 - t) / c * ((1 - t) * (lam t c - 1) / lam t c ^ 2) =
            (lam t c - 1) / lam t c := by
          have e1 : (1 - t) / c * ((1 - t) * (lam t c - 1) / lam t c ^ 2) =
              ((1 - t) ^ 2 / c) * (lam t c - 1) / lam t c ^ 2 := by ring
          rw [e1, show (1 - t) ^ 2 / c = lam t c from rfl]
          have : lam t c ≠ 0 := by linarith
          field_simp
          try ring
        rw [← hLd]
        ring
    rw [hℓ, key]
    exact ellI_pos hl0 hlam hp
  have hΨ : Tendsto (fun m => altP p (phiI (n m) (w m) (k m - 1 - p)) -
      (-1 : ℝ) ^ p * ((w m : ℝ) * (Dr (w m) (k m) / ((n m : ℝ) - k m + 1))) *
        Tp (phiI (n m) (w m) (k m - 1 - p)) p * zeta (n m) (w m) (k m) p) atTop (𝓝 ℓ) := by
    have hφ : ∀ q, Tendsto (fun m => phiI (n m) (w m) (k m - 1 - p) q) atTop (𝓝 (lam t c)) :=
      fun q => R.phiI_lim p q
    exact (tendsto_altP hφ p).sub
      ((((R.wrho_lim).const_mul ((-1 : ℝ) ^ p)).mul (tendsto_Tp hφ p)).mul (R.zeta_lim hξ hlam p))
  filter_upwards [hΨ.eventually (lt_mem_nhds hℓpos), R.ev_xlow hξ, R.w_pos, R.ev_kge (p + 1)]
    with m hm hx hw hkp
  have hsub : k m - 1 - (k m - 1 - p) = p := by omega
  unfold PhiI
  rw [hsub]
  have hxw : (w m : ℝ) * xc (n m) (w m) (k m) ≠ 0 := (mul_pos hw hx.2).ne'
  have e : xc (n m) (w m) (k m) * altP p (phiI (n m) (w m) (k m - 1 - p)) -
      (-1 : ℝ) ^ p * (Dr (w m) (k m) / ((n m : ℝ) - k m + 1)) *
        Tp (phiI (n m) (w m) (k m - 1 - p)) p *
        (Dr (w m) (k m) / ((w m : ℝ) - ((k m - 1 - p : ℕ) : ℝ)) -
          yc (n m) (w m) (k m) * Lc (n m) (w m) (k m)) =
      xc (n m) (w m) (k m) * (altP p (phiI (n m) (w m) (k m - 1 - p)) -
        (-1 : ℝ) ^ p * ((w m : ℝ) * (Dr (w m) (k m) / ((n m : ℝ) - k m + 1))) *
          Tp (phiI (n m) (w m) (k m - 1 - p)) p * zeta (n m) (w m) (k m) p) := by
    unfold zeta
    have hxne : xc (n m) (w m) (k m) ≠ 0 := hx.2.ne'
    have hwne : (w m : ℝ) ≠ 0 := hw.ne'
    field_simp
    try ring
  rw [e]
  exact mul_pos hx.2 hm

lemma G_ratio_lim : Tendsto (fun m => Gc (n m) (w m) (k m) (k m) / Gc (n m) (w m) (k m) 1) atTop
    (𝓝 2) := by
  have h := R.Gk_lim.div R.G1_lim (by have := R.lam_pos; positivity)
  rw [show lam t c / (lam t c / 2) = 2 by field_simp [R.lam_pos.ne']] at h
  exact h

lemma fG1_lim : Tendsto (fun m => fc (n m) (w m) (k m) / Gc (n m) (w m) (k m) 1) atTop
    (𝓝 (z0 t c * 2)) := by
  have h := R.z_lim.mul R.G_ratio_lim
  refine h.congr' ?_
  filter_upwards [R.std] with m hs
  have hGk := Gc_pos hs (show 1 ≤ k m by have := hs.hk; omega)
  have hG1 := Gc_pos hs (le_refl 1)
  unfold zc; field_simp

/-- On the mixed branch, `x + y/r = x(1-g/r) + (f/G_1)/r` and `x ≤ z`. -/
lemma mixed_xy {N W K : ℕ} (hs : Std N W K) (hb : BranchOK N W K) (hbr : ¬ zc N W K ≤ bc N W K)
    (r : ℝ) (hr : r ≠ 0) :
    xc N W K + yc N W K / r = xc N W K * (1 - Gc N W K K / Gc N W K 1 / r) +
      fc N W K / Gc N W K 1 / r ∧ xc N W K ≤ zc N W K := by
  have hk1 : 1 ≤ K := by have := hs.hk; omega
  have hGk := Gc_pos hs hk1
  have hG1 := Gc_pos hs (le_refl 1)
  have ht := (tight_mixed hs hbr (hb.mixed (lt_of_not_ge hbr))).2
  have hy : yc N W K = (fc N W K - Gc N W K K * xc N W K) / Gc N W K 1 := by
    rw [eq_div_iff hG1.ne']; linarith
  refine ⟨?_, ?_⟩
  · rw [hy]; field_simp; ring
  · unfold zc; rw [le_div_iff₀ hGk]; nlinarith [hb.y_nonneg]

lemma ev_theta2 (hξ : xi t c < 2) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in atTop,
    ¬ zc (n m) (w m) (k m) ≤ bc (n m) (w m) (k m) →
      xc (n m) (w m) (k m) + yc (n m) (w m) (k m) / 3 ≤ z0 t c + ε := by
  have h := (R.z_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (R.G_ratio_lim.div_const 3))).add (R.fG1_lim.div_const 3)
  rw [show z0 t c * (1 - 2 / 3) + z0 t c * 2 / 3 = z0 t c by ring] at h
  filter_upwards [h.eventually (gt_mem_nhds (show z0 t c < z0 t c + ε by linarith)),
    R.G_ratio_lim.eventually (gt_mem_nhds (show (2 : ℝ) < 3 by norm_num)),
    R.ev_branchOK hξ, R.std] with m h1 h2 hb hs hbr
  obtain ⟨e, hxz⟩ := R.mixed_xy hs hb hbr 3 (by norm_num)
  rw [e]
  have hc : 0 ≤ 1 - Gc (n m) (w m) (k m) (k m) / Gc (n m) (w m) (k m) 1 / 3 := by
    rw [sub_nonneg, div_le_one (by norm_num)]; linarith
  have := mul_le_mul_of_nonneg_right hxz hc
  linarith

lemma ev_theta3 (hξ : xi t c < 2) (hξ1 : 1 < xi t c) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in atTop,
    z0 t c / 2 - ε ≤ xc (n m) (w m) (k m) + yc (n m) (w m) (k m) / 4 := by
  have hz0 : 0 < z0 t c := by
    unfold z0; have := R.xi_pos; rw [sub_pos, div_lt_one this]; exact hξ1
  filter_upwards [(R.fG1_lim.div_const 4).eventually
      (lt_mem_nhds (show z0 t c / 2 - ε < z0 t c * 2 / 4 by linarith)),
    R.z_lim.eventually (lt_mem_nhds (show z0 t c / 2 - ε < z0 t c by linarith)),
    R.G_ratio_lim.eventually (gt_mem_nhds (show (2 : ℝ) < 4 by norm_num)),
    R.ev_branchOK hξ, R.std] with m h1 h2 h3 hb hs
  by_cases hbr : zc (n m) (w m) (k m) ≤ bc (n m) (w m) (k m)
  · obtain ⟨hx, hy⟩ := branch1_xy hbr
    rw [hy, hx]; linarith
  · obtain ⟨e, -⟩ := R.mixed_xy hs hb hbr 4 (by norm_num)
    rw [e]
    have hc : 0 ≤ 1 - Gc (n m) (w m) (k m) (k m) / Gc (n m) (w m) (k m) 1 / 4 := by
      rw [sub_nonneg, div_le_one (by norm_num)]; linarith
    have := mul_nonneg hb.x_nonneg hc
    linarith

lemma ev_theta4 (hξ : xi t c < 2) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in atTop,
    xc (n m) (w m) (k m) + yc (n m) (w m) (k m) / 5 ≤ S0 t c + ε := by
  have hgap : z0 t c < S0 t c := by
    have := R.S0_sub_z0; have := R.xi_pos
    have : 0 < (2 - xi t c) / xi t c ^ 2 := by apply div_pos <;> nlinarith
    linarith
  have h := (R.z_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (R.G_ratio_lim.div_const 5))).add (R.fG1_lim.div_const 5)
  rw [show z0 t c * (1 - 2 / 5) + z0 t c * 2 / 5 = z0 t c by ring] at h
  filter_upwards [h.eventually (gt_mem_nhds (show z0 t c < S0 t c + ε by linarith)),
    R.S_lim.eventually (gt_mem_nhds (show S0 t c < S0 t c + ε by linarith)),
    R.G_ratio_lim.eventually (gt_mem_nhds (show (2 : ℝ) < 5 by norm_num)),
    R.ev_branchOK hξ, R.std] with m h1 h2 h3 hb hs
  by_cases hbr : zc (n m) (w m) (k m) ≤ bc (n m) (w m) (k m)
  · obtain ⟨hx, hy⟩ := branch1_xy hbr
    rw [hy, hx]
    have : bc (n m) (w m) (k m) ≤ Sc (n m) (w m) (k m) := min_le_right _ _
    linarith
  · obtain ⟨e, hxz⟩ := R.mixed_xy hs hb hbr 5 (by norm_num)
    rw [e]
    have hc : 0 ≤ 1 - Gc (n m) (w m) (k m) (k m) / Gc (n m) (w m) (k m) 1 / 5 := by
      rw [sub_nonneg, div_le_one (by norm_num)]; linarith
    have := mul_le_mul_of_nonneg_right hxz hc
    linarith

/-- `PhiH - MainH → 0` at fixed offset. -/
lemma PhiH_main_lim (hξ : xi t c < 2) (l : ℕ) :
    Tendsto (fun m => PhiH (n m) (w m) (k m) (k m + l) -
      MainH (xi t c) l (xc (n m) (w m) (k m)) (yc (n m) (w m) (k m))) atTop (𝓝 0) := by
  have hxi := R.xi_pos
  have hφ : ∀ q, Tendsto (fun m => phiH (n m) (w m) (k m + l) q) atTop (𝓝 (xi t c)) :=
    fun q => R.phiH_lim l q
  have hA := (tendsto_altP hφ l).sub_const (Ep l (-xi t c))
  rw [sub_self] at hA
  -- Rr (k+l-i) → 0 for i < l
  have hR : ∀ i ∈ range l, Tendsto (fun m => Rr (n m) (w m) (k m) (k m + l - i)) atTop (𝓝 0) := by
    intro i hi; simp only [mem_range] at hi
    apply squeeze_zero' _ _ R.Rk1_lim
    · filter_upwards [R.std, R.ev_gap l] with m hs hg
      exact (Rr_le_k1 hs _ (by omega) (by omega)).1
    · filter_upwards [R.std, R.ev_gap l] with m hs hg
      exact (Rr_le_k1 hs _ (by omega) (by omega)).2
  have hS : Tendsto (fun m => ∑ i ∈ range l, (-1 : ℝ) ^ i * Tp (phiH (n m) (w m) (k m + l)) i *
      Rr (n m) (w m) (k m) (k m + l - i)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (range l) (fun i hi =>
      ((tendsto_Tp hφ i).const_mul ((-1 : ℝ) ^ i)).mul (hR i hi))
    simpa using this
  have hTl := (tendsto_Tp hφ l).sub_const (xi t c ^ l / (l.factorial : ℝ))
  rw [sub_self] at hTl
  have hTL := ((tendsto_Tp hφ (l + 1)).mul R.L_lim).sub_const
    (xi t c ^ l / ((l + 1).factorial : ℝ))
  rw [show xi t c ^ (l + 1) / ((l + 1).factorial : ℝ) * (1 / xi t c) -
      xi t c ^ l / ((l + 1).factorial : ℝ) = 0 by rw [pow_succ]; field_simp; ring] at hTL
  have hX : Tendsto (fun m => ∑ i ∈ range l, (-1 : ℝ) ^ i * Tp (phiH (n m) (w m) (k m + l)) i *
      Rr (n m) (w m) (k m) (k m + l - i) + (-1 : ℝ) ^ l *
      (Tp (phiH (n m) (w m) (k m + l)) l - xi t c ^ l / (l.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using hS.add (hTl.const_mul ((-1 : ℝ) ^ l))
  have hY : Tendsto (fun m => (-1 : ℝ) ^ l * (Tp (phiH (n m) (w m) (k m + l)) (l + 1) *
      ((Qr (n m) (k m) + 2) / (Dr (w m) (k m) * k m)) - xi t c ^ l / ((l + 1).factorial : ℝ)))
      atTop (𝓝 0) := by simpa using hTL.const_mul ((-1 : ℝ) ^ l)
  have hxb : ∀ᶠ m in atTop, |xc (n m) (w m) (k m)| ≤ 1 := by
    filter_upwards [R.ev_branchOK hξ] with m hb
    rw [abs_le]; constructor <;> [linarith [hb.x_nonneg]; linarith [hb.xy_le, hb.y_nonneg]]
  have hyb : ∀ᶠ m in atTop, |yc (n m) (w m) (k m)| ≤ 1 := by
    filter_upwards [R.ev_branchOK hξ] with m hb
    rw [abs_le]; constructor <;> [linarith [hb.y_nonneg]; linarith [hb.xy_le, hb.x_nonneg]]
  have htot := (hA.sub (bdd_mul_null hxb hX)).sub (bdd_mul_null hyb hY)
  rw [sub_zero, sub_zero] at htot
  refine htot.congr' ?_
  filter_upwards [R.std] with m hs
  have hRk : Rr (n m) (w m) (k m) (k m + l - l) = 1 := by
    rw [Nat.add_sub_cancel]
    exact Rr_self (by have := hs.hkw; omega) (by have := hs.hn; omega)
  rw [PhiH_split, Nat.add_sub_cancel_left, Finset.sum_range_succ, hRk]
  unfold MainH Lc
  rw [neg_pow (xi t c), Nat.factorial_succ]
  push_cast
  have hf : (0 : ℝ) < (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos l
  have hl1 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hS : ∑ i ∈ range l, (-1 : ℝ) ^ i * Tp (phiH (n m) (w m) (k m + l)) i *
      (xc (n m) (w m) (k m) * Rr (n m) (w m) (k m) (k m + l - i)) =
      xc (n m) (w m) (k m) * ∑ i ∈ range l, (-1 : ℝ) ^ i * Tp (phiH (n m) (w m) (k m + l)) i *
        Rr (n m) (w m) (k m) (k m + l - i) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [hS]
  generalize (∑ i ∈ range l, (-1 : ℝ) ^ i * Tp (phiH (n m) (w m) (k m + l)) i *
        Rr (n m) (w m) (k m) (k m + l - i)) = S1
  rw [pow_succ]
  field_simp
  ring

/-- Fixed Hahn offsets `l ≥ 2` (on the mixed branch when `l = 2`). -/
theorem fixedH (hξ : xi t c < 2) {l : ℕ} (hl : 2 ≤ l) :
    ∀ᶠ m in atTop, (l = 2 → ¬ zc (n m) (w m) (k m) ≤ bc (n m) (w m) (k m)) →
      0 < PhiH (n m) (w m) (k m) (k m + l) := by
  have hxi := R.xi_pos
  -- a positive eventual lower bound for `MainH`
  have hmain : ∃ cl : ℝ, 0 < cl ∧ ∀ᶠ m in atTop,
      (l = 2 → ¬ zc (n m) (w m) (k m) ≤ bc (n m) (w m) (k m)) →
        cl ≤ MainH (xi t c) l (xc (n m) (w m) (k m)) (yc (n m) (w m) (k m)) := by
    have hθ : ∀ᶠ m in atTop, 0 ≤ xc (n m) (w m) (k m) + yc (n m) (w m) (k m) / ((l : ℝ) + 1) ∧
        xc (n m) (w m) (k m) + yc (n m) (w m) (k m) / ((l : ℝ) + 1) ≤ 1 := by
      filter_upwards [R.ev_branchOK hξ] with m hb
      have hl1 : (1 : ℝ) ≤ (l : ℝ) + 1 := by have : (0 : ℝ) ≤ l := by positivity
                                             linarith
      have h1 : yc (n m) (w m) (k m) / ((l : ℝ) + 1) ≤ yc (n m) (w m) (k m) :=
        div_le_self hb.y_nonneg hl1
      have h0 : 0 ≤ yc (n m) (w m) (k m) / ((l : ℝ) + 1) := div_nonneg hb.y_nonneg (by linarith)
      constructor <;> linarith [hb.x_nonneg, hb.xy_le]
    by_cases h5 : 5 ≤ l
    · refine ⟨1 / 15, by norm_num, ?_⟩
      filter_upwards [hθ] with m hθm _
      exact MainH_ge _ (by omega) hθm.1 hθm.2 (Ep_ge_ge4 hxi.le hξ.le (by omega))
        (Ep_ge_ge4 hxi.le hξ.le (by omega))
    by_cases h3 : xi t c ≤ 1 ∧ 3 ≤ l
    · refine ⟨1 / 3, by norm_num, ?_⟩
      filter_upwards [hθ] with m hθm _
      exact MainH_ge _ (by omega) hθm.1 hθm.2 (Ep_ge_le1 hxi.le h3.1 (by omega))
        (Ep_ge_le1 hxi.le h3.1 (by omega))
    have hcase : l = 2 ∨ (l = 3 ∧ 1 < xi t c) ∨ (l = 4 ∧ 1 < xi t c) := by
      rcases le_or_gt (xi t c) 1 with hx | hx
      · left; by_contra hne; exact h3 ⟨hx, by omega⟩
      · rcases (by omega : l = 2 ∨ l = 3 ∨ l = 4) with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h, hx⟩)
        · exact Or.inr (Or.inr ⟨h, hx⟩)
    rcases hcase with hl2 | ⟨hl3, hx1⟩ | ⟨hl4, hx1⟩
    · subst hl2
      refine ⟨(1 - xi t c / 2) / 2, by linarith, ?_⟩
      filter_upwards [R.ev_theta2 hξ (show 0 < (1 - xi t c / 2) / 4 by linarith)] with m h' hc
      have h'' := h' (hc rfl)
      rw [MainH_two]
      unfold z0 at h''
      have e : xi t c ^ 2 * (1 - 1 / xi t c) = xi t c ^ 2 - xi t c := by field_simp; try ring
      have h3 := mul_le_mul_of_nonneg_left h'' (sq_nonneg (xi t c))
      have h4 : xi t c ^ 2 * ((1 - xi t c / 2) / 4) ≤ 4 * ((1 - xi t c / 2) / 4) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
      nlinarith
    · subst hl3
      have hg := gH_pos hξ
      refine ⟨2 * gH (xi t c) / 3, by positivity, ?_⟩
      filter_upwards [R.ev_theta3 hξ hx1 (show 0 < gH (xi t c) / 4 by positivity)] with m h _
      rw [MainH_three]
      unfold z0 at h
      have e : xi t c ^ 3 * (1 - 1 / xi t c) = xi t c ^ 3 - xi t c ^ 2 := by field_simp; try ring
      have h3 := mul_le_mul_of_nonneg_left h (show 0 ≤ xi t c ^ 3 by positivity)
      have h4 : xi t c ^ 3 * (gH (xi t c) / 4) ≤ 8 * (gH (xi t c) / 4) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      unfold gH at *
      nlinarith
    · subst hl4
      have hg := gH_pos hξ
      refine ⟨5 * gH (xi t c) / 6, by positivity, ?_⟩
      filter_upwards [R.ev_theta4 hξ (show 0 < gH (xi t c) / 4 by positivity)] with m h _
      rw [MainH_four]
      have e : xi t c ^ 4 * S0 t c = xi t c ^ 4 - 2 * xi t c ^ 2 * (xi t c - 1) := by
        unfold S0; field_simp; try ring
      have h3 := mul_le_mul_of_nonneg_left h (show 0 ≤ xi t c ^ 4 by positivity)
      have hx4 : xi t c ^ 4 ≤ 16 := by
        have := pow_le_pow_left₀ hxi.le hξ.le 4
        norm_num at this
        linarith
      have h4 : xi t c ^ 4 * (gH (xi t c) / 4) ≤ 16 * (gH (xi t c) / 4) :=
        mul_le_mul_of_nonneg_right hx4 (by positivity)
      have hgd : gH (xi t c) = (2 - xi t c) * (xi t c ^ 2 - 3 * xi t c + 6) / 12 := rfl
      linarith
  obtain ⟨cl, hcl, hev⟩ := hmain
  filter_upwards [hev, (R.PhiH_main_lim hξ l).eventually
    (Metric.ball_mem_nhds 0 (show 0 < cl / 2 by positivity))] with m h1 h2 hc
  have h1' := h1 hc
  rw [Real.dist_eq, sub_zero, abs_lt] at h2
  linarith

end Regime

end InfoTheory.PaperProofs.JohnsonLpTransition
