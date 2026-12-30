import InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersionSupport.Atoms
import InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersionSupport.Quantile
import InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersionSupport.Lattice

/-!
# Converse
-/

open scoped BigOperators Real
open Finset InfoTheory.Known.MarkovSource

namespace InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion

/-- Information density as a function of the transition count. -/
noncomputable def infF (p : ℝ) (n : ℕ) (f : ℝ) : ℝ :=
  Real.log 2 - ((n : ℝ) - 1) * Real.log (1 - p) + slope p * f

lemma infF_sub (p : ℝ) (n : ℕ) (f g : ℝ) : infF p n f - infF p n g = slope p * (f - g) := by
  unfold infF; ring

/-- The transition count at which `infF` equals `b`. -/
noncomputable def lev (p : ℝ) (n : ℕ) (b : ℝ) : ℝ := (b - infF p n 0) / slope p

lemma infF_sub_lev {p : ℝ} (ha : 0 < slope p) (n : ℕ) (b f : ℝ) :
    infF p n f - b = slope p * (f - lev p n b) := by
  unfold lev infF; field_simp; ring

lemma slope_anti {D d : ℝ} (hD : 0 < D) (h : D ≤ d) (hd : d < 1) : slope d ≤ slope D := by
  unfold slope
  refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_le_div_iff₀ (by linarith) hD]; nlinarith

lemma wt_ratio {D : ℝ} (h0 : 0 < D) (h1 : D < 1) {n k j : ℕ} (hj : j ≤ k) (hk : k ≤ n) :
    (wt D n j)⁻¹ = (wt D n k)⁻¹ * Real.exp (-(slope D * ((k : ℝ) - j))) := by
  have a := wt_pos h0 h1 n j
  have b := wt_pos h0 h1 n k
  have la := log_wt' h0 h1 (hj.trans hk)
  have lb := log_wt' h0 h1 hk
  rw [← Real.exp_log a, ← Real.exp_log b, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, la, lb]
  congr 1; ring

set_option maxHeartbeats 1000000 in
/-- Mass of `{ι > b}` inside one Hamming ball. -/
theorem ball_mass {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {d₀ d₁ D : ℝ} (hd0 : 0 < d₀)
    (hD0 : d₀ ≤ D) (hD1 : D ≤ d₁) (hd1 : d₁ < 1 / 2) {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : k ≤ n)
    (b : ℝ) (y : Word n) :
    ∑ x : Word n, (if b < info p n x ∧ hammingDist x y ≤ k then bsmsPmf p n x else 0) ≤
      2 * π / (d₀ ^ 2 * n) * (Real.exp (-b) * (1 / (1 - Real.exp (-slope p)))) *
        ((wt D n k)⁻¹ * (1 / (1 - Real.exp (-slope d₁)))) := by
  classical
  have ha := slope_pos hp0 hp
  have hDpos : 0 < D := by linarith
  have hDh : D < 1 / 2 := by linarith
  have hs1 : 0 < slope d₁ := slope_pos (by linarith) hd1
  have hsD : slope d₁ ≤ slope D := slope_anti hDpos hD1 (by linarith)
  have hinfo : ∀ x : Word n, info p n x = infF p n (trans x) := fun x =>
    info_eq hp0 (by linarith) (by omega) x
  let g : Fin n → Bool → ℝ := fun i b => if b = y i then 1 - D else D
  have hg : Bal d₀ g := ⟨fun i b => by simp only [g]; split_ifs <;> linarith,
    fun i => by simp only [g]; cases y i <;> simp⟩
  have hgp : ∀ x : Word n, ∏ i, g i (x i) = wt D n (hammingDist x y) := fun x => prod_bsc D x y
  let S := (range n).filter fun f : ℕ => b < infF p n f
  have h1 : ∑ x : Word n, (if b < info p n x ∧ hammingDist x y ≤ k then bsmsPmf p n x else 0) ≤
      ∑ f ∈ S, ∑ j ∈ range (k + 1), Real.exp (-infF p n f) * (wt D n j)⁻¹ *
        ∑ x : Word n, (if trans x = f ∧ hammingDist x y = j then ∏ i, g i (x i) else 0) := by
    simp_rw [mul_sum]
    have : ∀ f ∈ S, ∑ j ∈ range (k + 1), ∑ x : Word n, Real.exp (-infF p n f) * (wt D n j)⁻¹ *
        (if trans x = f ∧ hammingDist x y = j then ∏ i, g i (x i) else 0) =
        ∑ x : Word n, ∑ j ∈ range (k + 1), Real.exp (-infF p n f) * (wt D n j)⁻¹ *
        (if trans x = f ∧ hammingDist x y = j then ∏ i, g i (x i) else 0) := fun f _ => sum_comm
    rw [sum_congr rfl this, sum_comm]
    refine sum_le_sum fun x _ => ?_
    have hnn : ∀ (f j : ℕ), 0 ≤ Real.exp (-infF p n f) * (wt D n j)⁻¹ *
        (if trans x = f ∧ hammingDist x y = j then ∏ i, g i (x i) else 0) := by
      intro f j
      have := (wt_pos hDpos (by linarith : D < 1) n j).le
      have h2 := (wt_pos hDpos (by linarith : D < 1) n (hammingDist x y)).le
      rw [hgp]
      split_ifs <;> positivity
    split_ifs with hc
    · have hf : trans x ∈ S := mem_filter.2 ⟨mem_range.2 (trans_lt (by omega) x), by
        rw [← hinfo]; exact hc.1⟩
      have hj : hammingDist x y ∈ range (k + 1) := mem_range.2 (Nat.lt_succ_of_le hc.2)
      refine le_trans ?_ (single_le_sum
        (f := fun f : ℕ => ∑ j ∈ range (k + 1), Real.exp (-infF p n f) * (wt D n j)⁻¹ *
          (if trans x = f ∧ hammingDist x y = j then ∏ i, g i (x i) else 0))
        (fun f _ => sum_nonneg fun j _ => hnn f j) hf)
      refine le_trans ?_ (single_le_sum
        (f := fun j : ℕ => Real.exp (-infF p n (trans x : ℕ)) * (wt D n j)⁻¹ *
          (if trans x = trans x ∧ hammingDist x y = j then ∏ i, g i (x i) else 0))
        (fun j _ => hnn _ j) hj)
      simp only [and_self, if_true]
      rw [hgp, mul_assoc, inv_mul_cancel₀ (wt_pos hDpos (by linarith) n _).ne', mul_one, ← hinfo,
        exp_neg_info hp0 (by linarith)]
    · exact sum_nonneg fun f _ => sum_nonneg fun j _ => hnn f j
  refine h1.trans ?_
  have h2 : ∑ f ∈ S, ∑ j ∈ range (k + 1), Real.exp (-infF p n f) * (wt D n j)⁻¹ *
        ∑ x : Word n, (if trans x = f ∧ hammingDist x y = j then ∏ i, g i (x i) else 0) ≤
      ∑ f ∈ S, ∑ j ∈ range (k + 1), Real.exp (-infF p n f) * (wt D n j)⁻¹ *
        (2 * π / (d₀ ^ 2 * n)) := by
    refine sum_le_sum fun f _ => sum_le_sum fun j _ => ?_
    have := (wt_pos hDpos (by linarith : D < 1) n j).le
    exact mul_le_mul_of_nonneg_left (joint_atom_le hd0 (by linarith) hn hg y f j) (by positivity)
  refine h2.trans ?_
  have h3 : ∑ f ∈ S, ∑ j ∈ range (k + 1), Real.exp (-infF p n f) * (wt D n j)⁻¹ *
        (2 * π / (d₀ ^ 2 * n)) = 2 * π / (d₀ ^ 2 * n) * (∑ f ∈ S, Real.exp (-infF p n f)) *
          ∑ j ∈ range (k + 1), (wt D n j)⁻¹ := by
    rw [mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [h3]
  have hF : ∑ f ∈ S, Real.exp (-infF p n f) ≤ Real.exp (-b) * (1 / (1 - Real.exp (-slope p))) := by
    have := lattice_up ha S (lev p n b) (fun f hf => by
      have h := (mem_filter.1 hf).2
      have e := infF_sub_lev ha n b f
      have : 0 < slope p * ((f : ℝ) - lev p n b) := by linarith
      have := (mul_pos_iff_of_pos_left ha).1 this
      linarith)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (Real.exp_pos (-b)).le)
    rw [mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [← Real.exp_add, ← infF_sub_lev ha]; congr 1; ring
  have hwk := wt_pos hDpos (by linarith : D < 1) n k
  have hJ : ∑ j ∈ range (k + 1), (wt D n j)⁻¹ ≤
      (wt D n k)⁻¹ * (1 / (1 - Real.exp (-slope d₁))) := by
    have := lattice_down hs1 (range (k + 1)) k (fun f hf => by
      exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hf))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (inv_pos.2 hwk).le)
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hjk := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [wt_ratio hDpos (by linarith) hjk hk]
    have hjk' : (0 : ℝ) ≤ (k : ℝ) - j := sub_nonneg.2 (by exact_mod_cast hjk)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (inv_pos.2 hwk).le
    exact mul_le_mul_of_nonneg_right hsD hjk'
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hJ0 : 0 ≤ ∑ j ∈ range (k + 1), (wt D n j)⁻¹ :=
    sum_nonneg fun j _ => (inv_pos.2 (wt_pos hDpos (by linarith) n j)).le
  have hq : 0 < 1 - Real.exp (-slope p) := by
    have : Real.exp (-slope p) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  gcongr

set_option maxHeartbeats 1000000 in
/-- **Converse.** `ln M*(n,D,ε) ≥ L_n(D) - K` uniformly for `D` in a compact subset of `(0,1/2)` and
`ε` in a compact subset of `(0,1)`. -/
theorem converse {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {ε₀ : ℝ} (hε : 0 < ε₀) {d₀ d₁ : ℝ}
    (hd0 : 0 < d₀) (hd1 : d₁ < 1 / 2) :
    ∃ K : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ D, d₀ ≤ D → D ≤ d₁ → ∀ ε, ε₀ ≤ ε → ε ≤ 1 - ε₀ →
      Lexp p n D ε - K ≤ Real.log (Mstar p n D ε) := by
  classical
  obtain ⟨β, hβ, N, hN2, hN⟩ := score_quantiles hp0 hp hε (κ := 1) zero_le_one
  set C₁ := 2 * π / d₀ ^ 2 * (1 / (1 - Real.exp (-slope p))) * (1 / (1 - Real.exp (-slope d₁)))
    with hC1
  refine ⟨Real.log 2 + Real.sqrt (V p) * Zb ε₀ + β + Real.log C₁, max N 3,
    fun n hn D h1 h2 ε h3 h4 => ?_⟩
  have hd1pos : 0 < d₁ := by linarith
  have hDpos : 0 < D := by linarith
  have hq : 0 < 1 - Real.exp (-slope p) := by
    have : Real.exp (-slope p) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith [slope_pos hp0 hp]
    linarith
  have hq1 : 0 < 1 - Real.exp (-slope d₁) := by
    have : Real.exp (-slope d₁) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith [slope_pos hd1pos hd1]
    linarith
  have hC1pos : 0 < C₁ := by positivity
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set b := mu p n + sig p n * Qinv ε - β with hb
  have hq2 := (hN n ((le_max_left _ _).trans hn) ε h3 h4).2
  rw [← hb] at hq2
  have hspec := Mstar_spec (p := p) (n := n) (D := D) (ε := ε) hDpos.le (by linarith)
  generalize Mstar p n D ε = M at hspec ⊢
  obtain ⟨c, hc⟩ := hspec
  set k := ⌊(n : ℝ) * D⌋₊ with hk
  have hnD : 0 ≤ (n : ℝ) * D := by positivity
  have hkle : (k : ℝ) ≤ n * D := Nat.floor_le hnD
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n := hkle.trans (by nlinarith)
    exact_mod_cast this
  have hP0 : ∀ x : Word n, 0 ≤ bsmsPmf p n x := bsmsPmf_nonneg hp0.le (by linarith) n
  have hU : tail p n b ≤ failProb p n D c +
      ∑ m, ∑ x : Word n, (if b < info p n x ∧ hammingDist x (c m) ≤ k then bsmsPmf p n x else 0) := by
    rw [sum_comm, tail, failProb, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have hnn : ∀ m, 0 ≤ (if b < info p n x ∧ hammingDist x (c m) ≤ k then bsmsPmf p n x else 0) :=
      fun m => by split_ifs <;> simp [hP0]
    have hs := sum_nonneg fun m (_ : m ∈ univ) => hnn m
    by_cases hf : ∀ m, (n : ℝ) * D < hammingDist x (c m)
    · rw [if_pos hf]
      have : (if b < info p n x then bsmsPmf p n x else 0) ≤ bsmsPmf p n x := by
        split_ifs <;> simp [hP0]
      linarith
    · rw [if_neg hf, zero_add]
      push Not at hf
      obtain ⟨m, hm⟩ := hf
      refine le_trans ?_ (single_le_sum (fun m _ => hnn m) (mem_univ m))
      have : hammingDist x (c m) ≤ k := Nat.le_floor hm
      simp [this]
  have hball := fun m => ball_mass hp0 hp hd0 h1 h2 hd1 hn3 hkn b (c m)
  have hsum := sum_le_sum fun m (_ : m ∈ (univ : Finset (Fin M))) => hball m
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hwk := wt_pos hDpos (by linarith : D < 1) n k
  have hmain : 1 / Real.sqrt n ≤ M * (C₁ * Real.exp (-b) / (n * wt D n k)) := by
    refine le_trans ?_ (hsum.trans (le_of_eq ?_))
    · linarith
    · rw [hC1]; field_simp
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hnR
  have hMpos : (0 : ℝ) < M := by
    by_contra hcon
    have : (M : ℝ) = 0 := le_antisymm (not_lt.1 hcon) (Nat.cast_nonneg _)
    rw [this, zero_mul] at hmain
    have : 0 < 1 / Real.sqrt n := by positivity
    linarith
  have hlog := Real.log_le_log (by positivity) hmain
  rw [one_div, Real.log_inv, Real.log_sqrt hnR.le,
    Real.log_mul hMpos.ne' (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul hC1pos.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul hnR.ne' hwk.ne',
    log_wt' hDpos (by linarith) hkn] at hlog
  have hsl := (slope_pos hDpos (by linarith : D < 1 / 2)).le
  have hθ : ((k : ℝ) - n * D) * slope D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hsl
  have hcs := (abs_le.1 (centre_shift hp0 hp (by omega : 1 ≤ n) (Qinv ε))).1
  have hz := abs_Qinv_le hε h3 h4
  have hz2 : Real.sqrt (V p) * |Qinv ε| ≤ Real.sqrt (V p) * Zb ε₀ :=
    mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)
  unfold Lexp
  rw [hb] at hlog
  linarith

end InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion
