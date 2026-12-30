import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.Fano
import InfoTheory.PaperProofs.GaussianICSymmetricHKSumRate

/-!
# Gaussian Han--Kobayashi region: phase identities, time division, finite-power deficit

Theorem 5(a)--(c), upper-bound side, and the time-division lower bound of Theorem 1.
-/

noncomputable section
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open Real Set
open InfoTheory.Problems.GaussianInterferenceChannel
open InfoTheory.Known.Certificates.GaussianInterferenceChannel (cap cap_mono cap_nonneg cap_zero
  avg_cap_le region_R₁_le region_R₂_le zero_mem_region)
open scoped BigOperators

lemma l2 : 0 < log 2 := log_pos (by norm_num)

lemma log2_mul' {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log2 (x * y) = log2 x + log2 y := by
  simp only [log2]; rw [log_mul hx.ne' hy.ne', add_div]

lemma log2_div' {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log2 (x / y) = log2 x - log2 y := by
  simp only [log2]; rw [log_div hx.ne' hy.ne', sub_div]

lemma log2_le {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : log2 x ≤ log2 y := by
  simp only [log2]; exact div_le_div_of_nonneg_right (log_le_log hx h) l2.le

/-- `C(X/N) = ½ (log₂(N+X) - log₂ N)`. -/
lemma cap_div {X N : ℝ} (hN : 0 < N) (h : 0 < N + X) :
    cap (X / N) = 1 / 2 * (log2 (N + X) - log2 N) := by
  rw [cap, ← log2_div' h hN]; congr 2; field_simp

/-- `B₀(x,y) = y + x(1-y)/g`. -/
def B0 (g x y : ℝ) : ℝ := y + x * (1 - y) / g

/-- `A₀(x,y) = x + y(1-x)/j`. -/
def A0 (j x y : ℝ) : ℝ := x + y * (1 - x) / j

lemma A0_eq_B0 (j x y : ℝ) : A0 j x y = B0 j y x := rfl

lemma B0_pos {g x y : ℝ} (hg : 0 < g) (hx : 0 ≤ x) (hy : 0 < y) (hy1 : y ≤ 1) : 0 < B0 g x y := by
  have : 0 ≤ x * (1 - y) / g := div_nonneg (mul_nonneg hx (by linarith)) hg.le
  unfold B0; linarith

/-- The first full-output row of a phase. -/
lemma phase_S1 {g j c₁ u c₂ v : ℝ} (hg : 0 < g) (hj : 0 < j) (hc₁ : 0 ≤ c₁) (hu : 0 ≤ u)
    (hc₂ : 0 ≤ c₂) (hv : 0 ≤ v) :
    cap ((c₁ + u + g * c₂) / (1 + g * v)) + cap (v / (1 + j * u)) =
      cap (c₁ + u + g * (c₂ + v)) + 1 / 2 * log2 (B0 g (1 / (1 + j * u)) (1 / (1 + g * v))) := by
  have n1 : 0 < 1 + g * v := by positivity
  have n2 : 0 < 1 + j * u := by positivity
  have e : B0 g (1 / (1 + j * u)) (1 / (1 + g * v)) =
      (1 + j * u + v) / ((1 + g * v) * (1 + j * u)) := by
    unfold B0; field_simp; ring
  rw [e, cap_div n1 (by positivity), cap_div n2 (by positivity), cap,
    log2_div' (by positivity) (by positivity), log2_mul' n1 n2,
    show 1 + g * v + (c₁ + u + g * c₂) = 1 + (c₁ + u + g * (c₂ + v)) by ring]
  ring

/-- The second full-output row of a phase. -/
lemma phase_S2 {g j c₁ u c₂ v : ℝ} (hg : 0 < g) (hj : 0 < j) (hc₁ : 0 ≤ c₁) (hu : 0 ≤ u)
    (hc₂ : 0 ≤ c₂) (hv : 0 ≤ v) :
    cap (u / (1 + g * v)) + cap ((c₂ + v + j * c₁) / (1 + j * u)) =
      cap (c₂ + v + j * (c₁ + u)) + 1 / 2 * log2 (A0 j (1 / (1 + j * u)) (1 / (1 + g * v))) := by
  rw [A0_eq_B0, ← phase_S1 hj hg hc₂ hv hc₁ hu, add_comm]

/-- Phase description of a point of the region: the two full-output rows only. -/
lemma region_two_rows {a b P₁ P₂ R₁ R₂ : ℝ} (ha : 0 < a ^ 2) (hb : 0 < b ^ 2)
    (h : InGaussianHKRegion a b P₁ P₂ R₁ R₂) :
    ∃ (m : ℕ) (w p₁ p₂ x y : Fin m → ℝ), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, 0 ≤ p₁ i ∧ 0 ≤ p₂ i ∧ 1 / (1 + b ^ 2 * p₁ i) ≤ x i ∧ x i ≤ 1 ∧
        1 / (1 + a ^ 2 * p₂ i) ≤ y i ∧ y i ≤ 1) ∧
      ∑ i, w i * p₁ i ≤ P₁ ∧ ∑ i, w i * p₂ i ≤ P₂ ∧
      R₁ + R₂ ≤ ∑ i, w i * (cap (p₁ i + a ^ 2 * p₂ i) + 1 / 2 * log2 (B0 (a ^ 2) (x i) (y i))) ∧
      R₁ + R₂ ≤ ∑ i, w i * (cap (p₂ i + b ^ 2 * p₁ i) +
        1 / 2 * log2 (A0 (b ^ 2) (x i) (y i))) := by
  obtain ⟨-, -, m, w, P₁c, P₁p, P₂c, P₂p, hw, hw1, hn, hP₁, hP₂, h⟩ := h
  dsimp only at h
  obtain ⟨-, -, h3, h4, -⟩ := h
  refine ⟨m, w, fun i => P₁c i + P₁p i, fun i => P₂c i + P₂p i, fun i => 1 / (1 + b ^ 2 * P₁p i),
    fun i => 1 / (1 + a ^ 2 * P₂p i), hw, hw1, fun i => ?_, hP₁, hP₂, h3.trans_eq ?_,
    h4.trans_eq ?_⟩
  · obtain ⟨n1, n2, n3, n4⟩ := hn i
    have q1 : 0 < 1 + b ^ 2 * P₁p i := by positivity
    have q2 : 0 < 1 + a ^ 2 * P₂p i := by positivity
    refine ⟨by positivity, by positivity, one_div_le_one_div_of_le q1 ?_, ?_,
      one_div_le_one_div_of_le q2 ?_, ?_⟩
    · nlinarith [mul_nonneg hb.le n1]
    · rw [div_le_one q1]; nlinarith [mul_nonneg hb.le n2]
    · nlinarith [mul_nonneg ha.le n3]
    · rw [div_le_one q2]; nlinarith [mul_nonneg ha.le n4]
  · refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨n1, n2, n3, n4⟩ := hn i
    exact congrArg (fun z => w i * z) (phase_S1 ha hb n1 n2 n3 n4)
  · refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨n1, n2, n3, n4⟩ := hn i
    exact congrArg (fun z => w i * z) (phase_S2 ha hb n1 n2 n3 n4)

lemma sumHK_bdd (a b P₁ P₂ : ℝ) :
    BddAbove ((fun p : ℝ × ℝ => p.1 + p.2) '' {p | InGaussianHKRegion a b P₁ P₂ p.1 p.2}) :=
  ⟨cap P₁ + cap P₂, by
    rintro _ ⟨p, hp, rfl⟩; exact add_le_add (region_R₁_le hp) (region_R₂_le hp)⟩

lemma le_sumHK {a b P₁ P₂ R₁ R₂ : ℝ} (h : InGaussianHKRegion a b P₁ P₂ R₁ R₂) :
    R₁ + R₂ ≤ sumHK a b P₁ P₂ := le_csSup (sumHK_bdd a b P₁ P₂) ⟨(R₁, R₂), h, rfl⟩

lemma sumHK_le {a b P₁ P₂ K : ℝ} (h₁ : 0 ≤ P₁) (h₂ : 0 ≤ P₂)
    (h : ∀ R₁ R₂, InGaussianHKRegion a b P₁ P₂ R₁ R₂ → R₁ + R₂ ≤ K) : sumHK a b P₁ P₂ ≤ K := by
  refine csSup_le ⟨_, (0, 0), zero_mem_region a b h₁ h₂, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩; exact h _ _ hp

/-- Two-phase time division: `C(P₁+P₂) ≤ S_G`. -/
theorem tdm_le_sumHK (a b : ℝ) {P₁ P₂ : ℝ} (h₁ : 0 < P₁) (h₂ : 0 < P₂) :
    cap (P₁ + P₂) ≤ sumHK a b P₁ P₂ := by
  have T : 0 < P₁ + P₂ := by positivity
  have c := cap_nonneg T.le
  have s : P₁ / (P₁ + P₂) + P₂ / (P₁ + P₂) = 1 := by rw [← add_div, div_self T.ne']
  have k : InGaussianHKRegion a b P₁ P₂ (P₁ / (P₁ + P₂) * cap (P₁ + P₂))
      (P₂ / (P₁ + P₂) * cap (P₁ + P₂)) := by
    refine ⟨by positivity, by positivity, 2, ![P₁ / (P₁ + P₂), P₂ / (P₁ + P₂)], ![0, 0],
      ![P₁ + P₂, 0], ![0, 0], ![0, P₁ + P₂], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> positivity
    · simpa [Fin.sum_univ_two] using s
    · intro i; fin_cases i <;> simp [T.le]
    · simp [Fin.sum_univ_two]; field_simp; exact le_rfl
    · simp [Fin.sum_univ_two]; field_simp; exact le_rfl
    · have z : cap 0 = 0 := cap_zero
      unfold cap at z ⊢
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero,
        zero_add, zero_div, div_one] at z ⊢
      rw [z]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply le_of_eq; ring)
  have := le_sumHK k
  rwa [← add_mul, s, one_mul] at this

/-! ### Theorem 5(c), lower bound on the deficit -/

set_option maxHeartbeats 1000000 in
/-- Strict version of the private-factor bound: a phase whose inverse noise levels are at least
`e` loses a multiple of `e`. -/
lemma private_deficit {g x y e κ : ℝ} (g0 : 0 < g) (g1 : g < 1) (e0 : 0 < e)
    (hx : e ≤ x) (hx1 : x ≤ 1) (hy : e ≤ y) (hy1 : y ≤ 1) (hκ : 0 ≤ κ)
    (k1 : κ ≤ g - ((1 + g) ^ 2 / 4) ^ 2) (k2 : κ ≤ g * (1 - g) / 2) :
    (g * x + y - x * y) * (g * y + x - x * y) ≤ g - κ * e := by
  have e1 : e ≤ 1 := hx.trans hx1
  have x0 : 0 ≤ x := e0.le.trans hx
  have y0 : 0 ≤ y := e0.le.trans hy
  have xy0 : 0 ≤ x * y := mul_nonneg x0 y0
  have κe : κ * e ≤ κ := mul_le_of_le_one_right hκ e1
  set s := x + y with hs
  set G : ℝ → ℝ := fun t => g * s ^ 2 - (1 + g) * s * t + t ^ 2 + (1 - g) ^ 2 * t with hG
  have hF : (g * x + y - x * y) * (g * y + x - x * y) = G (x * y) := by simp only [hG, hs]; ring
  rw [hF]
  have hup : G (s ^ 2 / 4) ≤ g - κ := by
    have ee : G (s ^ 2 / 4) = (s / 2 * (1 + g) - (s / 2) ^ 2) ^ 2 := by simp only [hG]; ring
    have t0 : 0 ≤ s / 2 * (1 + g) - (s / 2) ^ 2 := by nlinarith
    have t1 : s / 2 * (1 + g) - (s / 2) ^ 2 ≤ (1 + g) ^ 2 / 4 := by
      nlinarith [sq_nonneg (s / 2 - (1 + g) / 2)]
    rw [ee]; linarith [pow_le_pow_left₀ t0 t1 2]
  have h4 : s ^ 2 / 4 - x * y = (x - y) ^ 2 / 4 := by simp only [hs]; ring
  -- chord bound on [lo, s²/4] with interpolation weight at least e
  have chord : ∀ lo L : ℝ, lo ≤ x * y → G lo ≤ L → L ≤ g →
      e * (s ^ 2 / 4 - lo) ≤ x * y - lo → G (x * y) ≤ g - κ * e := by
    intro lo L h1 h2 h3 h5
    rcases eq_or_lt_of_le (show lo ≤ s ^ 2 / 4 by linarith [sq_nonneg (x - y)]) with hD | hD
    · have : x * y = s ^ 2 / 4 := le_antisymm (by linarith [sq_nonneg (x - y)]) (by linarith)
      rw [this]; linarith
    · have hid : (s ^ 2 / 4 - lo) * G (x * y) = (s ^ 2 / 4 - x * y) * G lo +
          (x * y - lo) * G (s ^ 2 / 4) -
          (s ^ 2 / 4 - lo) * ((x * y - lo) * (s ^ 2 / 4 - x * y)) := by simp only [hG]; ring
      have p : 0 < s ^ 2 / 4 - lo := by linarith
      have q : 0 ≤ s ^ 2 / 4 - x * y := by rw [h4]; positivity
      have r1 := mul_le_mul_of_nonneg_left (h2.trans h3) q
      have r2 := mul_le_mul_of_nonneg_left hup (by linarith : 0 ≤ x * y - lo)
      have r3 := mul_nonneg p.le (mul_nonneg (by linarith : 0 ≤ x * y - lo) q)
      have r4 := mul_le_mul_of_nonneg_left h5 hκ
      have : (s ^ 2 / 4 - lo) * G (x * y) ≤ (s ^ 2 / 4 - lo) * (g - κ * e) := by linarith
      exact le_of_mul_le_mul_left this p
  rcases le_total s 1 with h1 | h1
  · have s0 : 0 ≤ s := by rw [hs]; exact add_nonneg x0 y0
    have ss : s ^ 2 ≤ s := by rw [pow_two]; exact mul_le_of_le_one_right s0 h1
    have gs : g * s ^ 2 ≤ g := mul_le_of_le_one_right g0.le (ss.trans h1)
    refine chord 0 (g * s ^ 2) xy0 (le_of_eq (by simp only [hG]; ring)) gs ?_
    -- `4xy ≥ 2 e s`
    have k1 : e * s ≤ 2 * (x * y) := by
      rw [hs, mul_add]
      rcases le_total x y with h | h
      · have a := mul_le_mul_of_nonneg_right hx y0
        have b := mul_le_mul_of_nonneg_left h e0.le
        linarith
      · have a := mul_le_mul_of_nonneg_left hy x0
        have b := mul_le_mul_of_nonneg_left h e0.le
        linarith
    have k2 := mul_le_mul_of_nonneg_left ss e0.le
    have k3 : e * (s ^ 2 / 4 - 0) = e * s ^ 2 / 4 := by ring
    rw [k3, sub_zero]
    linarith
  · have low : G (s - 1) = g - g * (1 - g) * (s - 1) := by simp only [hG]; ring
    have xy : x * y - (s - 1) = (1 - x) * (1 - y) := by simp only [hs]; ring
    have xyp : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
    have gg : 0 < g * (1 - g) := mul_pos g0 (by linarith)
    rcases le_total s (1 + e / 2) with h2 | h2
    · refine chord (s - 1) g (by linarith) (by rw [low]; linarith [mul_nonneg gg.le (sub_nonneg.2 h1)]) le_rfl ?_
      rw [xy]
      have hz : s ^ 2 / 4 - (s - 1) = (2 - s) ^ 2 / 4 := by ring
      rw [hz]
      have a1 : e / 2 ≤ 1 - x := by linarith
      have a2 : e / 2 ≤ 1 - y := by linarith
      have k1 : e * (2 - s) ≤ 4 * ((1 - x) * (1 - y)) := by
        have hh : e * (2 - s) = e * (1 - x) + e * (1 - y) := by rw [hs]; ring
        rw [hh]
        rcases le_total x y with h | h
        · have a := mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 hx1)
          have b := mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) e0.le
          linarith
        · have a := mul_le_mul_of_nonneg_right a1 (sub_nonneg.2 hy1)
          have b := mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) e0.le
          linarith
      have s2 : 0 ≤ 2 - s := by rw [hs]; linarith
      have k2 : e * ((2 - s) * (2 - s)) ≤ e * (2 - s) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right s2 (by linarith)) e0.le
      have k3 : e * ((2 - s) ^ 2 / 4) = e * ((2 - s) * (2 - s)) / 4 := by ring
      rw [k3]
      linarith
    · -- both endpoints are below `g - κ e`
      have L1 : G (s - 1) ≤ g - κ * e := by
        have a := mul_le_mul_of_nonneg_left (show e / 2 ≤ s - 1 by linarith) gg.le
        have b := mul_le_mul_of_nonneg_right k2 e0.le
        rw [low]; linarith
      have L2 : G (s ^ 2 / 4) ≤ g - κ * e := by linarith
      rcases eq_or_lt_of_le (show s - 1 ≤ s ^ 2 / 4 by nlinarith [sq_nonneg (s - 2)]) with hD | hD
      · have : x * y = s ^ 2 / 4 := le_antisymm (by linarith [sq_nonneg (x - y)]) (by linarith)
        rw [this]; exact L2
      · have hid : (s ^ 2 / 4 - (s - 1)) * G (x * y) = (s ^ 2 / 4 - x * y) * G (s - 1) +
            (x * y - (s - 1)) * G (s ^ 2 / 4) -
            (s ^ 2 / 4 - (s - 1)) * ((x * y - (s - 1)) * (s ^ 2 / 4 - x * y)) := by
          simp only [hG]; ring
        have p : 0 < s ^ 2 / 4 - (s - 1) := by linarith
        have q : 0 ≤ s ^ 2 / 4 - x * y := by rw [h4]; positivity
        have r1 := mul_le_mul_of_nonneg_left L1 q
        have r2 := mul_le_mul_of_nonneg_left L2 (by linarith : 0 ≤ x * y - (s - 1))
        have r3 := mul_nonneg p.le (mul_nonneg (by linarith : 0 ≤ x * y - (s - 1)) q)
        have : (s ^ 2 / 4 - (s - 1)) * G (x * y) ≤ (s ^ 2 / 4 - (s - 1)) * (g - κ * e) := by
          linarith
        exact le_of_mul_le_mul_left this p

/-- `U(P) = C((1+g)P) + ¼ log₂(1/g)`. -/
def Ucorner (g P : ℝ) : ℝ := cap ((1 + g) * P) + 1 / 4 * log2 (1 / g)

/-- **Theorem 5(c), explicit deficit.** -/
theorem hk_deficit {a g P : ℝ} (ha : a ^ 2 = g) (g0 : 0 < g) (g1 : g < 1)
    (hbr : 1 < g ^ 3 + 5 * g ^ 2 + 11 * g) (hP : 0 < P) :
    0 < g * min (1 / g - ((1 + g) ^ 2 / (4 * g)) ^ 2) ((1 / g - 1) / 2) /
        (4 * log 2 * (1 + 2 * g * P)) ∧
    g * min (1 / g - ((1 + g) ^ 2 / (4 * g)) ^ 2) ((1 / g - 1) / 2) /
        (4 * log 2 * (1 + 2 * g * P)) ≤ Ucorner g P - sumHK a a P P := by
  have l := l2
  set κ := min (1 / g - ((1 + g) ^ 2 / (4 * g)) ^ 2) ((1 / g - 1) / 2) with hκ
  have g2 : 0 < g ^ 2 := by positivity
  have c1 : g ^ 2 * (1 / g - ((1 + g) ^ 2 / (4 * g)) ^ 2) = g - ((1 + g) ^ 2 / 4) ^ 2 := by
    field_simp
  have c2 : g ^ 2 * ((1 / g - 1) / 2) = g * (1 - g) / 2 := by field_simp
  have pos1 : 0 < g - ((1 + g) ^ 2 / 4) ^ 2 := by
    have : 16 * (g - ((1 + g) ^ 2 / 4) ^ 2) = (1 - g) * (g ^ 3 + 5 * g ^ 2 + 11 * g - 1) := by ring
    nlinarith [mul_pos (sub_pos.2 g1) (sub_pos.2 hbr)]
  have pos2 : 0 < g * (1 - g) / 2 := by have := sub_pos.2 g1; positivity
  have κ0 : 0 < κ := by
    refine lt_min ?_ ?_
    · exact (mul_pos_iff_of_pos_left g2).1 (by rw [c1]; exact pos1)
    · exact (mul_pos_iff_of_pos_left g2).1 (by rw [c2]; exact pos2)
  have m0 : 0 < 1 + 2 * g * P := by positivity
  refine ⟨by positivity, ?_⟩
  rw [le_sub_comm]
  refine sumHK_le hP.le hP.le fun R₁ R₂ h => ?_
  obtain ⟨m, w, p₁, p₂, x, y, hw, hw1, hh, hP₁, hP₂, s1, s2⟩ :=
    region_two_rows (by rw [ha]; exact g0) (by rw [ha]; exact g0) h
  rw [ha] at s1 s2 hh
  set M := 1 + 2 * g * P with hM
  let z : Fin m → ℝ := fun i => 1 + g * (p₁ i + p₂ i)
  have z1 (i) : 1 ≤ z i := by
    obtain ⟨q1, q2, -⟩ := hh i
    have := mul_nonneg g0.le (add_nonneg q1 q2)
    simp only [z]; linarith
  -- per phase
  have ph (i) : 1 / 2 * log2 (B0 g (x i) (y i)) + 1 / 2 * log2 (A0 g (x i) (y i)) ≤
      1 / 2 * log2 (1 / g) - g * κ / (2 * log 2) * (2 / M - z i / M ^ 2) := by
    obtain ⟨q1, q2, x0, x1, y0, y1⟩ := hh i
    have zp : 0 < z i := by linarith [z1 i]
    have ex : 1 / z i ≤ x i := (one_div_le_one_div_of_le (by positivity) (by
      simp only [z]; nlinarith [mul_nonneg g0.le q2])).trans x0
    have ey : 1 / z i ≤ y i := (one_div_le_one_div_of_le (by positivity) (by
      simp only [z]; nlinarith [mul_nonneg g0.le q1])).trans y0
    have ez : 0 < 1 / z i := by positivity
    have xp := ez.trans_le ex
    have yp := ez.trans_le ey
    have F := private_deficit (κ := g ^ 2 * κ) g0 g1 ez ex x1 ey y1 (by positivity)
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) g2.le).trans_eq c1)
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) g2.le).trans_eq c2)
    have bp := B0_pos g0 xp.le yp y1
    have ap : 0 < A0 g (x i) (y i) := B0_pos g0 yp.le xp x1
    have ab : g * (B0 g (x i) (y i) * A0 g (x i) (y i)) ≤ 1 - g * κ * (1 / z i) := by
      have : g * (g * (B0 g (x i) (y i) * A0 g (x i) (y i))) ≤ g * (1 - g * κ * (1 / z i)) := by
        refine le_trans (le_of_eq ?_) (F.trans_eq (by ring))
        unfold A0 B0; field_simp; ring
      exact le_of_mul_le_mul_left this g0
    have L := log_le_sub_one_of_pos (show 0 < g * (B0 g (x i) (y i) * A0 g (x i) (y i)) by
      positivity)
    rw [log_mul g0.ne' (by positivity), log_mul bp.ne' ap.ne'] at L
    have inv : 2 / M - z i / M ^ 2 ≤ 1 / z i := by
      rw [← sub_nonneg]
      have : 1 / z i - (2 / M - z i / M ^ 2) = (M - z i) ^ 2 / (z i * M ^ 2) := by field_simp; ring
      rw [this]; positivity
    have k := mul_le_mul_of_nonneg_left inv (mul_pos g0 κ0).le
    simp only [log2, one_div g, log_inv]
    rw [← sub_nonneg]
    have : 1 / 2 * (-log g / log 2) - g * κ / (2 * log 2) * (2 / M - z i / M ^ 2) -
        (1 / 2 * (log (B0 g (x i) (y i)) / log 2) + 1 / 2 * (log (A0 g (x i) (y i)) / log 2)) =
        (-log g - g * κ * (2 / M - z i / M ^ 2) - log (B0 g (x i) (y i)) -
          log (A0 g (x i) (y i))) / (2 * log 2) := by field_simp; ring
    rw [this]
    exact div_nonneg (by linarith) (by positivity)
  -- Jensen for the output terms
  have pp (i) := (hh i).1
  have pq (i) := (hh i).2.1
  have lin (u v : Fin m → ℝ) (hu : ∑ i, w i * u i ≤ P) (hv : ∑ i, w i * v i ≤ P) :
      ∑ i, w i * (u i + g * v i) ≤ (1 + g) * P := by
    have : ∑ i, w i * (u i + g * v i) = ∑ i, w i * u i + g * ∑ i, w i * v i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; nlinarith
  have J1 := avg_cap_le (N := fun _ => 1) hw hw1 (x := fun i => p₁ i + g * p₂ i)
    (fun i => add_nonneg (pp i) (mul_nonneg g0.le (pq i))) (fun _ => le_rfl) (lin _ _ hP₁ hP₂)
  have J2 := avg_cap_le (N := fun _ => 1) hw hw1 (x := fun i => p₂ i + g * p₁ i)
    (fun i => add_nonneg (pq i) (mul_nonneg g0.le (pp i))) (fun _ => le_rfl) (lin _ _ hP₂ hP₁)
  simp only [div_one] at J1 J2
  have S := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (ph i) (hw i)
  have Zs : ∑ i, w i * z i ≤ M := by
    have : ∑ i, w i * z i = ∑ i, w i + g * (∑ i, w i * p₁ i + ∑ i, w i * p₂ i) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [z]; ring
    rw [this, hw1, hM]; nlinarith
  have R : ∑ i, w i * (1 / 2 * log2 (1 / g) - g * κ / (2 * log 2) * (2 / M - z i / M ^ 2)) =
      1 / 2 * log2 (1 / g) - g * κ / (2 * log 2) * (2 / M - (∑ i, w i * z i) / M ^ 2) := by
    have : ∑ i, w i * (1 / 2 * log2 (1 / g) - g * κ / (2 * log 2) * (2 / M - z i / M ^ 2)) =
        (∑ i, w i) * (1 / 2 * log2 (1 / g) - g * κ / (2 * log 2) * (2 / M)) +
        g * κ / (2 * log 2) / M ^ 2 * ∑ i, w i * z i := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hw1]; ring
  rw [R] at S
  have fin : 1 / M ≤ 2 / M - (∑ i, w i * z i) / M ^ 2 := by
    have : (∑ i, w i * z i) / M ^ 2 ≤ M / M ^ 2 := div_le_div_of_nonneg_right Zs (by positivity)
    have e : M / M ^ 2 = 1 / M := by field_simp
    have e2 : 2 / M = 1 / M + 1 / M := by ring
    linarith
  have fk := mul_le_mul_of_nonneg_left fin (show 0 ≤ g * κ / (2 * log 2) by positivity)
  have tot : 2 * (R₁ + R₂) ≤ ∑ i, w i * cap (p₁ i + g * p₂ i) + ∑ i, w i * cap (p₂ i + g * p₁ i) +
      ∑ i, w i * (1 / 2 * log2 (B0 g (x i) (y i)) + 1 / 2 * log2 (A0 g (x i) (y i))) := by
    refine le_trans (by linarith) (le_trans (add_le_add s1 s2) (le_of_eq ?_))
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have ed : g * κ / (4 * log 2 * M) = 1 / 2 * (g * κ / (2 * log 2) * (1 / M)) := by
    field_simp; norm_num
  rw [ed, Ucorner]
  linarith

/-! ### Theorem 5(a),(b) in terms of `sumHK` -/

/-- **Theorem 5(a).** -/
theorem hk_upper {a P₁ P₂ R₁ R₂ M : ℝ} (hg0 : 0 < a ^ 2) (hg1 : a ^ 2 < 1)
    (hM : max (1 / a ^ 2) (((1 + a ^ 2) ^ 2 / (4 * a ^ 2)) ^ 2) ≤ M)
    (h : InGaussianHKRegion a a P₁ P₂ R₁ R₂) :
    2 * (R₁ + R₂) ≤ cap (P₁ + a ^ 2 * P₂) + cap (P₂ + a ^ 2 * P₁) + 1 / 2 * log2 M := by
  have := GaussianICSymmetricHKSumRate.sum_rate_le hg0 hg1 ((le_max_left _ _).trans hM)
    ((le_max_right _ _).trans hM) h
  linarith

/-- **Theorem 5(b).** -/
theorem hk_exact {a P : ℝ} (hg0 : 0 < a ^ 2) (hg1 : a ^ 2 < 1)
    (hbr : (a ^ 2) ^ 3 + 5 * (a ^ 2) ^ 2 + 11 * a ^ 2 ≤ 1)
    (hP : (1 - (a ^ 2) ^ 3) / ((a ^ 2) ^ 3 * (1 + a ^ 2)) ≤ P) :
    sumHK a a P P = cap ((1 + a ^ 2) * P) + 1 / 2 * log2 ((1 + a ^ 2) ^ 2 / (4 * a ^ 2)) := by
  have k := GaussianICSymmetricHKSumRate.sum_rate_isGreatest hg0 hg1 hbr hP
  have e : (fun p : ℝ × ℝ => p.1 + p.2) '' {p | InGaussianHKRegion a a P P p.1 p.2} =
      {r : ℝ | ∃ R₁ R₂, InGaussianHKRegion a a P P R₁ R₂ ∧ r = R₁ + R₂} := by
    ext r; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨_, _, hp, rfl⟩
    · rintro ⟨R₁, R₂, h, rfl⟩; exact ⟨(R₁, R₂), h, rfl⟩
  rw [sumHK, e, k.csSup_eq, GaussianICSymmetricHKSumRate.sumRateK,
    show P + a ^ 2 * P = (1 + a ^ 2) * P by ring]
  ring

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end
