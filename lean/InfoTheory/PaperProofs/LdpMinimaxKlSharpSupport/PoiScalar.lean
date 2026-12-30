import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CountMoments

/-!
# Nonasymptotic scalar risk of the pilot rule in the Poisson window
-/

open scoped BigOperators ENNReal NNReal
open Set Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

/-- Parameters of the weak-privacy window: false-report rate `b`, slope `d`, `n` samples. -/
structure Window (Lam b d : ℝ) (n : ℕ) : Prop where
  b0 : 0 ≤ b
  d0 : 1 / 2 ≤ d
  d1 : d ≤ 1
  nb : n * b ≤ Lam
  nd : n * (1 - d) ≤ Lam

section
variable {Lam b d p : ℝ} {n : ℕ}

lemma Window.Lam0 (W : Window Lam b d n) : 0 ≤ Lam := (mul_nonneg (Nat.cast_nonneg _) W.b0).trans W.nb

lemma Window.var_le (W : Window Lam b d n) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    n * ((b + d * p) * (1 - (b + d * p))) / d ^ 2 ≤ n * p * (1 - p) + 6 * Lam := by
  have hd : 0 < d := by linarith [W.d0]
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hb := W.b0
  have hdp : 0 ≤ d * p := mul_nonneg hd.le h0
  have e1 : (b + d * p) * (1 - (b + d * p)) ≤ b + d * p * (1 - d * p) := by nlinarith [mul_nonneg hb hdp]
  rw [div_le_iff₀ (by positivity)]
  have e2 := mul_le_mul_of_nonneg_left e1 hn
  have hL := W.Lam0
  have h3 : n * (1 - d) * p ≤ Lam := (mul_le_of_le_one_right (mul_nonneg hn (sub_nonneg.mpr W.d1)) h1).trans W.nd
  have hd2 : 1 / 4 ≤ d ^ 2 := by nlinarith [W.d0]
  have e3 : n * (d * p * (1 - d * p)) ≤ (n * p * (1 - p) + 2 * Lam) * d ^ 2 := by
    -- `d p (1 - d p) = d² p (1 - p) + d (1 - d) p`
    have e4 : n * (d * p * (1 - d * p)) = n * p * (1 - p) * d ^ 2 + d * (n * (1 - d) * p) := by ring
    rw [e4]
    have h5 : d * (n * (1 - d) * p) ≤ d * Lam := mul_le_mul_of_nonneg_left h3 hd.le
    have h6 : d * Lam ≤ 2 * Lam * d ^ 2 := by nlinarith [mul_nonneg hL hd.le, W.d0]
    linarith
  have e5 : Lam ≤ 4 * Lam * d ^ 2 := by nlinarith
  nlinarith [W.nb]

lemma Window.rate_le (W : Window Lam b d n) (h0 : 0 ≤ p) : n * (b + d * p) ≤ Lam + n * p := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have := mul_le_mul_of_nonneg_right W.d1 (mul_nonneg hn h0)
  nlinarith [W.nb]

/-- Second moment of the unbiased estimate. -/
lemma Window.sq (W : Window Lam b d n) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    binE n (b + d * p) (fun c => ((c - n * b) / d - n * p) ^ 2) ≤ n * p * (1 - p) + 6 * Lam := by
  have hd : 0 < d := by linarith [W.d0]
  have e : (fun c : ℕ => (((c:ℝ) - n * b) / d - n * p) ^ 2) = fun c : ℕ => 0 + 1 / d ^ 2 * ((c:ℝ) - n * (b + d * p)) ^ 2 := by
    funext c; field_simp; ring
  rw [e, binE_poly2, zero_add, one_div_mul_eq_div]
  exact W.var_le h0 h1

lemma Window.four (W : Window Lam b d n) (h0 : 0 ≤ p) (hq : b + d * p ≤ 1) :
    binE n (b + d * p) (fun c => ((c - n * b) / d - n * p) ^ 4) ≤ 48 * (1 + Lam + n * p) ^ 2 := by
  have hd : 0 < d := by linarith [W.d0]
  have hq0 : 0 ≤ b + d * p := add_nonneg W.b0 (mul_nonneg hd.le h0)
  have e : (fun c : ℕ => (((c:ℝ) - n * b) / d - n * p) ^ 4) = fun c : ℕ => 1 / d ^ 4 * ((c:ℝ) - n * (b + d * p)) ^ 4 := by
    funext c; field_simp; ring
  rw [e, binE_const_mul]
  have h2 := binE_four_le (n := n) hq0 hq
  have h3 : 1 / d ^ 4 ≤ 16 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1/2:ℝ) ^ 4 ≤ d ^ 4 := pow_le_pow_left₀ (by norm_num) W.d0 4
    nlinarith
  have h4 : (0:ℝ) ≤ n * (b + d * p) := mul_nonneg (Nat.cast_nonneg _) hq0
  have h5 : (1 + n * (b + d * p)) ^ 2 ≤ (1 + Lam + n * p) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [W.rate_le h0]) 2
  have h6 : 0 ≤ binE n (b + d * p) (fun c => ((c:ℝ) - n * (b + d * p)) ^ 4) := binE_nonneg hq0 hq fun c => by positivity
  calc _ ≤ 16 * (3 * (1 + n * (b + d * p)) ^ 2) := mul_le_mul h3 h2 h6 (by norm_num)
    _ ≤ _ := by linarith

/-- Constant of the unselected branch. -/
def C1 (Lam : ℝ) : ℝ := 3 * Lam + (1 + 6 * Lam) + 1584 * (2 + Lam) ^ 2

lemma Window.mle_large (W : Window Lam b d n) (h0 : 0 ≤ p) (h1 : p ≤ 1) (hq : b + d * p ≤ 1) (hh : 2 ≤ n * p) :
    binE n (b + d * p) (fun c => phi (n * p) (max 1 ((c - n * b) / d))) ≤ (1 - p) / 2 + C1 Lam / Real.sqrt (n * p) := by
  have hd : 0 < d := by linarith [W.d0]
  have hL := W.Lam0
  have hq0 : 0 ≤ b + d * p := add_nonneg W.b0 (mul_nonneg hd.le h0)
  set h : ℝ := n * p with hdef
  have hh0 : 0 < h := by linarith
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh0
  have hs1 : 1 ≤ Real.sqrt h := Real.one_le_sqrt.mpr (by linarith)
  have hss : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh0.le
  have hsh : Real.sqrt h ≤ h := by nlinarith
  let α : ℝ := 1 / (2 * h) + 1 / (h * Real.sqrt h)
  let β : ℝ := 33 / (h ^ 2 * Real.sqrt h)
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  have h2 : binE n (b + d * p) (fun c => phi h (max 1 ((c - n * b) / d))) ≤
      α * binE n (b + d * p) (fun c => ((c - n * b) / d - h) ^ 2) + β * binE n (b + d * p) (fun c => ((c - n * b) / d - h) ^ 4) := by
    rw [← binE_const_mul, ← binE_const_mul, ← binE_add]
    refine binE_mono hq0 hq fun c => (phi_mle_le hh _).trans (le_of_eq ?_)
    simp only [α, β]; ring
  have h3 := mul_le_mul_of_nonneg_left (W.sq h0 h1) hα
  have h4 := mul_le_mul_of_nonneg_left (W.four h0 hq) hβ
  rw [← hdef] at h3 h4
  refine h2.trans ((add_le_add h3 h4).trans ?_)
  have e1 : α * (h * (1 - p) + 6 * Lam) = (1 - p) / 2 + 3 * Lam / h + (1 - p) / Real.sqrt h + 6 * Lam / (h * Real.sqrt h) := by
    simp only [α]; field_simp; ring
  have e2 : 3 * Lam / h ≤ 3 * Lam / Real.sqrt h := div_le_div_of_nonneg_left (by linarith) hs hsh
  have e3 : (1 - p) / Real.sqrt h ≤ 1 / Real.sqrt h := by gcongr; linarith
  have e4 : 6 * Lam / (h * Real.sqrt h) ≤ 6 * Lam / Real.sqrt h :=
    div_le_div_of_nonneg_left (by linarith) hs (by nlinarith)
  have e5 : β * (48 * (1 + Lam + h) ^ 2) ≤ 1584 * (2 + Lam) ^ 2 / Real.sqrt h := by
    have h5 : (1 + Lam + h) ^ 2 ≤ ((2 + Lam) * h) ^ 2 := pow_le_pow_left₀ (by linarith) (by nlinarith) 2
    calc β * (48 * (1 + Lam + h) ^ 2) ≤ β * (48 * ((2 + Lam) * h) ^ 2) := by gcongr
      _ = _ := by simp only [β]; field_simp; ring
  have e6 : C1 Lam / Real.sqrt h = 3 * Lam / Real.sqrt h + 1 / Real.sqrt h + 6 * Lam / Real.sqrt h +
      1584 * (2 + Lam) ^ 2 / Real.sqrt h := by unfold C1; ring
  rw [e1, e6]; linarith

lemma Window.mle_small (W : Window Lam b d n) (h0 : 0 ≤ p) (h1 : p ≤ 1) (hq : b + d * p ≤ 1) :
    binE n (b + d * p) (fun c => phi (n * p) (max 1 ((c - n * b) / d))) ≤ n * p + 6 * Lam + 1 := by
  have hd : 0 < d := by linarith [W.d0]
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hq0 : 0 ≤ b + d * p := add_nonneg W.b0 (mul_nonneg hd.le h0)
  have h2 := binE_mono (n := n) hq0 hq fun c => phi_mle_crude (h := n * p) (mul_nonneg hn h0) ((c - n * b) / d)
  rw [binE_add, binE_one] at h2
  have h3 := W.sq h0 h1
  have h4 : n * p * (1 - p) ≤ n * p := mul_le_of_le_one_right (mul_nonneg hn h0) (by linarith)
  linarith

/-- Two-stage scalar risk of the pilot rule. -/
noncomputable def pilotRule (K t : ℕ) (b d T : ℝ) (g : ℕ → ℝ) (a c : ℕ) : ℝ :=
  if (a - t * b) / d * K ≤ T then g c else max 1 ((c - (K * t : ℕ) * b) / d)

lemma pilot_four {K t : ℕ} (hK : 1 ≤ K) (W : Window Lam b d (K * t)) (h0 : 0 ≤ p) (hq : b + d * p ≤ 1) :
    binE t (b + d * p) (fun a => ((a - t * b) / d * K - (K * t : ℕ) * p) ^ 4) ≤ 48 * K ^ 4 * (1 + Lam + (K * t : ℕ) * p) ^ 2 := by
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have ht : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have hle : (t:ℝ) ≤ (K * t : ℕ) := by push_cast; nlinarith
  have W' : Window Lam b d t := ⟨W.b0, W.d0, W.d1, (mul_le_mul_of_nonneg_right hle W.b0).trans W.nb,
    (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr W.d1)).trans W.nd⟩
  have e : (fun a : ℕ => (((a:ℝ) - t * b) / d * K - (K * t : ℕ) * p) ^ 4) = fun a : ℕ => (K:ℝ) ^ 4 * (((a:ℝ) - t * b) / d - t * p) ^ 4 := by
    funext a; push_cast; ring
  rw [e, binE_const_mul]
  have h2 := W'.four h0 hq
  have h3 : (1 + Lam + t * p) ^ 2 ≤ (1 + Lam + (K * t : ℕ) * p) ^ 2 := by
    refine pow_le_pow_left₀ (by have := W.Lam0; have := mul_nonneg ht h0; linarith) ?_ 2
    have := mul_le_mul_of_nonneg_right hle h0; linarith
  calc _ ≤ (K:ℝ) ^ 4 * (48 * (1 + Lam + t * p) ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (K:ℝ) ^ 4 * (48 * (1 + Lam + (K * t : ℕ) * p) ^ 2) := by gcongr
    _ = _ := by ring

/-- Error constant of the pilot rule. -/
noncomputable def C2 (K : ℕ) (Lam ζ : ℝ) : ℝ :=
  2 * C1 Lam + 768 * K ^ 4 * (2 + Lam) ^ 2 * (2 + 6 * Lam) + 768 * K ^ 4 * (2 + Lam) ^ 2 * (2 / Real.sqrt ζ + 1)

/-- **Scalar pilot-rule risk bound**, uniform over the full parameter range. -/
theorem pilot_scalar {K t : ℕ} (hK : 1 ≤ K) (W : Window Lam b d (K * t)) {ζ T V : ℝ} (hζ : 0 < ζ) (hT : 4 ≤ T)
    {g : ℕ → ℝ} (hg : ∀ c, ζ ≤ g c ∧ g c ≤ 2 * T) (hV : 1 / 2 ≤ V) (h0 : 0 ≤ p) (h1 : p ≤ 1) (hq : b + d * p ≤ 1)
    (hgV : (K * t : ℕ) * p ≤ 2 * T → binE (K * t) (b + d * p) (fun c => phi ((K * t : ℕ) * p) (g c)) ≤ V) :
    ((K * t : ℕ) * p ≤ 2 * T → binE t (b + d * p) (fun a => binE (K * t) (b + d * p) fun c =>
        phi ((K * t : ℕ) * p) (pilotRule K t b d T g a c)) ≤ V + C2 K Lam ζ / Real.sqrt T) ∧
    (2 * T < (K * t : ℕ) * p → binE t (b + d * p) (fun a => binE (K * t) (b + d * p) fun c =>
        phi ((K * t : ℕ) * p) (pilotRule K t b d T g a c)) ≤ (1 - p) / 2 + C2 K Lam ζ / Real.sqrt T) := by
  have hd : 0 < d := by linarith [W.d0]
  have hL := W.Lam0
  have hq0 : 0 ≤ b + d * p := add_nonneg W.b0 (mul_nonneg hd.le h0)
  have hn : (0:ℝ) ≤ (K * t : ℕ) := Nat.cast_nonneg _
  set n : ℕ := K * t with hndef
  set h : ℝ := n * p with hdef
  have hh0 : 0 ≤ h := mul_nonneg hn h0
  set X := binE n (b + d * p) (fun c => phi h (g c)) with hX
  set Y := binE n (b + d * p) (fun c => phi h (max 1 ((c - n * b) / d))) with hY
  set Zh : ℕ → ℝ := fun a => (a - t * b) / d * K with hZh
  have hX0 : 0 ≤ X := binE_nonneg hq0 hq fun c => phi_nonneg hh0 (hζ.trans_le (hg c).1)
  have hY0 : 0 ≤ Y := binE_nonneg hq0 hq fun c => phi_nonneg hh0 (lt_max_of_lt_left one_pos)
  have hin : ∀ a : ℕ, binE n (b + d * p) (fun c => phi h (pilotRule K t b d T g a c)) = if Zh a ≤ T then X else Y := by
    intro a
    simp only [pilotRule, hZh]
    split_ifs <;> rfl
  simp only [hin]
  have hfour : binE t (b + d * p) (fun a => (Zh a - h) ^ 4) ≤ 48 * K ^ 4 * (1 + Lam + h) ^ 2 := pilot_four hK W h0 hq
  have hT0 : 0 < T := by linarith
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hsT1 : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr (by linarith)
  have hsTT : Real.sqrt T ≤ T := by nlinarith [Real.mul_self_sqrt hT0.le]
  have hC1 : 0 ≤ C1 Lam := by unfold C1; positivity
  have hK4 : (0:ℝ) ≤ K ^ 4 := by positivity
  have hA : 0 ≤ 768 * (K:ℝ) ^ 4 * (2 + Lam) ^ 2 * (2 + 6 * Lam) := by positivity
  have hB : 0 ≤ 768 * (K:ℝ) ^ 4 * (2 + Lam) ^ 2 * (2 / Real.sqrt ζ + 1) := by positivity
  constructor
  · intro hh
    have hXV := hgV hh
    rcases le_or_gt (T / 2) h with h2 | h2
    · have hYV : Y ≤ V + C2 K Lam ζ / Real.sqrt T := by
        have h3 := W.mle_large h0 h1 hq (by linarith : 2 ≤ h)
        rw [← hdef] at h3
        refine h3.trans (add_le_add (by linarith) ?_)
        have h4 : Real.sqrt T ≤ 2 * Real.sqrt h := by
          rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hh0]; linarith
        have hsh : 0 < Real.sqrt h := by linarith
        calc C1 Lam / Real.sqrt h ≤ 2 * C1 Lam / Real.sqrt T := by
              rw [div_le_div_iff₀ hsh hsT]; nlinarith
          _ ≤ _ := by gcongr; unfold C2; linarith
      have hXV' : X ≤ V + C2 K Lam ζ / Real.sqrt T := by
        have : 0 ≤ C2 K Lam ζ / Real.sqrt T := div_nonneg (by unfold C2; linarith) hsT.le
        linarith
      calc _ ≤ binE t (b + d * p) (fun _ => V + C2 K Lam ζ / Real.sqrt T) :=
            binE_mono hq0 hq fun a => by split_ifs <;> assumption
        _ = _ := binE_one _ _ _
    · have hY1 : Y ≤ (2 + 6 * Lam) * T := by
        have h3 := W.mle_small h0 h1 hq
        rw [← hdef] at h3
        refine h3.trans ?_; nlinarith
      have hpt : ∀ a, (if Zh a ≤ T then X else Y) ≤ V + (16 * ((2 + 6 * Lam) * T) / T ^ 4) * (Zh a - h) ^ 4 := by
        intro a
        have hc : 0 ≤ (16 * ((2 + 6 * Lam) * T) / T ^ 4) * (Zh a - h) ^ 4 := by positivity
        split_ifs with h3
        · linarith
        · push Not at h3
          have h5 : (T / 2) ^ 4 ≤ (Zh a - h) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
          have h6 : (2 + 6 * Lam) * T ≤ (16 * ((2 + 6 * Lam) * T) / T ^ 4) * (Zh a - h) ^ 4 := by
            calc _ = (16 * ((2 + 6 * Lam) * T) / T ^ 4) * (T / 2) ^ 4 := by field_simp; norm_num
              _ ≤ _ := by gcongr
          linarith
      refine (binE_mono hq0 hq hpt).trans ?_
      rw [binE_add, binE_one, binE_const_mul]
      refine add_le_add le_rfl ?_
      calc _ ≤ (16 * ((2 + 6 * Lam) * T) / T ^ 4) * (48 * K ^ 4 * ((2 + Lam) * T) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (hfour.trans ?_) (by positivity)
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by nlinarith) 2) (by positivity)
        _ = 768 * K ^ 4 * (2 + Lam) ^ 2 * (2 + 6 * Lam) / T := by field_simp; ring
        _ ≤ 768 * K ^ 4 * (2 + Lam) ^ 2 * (2 + 6 * Lam) / Real.sqrt T := div_le_div_of_nonneg_left hA hsT hsTT
        _ ≤ _ := by gcongr; unfold C2; linarith
  · intro hh
    have hhT : T ≤ h := by linarith
    have hhp : 0 < h := by linarith
    have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hhp
    have hshT : Real.sqrt T ≤ Real.sqrt h := Real.sqrt_le_sqrt hhT
    have hss : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh0
    have hY1 : Y ≤ (1 - p) / 2 + C1 Lam / Real.sqrt T := by
      have h3 := W.mle_large h0 h1 hq (by linarith : 2 ≤ h)
      rw [← hdef] at h3
      exact h3.trans (add_le_add le_rfl (div_le_div_of_nonneg_left hC1 hsT hshT))
    set D : ℝ := (2 / Real.sqrt ζ + 1) * (h * Real.sqrt h)
    have hD : 0 ≤ D := by positivity
    have hX1 : X ≤ D := by
      calc X ≤ binE n (b + d * p) (fun _ => D) := binE_mono hq0 hq fun c =>
            (phi_le_crude hζ hh0 (hg c).1 ((hg c).2.trans hh.le)).trans (crude_self_le hζ (by linarith))
        _ = D := binE_one _ _ _
    have hpt : ∀ a, (if Zh a ≤ T then X else Y) ≤ ((1 - p) / 2 + C1 Lam / Real.sqrt T) + (16 * D / h ^ 4) * (Zh a - h) ^ 4 := by
      intro a
      have hc : 0 ≤ (16 * D / h ^ 4) * (Zh a - h) ^ 4 := by positivity
      split_ifs with h3
      · have h5 : (h / 2) ^ 4 ≤ (Zh a - h) ^ 4 := by
          have : (Zh a - h) ^ 4 = (h - Zh a) ^ 4 := by ring
          rw [this]; exact pow_le_pow_left₀ (by linarith) (by linarith) 4
        have h6 : D ≤ (16 * D / h ^ 4) * (Zh a - h) ^ 4 := by
          calc _ = (16 * D / h ^ 4) * (h / 2) ^ 4 := by field_simp; norm_num
            _ ≤ _ := by gcongr
        have h7 : 0 ≤ (1 - p) / 2 + C1 Lam / Real.sqrt T := by have := div_nonneg hC1 hsT.le; linarith
        linarith
      · linarith
    refine (binE_mono hq0 hq hpt).trans ?_
    rw [binE_add, binE_one, binE_const_mul, add_assoc]
    refine add_le_add le_rfl ?_
    have h8 : (16 * D / h ^ 4) * binE t (b + d * p) (fun a => (Zh a - h) ^ 4) ≤
        768 * K ^ 4 * (2 + Lam) ^ 2 * (2 / Real.sqrt ζ + 1) / Real.sqrt T := by
      calc _ ≤ (16 * D / h ^ 4) * (48 * K ^ 4 * ((2 + Lam) * h) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (hfour.trans ?_) (by positivity)
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by nlinarith) 2) (by positivity)
        _ = 768 * K ^ 4 * (2 + Lam) ^ 2 * (2 / Real.sqrt ζ + 1) / Real.sqrt h := by
            rw [eq_div_iff hsh.ne']
            simp only [D]
            have : 16 * ((2 / Real.sqrt ζ + 1) * (h * Real.sqrt h)) / h ^ 4 * (48 * K ^ 4 * ((2 + Lam) * h) ^ 2) * Real.sqrt h =
                768 * K ^ 4 * (2 + Lam) ^ 2 * (2 / Real.sqrt ζ + 1) * ((Real.sqrt h * Real.sqrt h) * h ^ 3 / h ^ 4) := by ring
            rw [this, hss]
            have : h * h ^ 3 / h ^ 4 = 1 := by field_simp
            rw [this, mul_one]
        _ ≤ _ := div_le_div_of_nonneg_left hB hsT hshT
    have e : C2 K Lam ζ / Real.sqrt T = 2 * C1 Lam / Real.sqrt T + 768 * K ^ 4 * (2 + Lam) ^ 2 * (2 + 6 * Lam) / Real.sqrt T +
        768 * K ^ 4 * (2 + Lam) ^ 2 * (2 / Real.sqrt ζ + 1) / Real.sqrt T := by unfold C2; ring
    have e1 : 2 * C1 Lam / Real.sqrt T = C1 Lam / Real.sqrt T + C1 Lam / Real.sqrt T := by ring
    have e2 := div_nonneg hC1 hsT.le
    have e3 := div_nonneg hA hsT.le
    rw [e, e1]; linarith

end

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
