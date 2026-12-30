import InfoTheory.PaperProofs.KornerMartonModuloSumSupport.AhLower

/-!
# The subgroup dichotomy

If the useful part of the excess were much smaller than the largest Hellinger distance `η` between
two rows of a kernel, the shifts that neither encoder notices would form a proper subgroup `S`, all
other shifts would be almost perfectly visible at both encoders, and a character trivial on `S`
would be decodable from `U` and from `V`, making `I(U;V)` large. Hence the useful part is at least
a constant times `η`.
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.KornerMartonModuloSum

variable {G U V : Type*} [Fintype G] [Fintype U] [Fintype V] [AddCommGroup G]

/-- Every proper subgroup is annihilated by a sign character whose values at `X` and at `Y` have
covariance at least `κ` in absolute value. -/
def SepChar (p : ProbDist (G × G)) (κ : ℝ) : Prop :=
  ∀ S : AddSubgroup G, S ≠ ⊤ → ∃ χ : G → ℝ, (∀ x, χ x = 1 ∨ χ x = -1) ∧
    (∀ x y, χ (x + y) = χ x * χ y) ∧ (∀ s ∈ S, χ s = 1) ∧
    κ ≤ |∑ t, p.pmf t * (χ t.1 * χ t.2) -
      (∑ t, p.pmf t * χ t.1) * ∑ t, p.pmf t * χ t.2|

omit [AddCommGroup G] in
lemma sum_fst_mul (p : ProbDist (G × G)) (φ : G → ℝ) :
    ∑ x, p.fst.pmf x * φ x = ∑ t, p.pmf t * φ t.1 := by
  rw [fst_eq_map, map_expect]

omit [AddCommGroup G] in
lemma sum_snd_mul (p : ProbDist (G × G)) (φ : G → ℝ) :
    ∑ x, p.snd.pmf x * φ x = ∑ t, p.pmf t * φ t.2 := by
  rw [snd_eq_map, map_expect]

omit [AddCommGroup G] in
/-- Replacing `χ(X), χ(Y)` by approximations moves the covariance by at most four times the
error. -/
lemma cov_perturb (p : ProbDist (G × G)) (χ a b : G → ℝ) {e : ℝ}
    (hχ : ∀ x, χ x = 1 ∨ χ x = -1) (hb1 : ∀ x, |b x| ≤ 1)
    (ha : ∑ t, p.pmf t * |a t.1 - χ t.1| ≤ e) (hb : ∑ t, p.pmf t * |b t.2 - χ t.2| ≤ e) :
    |∑ t, p.pmf t * (χ t.1 * χ t.2) - (∑ t, p.pmf t * χ t.1) * ∑ t, p.pmf t * χ t.2| - 4 * e ≤
      |∑ t, p.pmf t * (a t.1 * b t.2) - (∑ t, p.pmf t * a t.1) * ∑ t, p.pmf t * b t.2| := by
  have hχ1 : ∀ x, |χ x| ≤ 1 := fun x => by rcases hχ x with h | h <;> simp [h]
  have hE : ∀ φ : G × G → ℝ, |∑ t, p.pmf t * φ t| ≤ ∑ t, p.pmf t * |φ t| := fun φ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ => by
      rw [abs_mul, abs_of_nonneg (p.nonneg t)]))
  have hE1 : ∀ φ : G × G → ℝ, (∀ t, |φ t| ≤ 1) → |∑ t, p.pmf t * φ t| ≤ 1 := fun φ h =>
    (hE φ).trans ((Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (h t) (p.nonneg t)).trans (by simp [p.sum_one]))
  have h1 : |∑ t, p.pmf t * (χ t.1 * χ t.2) - ∑ t, p.pmf t * (a t.1 * b t.2)| ≤ 2 * e := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (hE _).trans ?_
    calc _ ≤ ∑ t, (p.pmf t * |a t.1 - χ t.1| + p.pmf t * |b t.2 - χ t.2|) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (p.nonneg t)
          have : χ t.1 * χ t.2 - a t.1 * b t.2
              = -(a t.1 - χ t.1) * b t.2 + χ t.1 * -(b t.2 - χ t.2) := by ring
          rw [this]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_neg, abs_neg]
          nlinarith [hb1 t.2, hχ1 t.1, abs_nonneg (a t.1 - χ t.1), abs_nonneg (b t.2 - χ t.2)]
      _ ≤ 2 * e := by rw [Finset.sum_add_distrib]; linarith
  have h2 : |∑ t, p.pmf t * a t.1 - ∑ t, p.pmf t * χ t.1| ≤ e := by
    rw [← Finset.sum_sub_distrib]; simp_rw [← mul_sub]; exact (hE _).trans ha
  have h3 : |∑ t, p.pmf t * b t.2 - ∑ t, p.pmf t * χ t.2| ≤ e := by
    rw [← Finset.sum_sub_distrib]; simp_rw [← mul_sub]; exact (hE _).trans hb
  have hA := hE1 (fun t => χ t.1) fun t => hχ1 t.1
  have hB := hE1 (fun t => b t.2) fun t => hb1 t.2
  set A := ∑ t, p.pmf t * χ t.1
  set A' := ∑ t, p.pmf t * a t.1
  set B := ∑ t, p.pmf t * χ t.2
  set B' := ∑ t, p.pmf t * b t.2
  set C := ∑ t, p.pmf t * (χ t.1 * χ t.2)
  set C' := ∑ t, p.pmf t * (a t.1 * b t.2)
  have h4 : |A * B - A' * B'| ≤ 2 * e := by
    have : A * B - A' * B' = A * -(B' - B) + -(A' - A) * B' := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_neg]
    nlinarith [abs_nonneg (B' - B), abs_nonneg (A' - A)]
  have h5 : C - A * B = (C' - A' * B') + ((C - C') - (A * B - A' * B')) := by ring
  have h6 : |C - A * B| ≤ |C' - A' * B'| + (|C - C'| + |A * B - A' * B'|) := by
    rw [h5]; exact (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
  linarith

lemma abs_expect_le_one {W : Type*} [Fintype W] (K : ProbDist W) (φ : W → ℝ)
    (hφ : ∀ u, |φ u| ≤ 1) : |∑ u, K.pmf u * φ u| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ u, K.pmf u := Finset.sum_le_sum fun u _ => by
        rw [abs_mul, abs_of_nonneg (K.nonneg u)]
        exact mul_le_of_le_one_right (K.nonneg u) (hφ u)
    _ = 1 := K.sum_one

set_option maxHeartbeats 1000000 in
/-- **The useful part of the excess controls the largest row distance.** -/
theorem useful_lower (h2 : ∀ x : G, x + x = 0) (p : ProbDist (G × G)) {l κ η : ℝ} (hl : 0 < l)
    (hp : ∀ t, l ≤ p.pmf t) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hsep : SepChar p κ)
    (L : G → ProbDist U) (M : G → ProbDist V) (hη : 0 < η)
    (hatt : (∃ x s, hell (L x).pmf (L (x + s)).pmf = η) ∨
      ∃ x s, hell (M x).pmf (M (x + s)).pmf = η) :
    l * κ ^ 2 / (2 ^ 15 * (Fintype.card G : ℝ) ^ 2) * η ≤
      Real.log 2 * (condMutualInfo (lawA p L M) + condMutualInfo (lawA (pswap p) M L)
        + mutualInfo (lawUV p L M)) := by
  classical
  by_contra hcon
  push Not at hcon
  set N : ℝ := (Fintype.card G : ℝ) with hN
  have hN1 : 1 ≤ N := by
    rw [hN]; exact_mod_cast Fintype.card_pos_iff.2 ⟨(0 : G)⟩
  set β : ℝ := κ / (32 * N) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 32 := by
    rw [hβ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set c : ℝ := l * κ ^ 2 / (2 ^ 15 * N ^ 2) with hc
  have hc0 : 0 < c := by positivity
  have hcβ : 32 * c = l * β ^ 2 := by rw [hc, hβ]; field_simp; norm_num
  have hl2 := log_two_pos
  set I1 := Real.log 2 * condMutualInfo (lawA p L M)
  set I2 := Real.log 2 * condMutualInfo (lawA (pswap p) M L)
  set I3 := Real.log 2 * mutualInfo (lawUV p L M)
  have hI1 : 0 ≤ I1 := mul_nonneg hl2.le (condMutualInfo_nonneg _)
  have hI2 : 0 ≤ I2 := mul_nonneg hl2.le (condMutualInfo_nonneg _)
  have hI3 : 0 ≤ I3 := mul_nonneg hl2.le (mutualInfo_nonneg _)
  have hsum : I1 + I2 + I3 < c * η := by
    have : I1 + I2 + I3 = Real.log 2 * (condMutualInfo (lawA p L M) +
      condMutualInfo (lawA (pswap p) M L) + mutualInfo (lawUV p L M)) := by
        simp only [I1, I2, I3]; ring
    rw [this]; exact hcon
  have hpU : ∀ x s, hell (L x).pmf (L (x + s)).pmf = 2 - 2 * bhat (L x).pmf (L (x + s)).pmf :=
    fun x s => hell_eq _ _ (L _).nonneg (L _).nonneg (L _).sum_one (L _).sum_one
  have hpV : ∀ x s, hell (M x).pmf (M (x + s)).pmf = 2 - 2 * bhat (M x).pmf (M (x + s)).pmf :=
    fun x s => hell_eq _ _ (M _).nonneg (M _).nonneg (M _).sum_one (M _).sum_one
  have hη2 : η ≤ 2 := by
    rcases hatt with ⟨x, s, h⟩ | ⟨x, s, h⟩
    · rw [← h, hpU]; linarith [bhat_nonneg (L x).pmf (L (x + s)).pmf]
    · rw [← h, hpV]; linarith [bhat_nonneg (M x).pmf (M (x + s)).pmf]
  have F1 : ∀ x s y, l / 4 * hell (L x).pmf (L (x + s)).pmf *
      bhat (M y).pmf (M (y + s)).pmf ^ 2 ≤ I1 := fun x s y => cmi_lower h2 p hl.le hp L M x s y
  have F2 : ∀ x s y, l / 4 * hell (M x).pmf (M (x + s)).pmf *
      bhat (L y).pmf (L (y + s)).pmf ^ 2 ≤ I2 := fun x s y =>
    cmi_lower h2 (pswap p) hl.le (fun t => hp _) M L x s y
  have hcη : c * η ≤ 2 * c := by nlinarith
  -- visible at one encoder implies almost perfectly visible at the other
  have key : ∀ a b I : ℝ, 0 ≤ b → l / 4 * a * b ^ 2 ≤ I → I < c * η → 1 / 4 < a → b ≤ β := by
    intro a b I hb h1 h3 h4
    by_contra h5
    push Not at h5
    have h6 : β ^ 2 < b ^ 2 := by nlinarith
    have h7 : l * β ^ 2 < l * b ^ 2 := mul_lt_mul_of_pos_left h6 hl
    have h8 : l / 4 * (1 / 4) * b ^ 2 ≤ l / 4 * a * b ^ 2 := by gcongr
    nlinarith
  have hUV : ∀ s, (∃ x, 1 / 4 < hell (L x).pmf (L (x + s)).pmf) →
      ∀ y, bhat (M y).pmf (M (y + s)).pmf ≤ β := fun s ⟨x, hx⟩ y =>
    key _ _ _ (bhat_nonneg _ _) (F1 x s y) (by linarith) hx
  have hVU : ∀ s, (∃ x, 1 / 4 < hell (M x).pmf (M (x + s)).pmf) →
      ∀ y, bhat (L y).pmf (L (y + s)).pmf ≤ β := fun s ⟨x, hx⟩ y =>
    key _ _ _ (bhat_nonneg _ _) (F2 x s y) (by linarith) hx
  let Q : G → Prop := fun s => ∀ x, hell (L x).pmf (L (x + s)).pmf ≤ 1 / 4 ∧
    hell (M x).pmf (M (x + s)).pmf ≤ 1 / 4
  have hvis : ∀ s, ¬ Q s → ∀ x, bhat (L x).pmf (L (x + s)).pmf ≤ β ∧
      bhat (M x).pmf (M (x + s)).pmf ≤ β := by
    intro s hs
    have hs' : (∃ x, 1 / 4 < hell (L x).pmf (L (x + s)).pmf) ∨
        ∃ x, 1 / 4 < hell (M x).pmf (M (x + s)).pmf := by
      by_contra h
      push Not at h
      exact hs fun x => ⟨h.1 x, h.2 x⟩
    have big : ∀ b : ℝ, b ≤ β → 1 / 4 < 2 - 2 * b := fun b hb => by linarith
    rcases hs' with h | h
    · have hV := hUV s h
      have hU := hVU s ⟨0, by rw [hpV]; exact big _ (hV 0)⟩
      exact fun x => ⟨hU x, hV x⟩
    · have hU := hVU s h
      have hV := hUV s ⟨0, by rw [hpU]; exact big _ (hU 0)⟩
      exact fun x => ⟨hU x, hV x⟩
  let S : AddSubgroup G :=
    { carrier := {s | Q s}
      zero_mem' := fun x => by simp [hell_self]
      add_mem' := by
        intro s t hs ht
        by_contra hst
        have h := (hvis (s + t) hst 0).1
        have h3 := hell_triangle (L 0).pmf (L (0 + s)).pmf (L (0 + s + t)).pmf
        have h4 := (hs 0).1
        have h5 := (ht (0 + s)).1
        have h6 := hpU 0 (s + t)
        rw [← add_assoc] at h6 h
        linarith
      neg_mem' := by
        intro s hs
        rwa [show -s = s from neg_eq_of_add_eq_zero_left (h2 s)] }
  have hStop : S ≠ ⊤ := by
    intro hS
    have hall : ∀ s, Q s := fun s => by
      have : s ∈ S := by rw [hS]; exact AddSubgroup.mem_top s
      exact this
    have hcl : c ≤ l / 2 ^ 15 := by
      rw [hc, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : κ ^ 2 ≤ 1 := by nlinarith
      have h3 : 1 ≤ N ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hl.le, mul_le_mul_of_nonneg_left h3 hl.le]
    have fin : ∀ b I : ℝ, 7 / 8 ≤ b → l / 4 * η * b ^ 2 ≤ I → I < c * η → False := by
      intro b I hb h1 h3
      have h4 : (49 : ℝ) / 64 ≤ b ^ 2 := by nlinarith
      have h5 : l / 4 * η * (49 / 64) ≤ l / 4 * η * b ^ 2 := by gcongr
      have h6 : c * η ≤ l / 2 ^ 15 * η := by gcongr
      nlinarith [mul_pos hl hη]
    rcases hatt with ⟨x, s, h⟩ | ⟨x, s, h⟩
    · refine fin (bhat (M 0).pmf (M (0 + s)).pmf) I1 ?_ ?_ (by linarith)
      · have := (hall s 0).2; rw [hpV] at this; linarith
      · have := F1 x s 0; rwa [h] at this
    · refine fin (bhat (L 0).pmf (L (0 + s)).pmf) I2 ?_ ?_ (by linarith)
      · have := (hall s 0).1; rw [hpU] at this; linarith
      · have := F2 x s 0; rwa [h] at this
  obtain ⟨χ, hχ, hmul, hχS, hcov⟩ := hsep S hStop
  have hne : ∀ x x', χ x ≠ χ x' → bhat (L x).pmf (L x').pmf ≤ β ∧
      bhat (M x).pmf (M x').pmf ≤ β := by
    intro x x' h
    have h3 : ¬ Q (x + x') := by
      intro hQ
      have h4 : χ (x + x') = 1 := hχS _ hQ
      rw [hmul] at h4
      rcases hχ x with ha | ha <;> rcases hχ x' with hb | hb <;> rw [ha, hb] at h4 h <;>
        first | exact h rfl | norm_num at h4
    have h5 := hvis _ h3 x
    rwa [← add_assoc, h2, zero_add] at h5
  obtain ⟨f, hf1, hf⟩ := exists_decoder p.fst L χ hχ hβ0.le fun x x' h => (hne x x' h).1
  obtain ⟨g, hg1, hg⟩ := exists_decoder p.snd M χ hχ hβ0.le fun x x' h => (hne x x' h).2
  have herr : 2 * β * N = κ / 16 := by rw [hβ]; field_simp; norm_num
  rw [← hN, herr] at hf hg
  rw [sum_fst_mul p (fun x => |∑ u, (L x).pmf u * f u - χ x|)] at hf
  rw [sum_snd_mul p (fun x => |∑ u, (M x).pmf u * g u - χ x|)] at hg
  have hpert := cov_perturb p χ (fun x => ∑ u, (L x).pmf u * f u)
    (fun y => ∑ v, (M y).pmf v * g v) hχ (fun y => abs_expect_le_one (M y) g hg1)
    hf hg
  have hc4 := cov_sq_le p L M f g hf1 hg1
  have h7 : 3 * κ / 4 ≤ |∑ t, p.pmf t * ((∑ u, (L t.1).pmf u * f u) * ∑ v, (M t.2).pmf v * g v) -
      (∑ t, p.pmf t * ∑ u, (L t.1).pmf u * f u) * ∑ t, p.pmf t * ∑ v, (M t.2).pmf v * g v| := by
    linarith
  have h8 : (3 * κ / 4) ^ 2 ≤ 4 * I3 := by
    refine le_trans ?_ hc4
    rw [← sq_abs (∑ t, p.pmf t * _ - _)]
    exact pow_le_pow_left₀ (by positivity) h7 2
  have hl1 : l ≤ 1 := by
    have h9 : p.pmf (0, 0) ≤ ∑ t, p.pmf t :=
      Finset.single_le_sum (fun t _ => p.nonneg t) (Finset.mem_univ _)
    rw [p.sum_one] at h9; exact (hp _).trans h9
  have hcκ : c ≤ κ ^ 2 / 2 ^ 15 := by
    rw [hc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 1 ≤ N ^ 2 := by nlinarith
    have h10 : l * κ ^ 2 ≤ κ ^ 2 := mul_le_of_le_one_left (sq_nonneg κ) hl1
    have h11 : κ ^ 2 ≤ κ ^ 2 * N ^ 2 := le_mul_of_one_le_right (sq_nonneg κ) h3
    linarith
  nlinarith [sq_pos_of_pos hκ]

end InfoTheory.PaperProofs.KornerMartonModuloSum
