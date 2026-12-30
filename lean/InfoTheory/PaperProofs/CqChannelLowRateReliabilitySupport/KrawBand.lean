import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.KrawCauchy

/-!
# The band-limited Krawtchouk test function and the finite-`n` short-pair inequality (Lemma 3)

The radial coefficients are `γ_j = max(c(j - J), 0) e^{j ℓ}` with the parabolic profile
`c(k) = k (L + 1 - k)` (positive exactly on the band `J < j ≤ J + L`) and a tilt `ℓ` balancing
the three-term recurrence (`(1-s) e^{ℓ} = s e^{-ℓ} = σ`).  `coeff_bound` shows that the Walsh
coefficients of `(n w - |x|) G(x)` dominate `δ n` times those of `G`; `kraw_finite` combines this
with the Delsarte inequality and the Cauchy bound to obtain the finite-`n` inequality
`δ n C(n, J+1) γ_{J+1}² M² ≤ M n w G(0)² + n w Γ² (1+r)^{2n} e^{n w ln ρ} · A`,
where `A` is the ordered short-pair sum `∑_{a ≠ b, d_H ≤ n w} z^{d_H}`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

/-- Parabolic band profile `c(k) = k (L + 1 - k)`. -/
def cR (L : ℕ) (k : ℝ) : ℝ := k * ((L : ℝ) + 1 - k)

/-- Radial band coefficients. -/
noncomputable def gam (L J : ℕ) (lb : ℝ) (j : ℕ) : ℝ :=
  max (cR L ((j : ℝ) - J)) 0 * Real.exp (j * lb)

lemma gam_nonneg (L J : ℕ) (lb : ℝ) (j : ℕ) : 0 ≤ gam L J lb j :=
  mul_nonneg (le_max_right _ _) (Real.exp_pos _).le

lemma cR_le (L : ℕ) (k : ℝ) : cR L k ≤ ((L : ℝ) + 1) ^ 2 := by
  unfold cR; nlinarith [sq_nonneg (2 * k - (L + 1)), sq_nonneg ((L : ℝ) + 1)]

lemma gam_le (L J : ℕ) (lb : ℝ) (j : ℕ) :
    gam L J lb j ≤ ((L : ℝ) + 1) ^ 2 * Real.exp (j * lb) :=
  mul_le_mul_of_nonneg_right (max_le (cR_le L _) (by positivity)) (Real.exp_pos _).le

lemma band_of_pos {L J j : ℕ} (h : 0 < cR L ((j : ℝ) - J)) : J + 1 ≤ j ∧ j ≤ J + L := by
  unfold cR at h
  set k : ℝ := (j : ℝ) - J
  have hk0 : 0 < k := by
    by_contra hc; push Not at hc
    have : 0 ≤ (L : ℝ) + 1 - k := by have := (Nat.cast_nonneg (α := ℝ) L); linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc this]
  have hk1 : k < (L : ℝ) + 1 := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hk0.le (by linarith : (L : ℝ) + 1 - k ≤ 0)]
  constructor
  · have : (J : ℝ) < j := by simp only [k] at hk0; linarith
    exact_mod_cast this
  · have : (j : ℝ) < J + L + 1 := by simp only [k] at hk1; linarith
    have : j < J + L + 1 := by exact_mod_cast this
    omega

/-- **Coefficient domination**: the Walsh coefficients of `(n w - |x|) G` are at least `δ n` times
those of `G`. -/
lemma coeff_bound {n L J : ℕ} {s w δ lb : ℝ} (hs0 : 0 < s)
    (hbal : (1 - s) * Real.exp lb = s * Real.exp (-lb))
    (hJ1 : (n : ℝ) * s < J + 1) (hJ2 : (J : ℝ) ≤ n * s)
    (hg : s * Real.exp (-lb) + 1 ≤ L * (s * Real.exp (-lb) - (1 / 2 - w) - δ))
    (hn : (L : ℝ) * Real.exp lb * ((L : ℝ) + 1) ^ 2 / 2 ≤ n)
    (T : Finset (Fin n)) :
    δ * n * rad (gam L J lb) T ≤ conv (a1 ((n : ℝ) * w - n / 2)) (rad (gam L J lb)) T := by
  rw [conv_a1_rad]
  unfold rad
  set j := T.card with hjdef
  have hj : (j : ℝ) ≤ n := by
    have := T.card_le_univ; rw [Fintype.card_fin] at this; exact_mod_cast this
  set γ := gam L J lb
  have hγ0 := gam_nonneg L J lb
  by_cases hpos : 0 < cR L ((j : ℝ) - J)
  · obtain ⟨hb1, hb2⟩ := band_of_pos hpos
    set k : ℝ := (j : ℝ) - J with hk
    have hk1 : 1 ≤ k := by
      have : ((J + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hb1
      push_cast at this; linarith
    have hk2 : k ≤ L := by
      have : (j : ℝ) ≤ ((J + L : ℕ) : ℝ) := by exact_mod_cast hb2
      push_cast at this; linarith
    set c := cR L k with hc
    set E := Real.exp (j * lb)
    have hE : 0 < E := Real.exp_pos _
    set σ := s * Real.exp (-lb)
    have hσ : 0 < σ := mul_pos hs0 (Real.exp_pos _)
    set e := Real.exp lb
    have he : 0 < e := Real.exp_pos _
    have hγj : γ j = c * E := by
      show max (cR L ((j : ℝ) - J)) 0 * Real.exp (j * lb) = c * E
      rw [max_eq_left hpos.le]
    have hj1 : 1 ≤ j := by omega
    have hγm : cR L (k - 1) * (E * Real.exp (-lb)) ≤ γ (j - 1) := by
      show cR L (k - 1) * (E * Real.exp (-lb)) ≤
        max (cR L (((j - 1 : ℕ) : ℝ) - J)) 0 * Real.exp (((j - 1 : ℕ) : ℝ) * lb)
      rw [Nat.cast_sub hj1, Nat.cast_one, show (j : ℝ) - 1 - J = k - 1 by rw [hk]; ring,
        show ((j : ℝ) - 1) * lb = j * lb + -lb by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hγp : cR L (k + 1) * (E * e) ≤ γ (j + 1) := by
      show cR L (k + 1) * (E * e) ≤
        max (cR L (((j + 1 : ℕ) : ℝ) - J)) 0 * Real.exp (((j + 1 : ℕ) : ℝ) * lb)
      rw [Nat.cast_succ, show (j : ℝ) + 1 - J = k + 1 by rw [hk]; ring,
        show ((j : ℝ) + 1) * lb = j * lb + lb by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hcm : 0 ≤ cR L (k - 1) := by unfold cR; nlinarith
    have hcp : 0 ≤ cR L (k + 1) := by unfold cR; nlinarith
    have hjs : (n : ℝ) * s ≤ j := by
      have : ((J + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hb1
      push_cast at this; linarith
    have hnj : (n : ℝ) - j ≥ n * (1 - s) - L := by
      have : (j : ℝ) ≤ ((J + L : ℕ) : ℝ) := by exact_mod_cast hb2
      push_cast at this; nlinarith
    -- the two neighbour bounds
    have h1 : (n * σ) * cR L (k - 1) * E ≤ j * γ (j - 1) := by
      have hns : (n : ℝ) * σ = (n * s) * Real.exp (-lb) := by simp only [σ]; ring
      calc (n * σ) * cR L (k - 1) * E = (n * s) * (cR L (k - 1) * (E * Real.exp (-lb))) := by
            rw [hns]; ring
        _ ≤ j * (cR L (k - 1) * (E * Real.exp (-lb))) :=
            mul_le_mul_of_nonneg_right hjs (by positivity)
        _ ≤ j * γ (j - 1) := mul_le_mul_of_nonneg_left hγm (Nat.cast_nonneg _)
    have h2 : (n * σ - L * e) * cR L (k + 1) * E ≤ ((n : ℝ) - j) * γ (j + 1) := by
      have hne : (n : ℝ) * σ - L * e = (n * (1 - s) - L) * e := by
        rw [← hbal]; ring
      calc (n * σ - L * e) * cR L (k + 1) * E = (n * (1 - s) - L) * (cR L (k + 1) * (E * e)) := by
            rw [hne]; ring
        _ ≤ ((n : ℝ) - j) * (cR L (k + 1) * (E * e)) :=
            mul_le_mul_of_nonneg_right hnj (by positivity)
        _ ≤ ((n : ℝ) - j) * γ (j + 1) := mul_le_mul_of_nonneg_left hγp (by linarith)
    have h3 : cR L (k - 1) + cR L (k + 1) = 2 * c - 2 := by simp only [hc, cR]; ring
    have h4 := cR_le L (k + 1)
    have hcL : (L : ℝ) ≤ c := by simp only [hc, cR]; nlinarith
    set g := σ - (1 / 2 - w) - δ
    have hg0 : 0 ≤ g := by
      by_contra hc'; push Not at hc'
      have : (L : ℝ) * g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hc'.le
      linarith
    have h5 : (n : ℝ) * (σ + 1) ≤ n * c * g := by
      have : (L : ℝ) * g ≤ c * g := mul_le_mul_of_nonneg_right hcL hg0
      have := mul_le_mul_of_nonneg_left (hg.trans this) (Nat.cast_nonneg (α := ℝ) n)
      linarith
    rw [hγj]
    have hinner : δ * n * c ≤ ((n : ℝ) * w - n / 2) * c + n * σ * (c - 1) -
        L * e * ((L : ℝ) + 1) ^ 2 / 2 := by
      have : ((n : ℝ) * w - n / 2) * c + n * σ * (c - 1) - δ * n * c = n * c * g - n * σ := by
        simp only [g]; ring
      linarith
    have hLe : L * e * cR L (k + 1) ≤ L * e * ((L : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    calc δ * n * (c * E) = E * (δ * n * c) := by ring
      _ ≤ E * (((n : ℝ) * w - n / 2) * c + n * σ * (c - 1) - L * e * ((L : ℝ) + 1) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hinner hE.le
      _ ≤ E * (((n : ℝ) * w - n / 2) * c + n * σ * (c - 1) - L * e * cR L (k + 1) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hE.le
      _ = ((n : ℝ) * w - n / 2) * (c * E) +
            ((n * σ) * cR L (k - 1) * E + (n * σ - L * e) * cR L (k + 1) * E) / 2 := by
          have : (n * σ) * cR L (k - 1) * E + (n * σ - L * e) * cR L (k + 1) * E =
              E * (n * σ * (cR L (k - 1) + cR L (k + 1)) - L * e * cR L (k + 1)) := by ring
          rw [this, h3]; ring
      _ ≤ ((n : ℝ) * w - n / 2) * (c * E) + (j * γ (j - 1) + ((n : ℝ) - j) * γ (j + 1)) / 2 := by
          linarith
  · have hγj : γ j = 0 := by
      show max (cR L ((j : ℝ) - J)) 0 * Real.exp (j * lb) = 0
      rw [max_eq_right (not_lt.mp hpos), zero_mul]
    rw [hγj, mul_zero, mul_zero, zero_add]
    have : 0 ≤ (j : ℝ) * γ (j - 1) := mul_nonneg (Nat.cast_nonneg _) (hγ0 _)
    have : 0 ≤ ((n : ℝ) - j) * γ (j + 1) := mul_nonneg (by linarith) (hγ0 _)
    linarith

lemma pow_id (a b ρ z : ℝ) (i k : ℕ) (h : a ^ 2 = ρ * (b ^ 2 * z)) :
    (a ^ i * b ^ k) ^ 2 = b ^ (2 * (i + k)) * ρ ^ i * z ^ i := by
  have e1 : (a ^ i * b ^ k) ^ 2 = (a ^ 2) ^ i * (b ^ 2) ^ k := by ring
  rw [e1, h]; ring

/-! ## The finite-`n` inequality -/

lemma hwt_bxor {n : ℕ} (x y : Fin n → Bool) : hwt (bxor x y) = hamD x y := by
  unfold hwt hamD bxor
  congr 1

lemma hwt_le {n : ℕ} (x : Fin n → Bool) : hwt x ≤ n := by
  unfold hwt
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])

lemma bxor_self {n : ℕ} (x : Fin n → Bool) : bxor x x = fun _ => false := by
  funext t; simp [bxor]

lemma hwt_false {n : ℕ} : hwt (fun _ : Fin n => false) = 0 := by simp [hwt]

/-- `B(i)² ≤ (1+r)^{2n} e^{n w ln ρ} z^i` for `i ≤ n w`, `ρ = (1-r)²/((1+r)² z) ≥ 1`. -/
lemma B_sq_le {n i : ℕ} (hi : i ≤ n) {r z w : ℝ} (hr1 : r < 1) (hz0 : 0 < z)
    (hρ : z * (1 + r) ^ 2 ≤ (1 - r) ^ 2) (hr0 : 0 < r) (hiw : (i : ℝ) ≤ n * w) :
    ((1 - r) ^ i * (1 + r) ^ (n - i)) ^ 2 ≤
      (1 + r) ^ (2 * n) * Real.exp (n * w * Real.log ((1 - r) ^ 2 / ((1 + r) ^ 2 * z))) * z ^ i := by
  set ρ := (1 - r) ^ 2 / ((1 + r) ^ 2 * z)
  have hpos : 0 < (1 + r) ^ 2 * z := by positivity
  have hρ1 : 1 ≤ ρ := by rw [le_div_iff₀ hpos]; linarith
  have hρ' : (1 - r) ^ 2 = ρ * ((1 + r) ^ 2 * z) := by
    simp only [ρ]; rw [div_mul_cancel₀ _ hpos.ne']
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left]
  have hid : ((1 - r) ^ i * (1 + r) ^ k) ^ 2 = (1 + r) ^ (2 * (i + k)) * ρ ^ i * z ^ i :=
    pow_id _ _ _ _ i k hρ'
  rw [hid]
  have hρi : ρ ^ i ≤ Real.exp (((i + k : ℕ) : ℝ) * w * Real.log ρ) := by
    have he : ρ ^ i = Real.exp (i * Real.log ρ) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith : (0 : ℝ) < ρ)]
    rw [he]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hiw (Real.log_nonneg hρ1))
  have := mul_le_mul_of_nonneg_left hρi (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + r) (2 * (i + k)))
  exact mul_le_mul_of_nonneg_right this (pow_nonneg hz0.le _)

/-- **Finite-`n` form of Lemma 3.** -/
theorem kraw_finite {n L J M : ℕ} {s w δ lb r z : ℝ} (hs0 : 0 < s)
    (hbal : (1 - s) * Real.exp lb = s * Real.exp (-lb))
    (hJ1 : (n : ℝ) * s < J + 1) (hJ2 : (J : ℝ) ≤ n * s)
    (hg : s * Real.exp (-lb) + 1 ≤ L * (s * Real.exp (-lb) - (1 / 2 - w) - δ))
    (hn : (L : ℝ) * Real.exp lb * ((L : ℝ) + 1) ^ 2 / 2 ≤ n) (hδ : 0 ≤ δ) (hw0 : 0 ≤ w)
    (hr0 : 0 < r) (hr1 : r < 1) (hz0 : 0 < z)
    (hcw : w * (1 + r) ^ 2 ≤ (1 - w) * (1 - r) ^ 2) (hρ : z * (1 + r) ^ 2 ≤ (1 - r) ^ 2)
    (hJn : J + 1 ≤ n) (C : Fin M → Fin n → Bool) :
    δ * n * ((n.choose (J + 1) : ℝ) * gam L J lb (J + 1) ^ 2) * (M : ℝ) ^ 2 ≤
      M * (n * w) * (∑ j ∈ Finset.range (n + 1), gam L J lb j * n.choose j) ^ 2 +
      n * w * (∑ j ∈ Finset.range (n + 1), gam L J lb j * r⁻¹ ^ j) ^ 2 * (1 + r) ^ (2 * n) *
        Real.exp (n * w * Real.log ((1 - r) ^ 2 / ((1 + r) ^ 2 * z))) *
      ∑ a, ∑ b ∈ Finset.univ.erase a,
        (if (hamD (C a) (C b) : ℝ) ≤ n * w then z ^ hamD (C a) (C b) else 0) := by
  set γ := gam L J lb
  have hγ0 := gam_nonneg L J lb
  set α : ℝ := (n : ℝ) * w - n / 2
  set A := conv (a1 (n := n) α) (rad γ)
  set f := conv A (rad γ)
  have hA : ∀ T, δ * n * rad γ T ≤ A T := fun T => coeff_bound hs0 hbal hJ1 hJ2 hg hn T
  have hrad0 : ∀ T : Finset (Fin n), 0 ≤ rad γ T := fun T => hγ0 _
  have hA0 : ∀ T, 0 ≤ A T := fun T =>
    le_trans (mul_nonneg (mul_nonneg hδ (Nat.cast_nonneg _)) (hrad0 T)) (hA T)
  have hf0 : ∀ T, 0 ≤ f T := conv_nonneg hA0 hrad0
  set G := wal (rad γ)
  have hfval : ∀ x, wal f x = ((n : ℝ) * w - hwt x) * G x ^ 2 := by
    intro x
    simp only [f, A, G]
    rw [← wal_mul, ← wal_mul, wal_a1]
    simp only [α]; ring
  -- the constant coefficient
  have hfE : δ * n * ((n.choose (J + 1) : ℝ) * γ (J + 1) ^ 2) ≤ f ∅ := by
    simp only [f]
    rw [conv_empty]
    calc δ * n * ((n.choose (J + 1) : ℝ) * γ (J + 1) ^ 2)
        = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = J + 1),
            δ * n * rad γ S * rad γ S := by
          have hc : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = J + 1),
              δ * n * rad γ S * rad γ S = δ * n * γ (J + 1) * γ (J + 1) := by
            intro S hS
            rw [Finset.mem_filter] at hS
            simp only [rad, hS.2]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, card_filter_card_eq, nsmul_eq_mul]
          ring
      _ ≤ ∑ S, δ * n * rad γ S * rad γ S :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ =>
            mul_nonneg (mul_nonneg (mul_nonneg hδ (Nat.cast_nonneg _)) (hrad0 S)) (hrad0 S)
      _ ≤ ∑ S, A S * rad γ S :=
          Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (hA S) (hrad0 S)
  have hdel := delsarte f hf0 C
  -- the diagonal value
  have hG0 : G (fun _ => false) = ∑ j ∈ Finset.range (n + 1), γ j * n.choose j := by
    simp only [G]; rw [wal_rad]
    exact Finset.sum_congr rfl fun j _ => by rw [kraw_zero]
  set Γ := ∑ j ∈ Finset.range (n + 1), γ j * r⁻¹ ^ j
  set K := (1 + r) ^ (2 * n) * Real.exp (n * w * Real.log ((1 - r) ^ 2 / ((1 + r) ^ 2 * z)))
    with hKdef
  have hK0 : 0 ≤ K := by positivity
  -- off-diagonal values
  have hoff : ∀ x y : Fin n → Bool, wal f (bxor x y) ≤
      n * w * Γ ^ 2 * K * (if (hamD x y : ℝ) ≤ n * w then z ^ hamD x y else 0) := by
    intro x y
    rw [hfval, hwt_bxor]
    split_ifs with hd
    · set i := hamD x y
      have hi : i ≤ n := hamD_le x y
      have hci : (i : ℝ) * (1 + r) ^ 2 ≤ ((n - i : ℕ) : ℝ) * (1 - r) ^ 2 := by
        rw [Nat.cast_sub hi]
        have h1 : (i : ℝ) * (1 + r) ^ 2 ≤ n * w * (1 + r) ^ 2 :=
          mul_le_mul_of_nonneg_right hd (by positivity)
        have h2 : (n : ℝ) * (w * (1 + r) ^ 2) ≤ n * ((1 - w) * (1 - r) ^ 2) :=
          mul_le_mul_of_nonneg_left hcw (Nat.cast_nonneg _)
        have h3 : (n : ℝ) * (1 - w) ≤ n - i := by nlinarith
        have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (1 - r))
        nlinarith
      set B := (1 - r) ^ i * (1 + r) ^ (n - i)
      have hB0 : 0 ≤ B := by
        have : 0 ≤ 1 - r := by linarith
        positivity
      have hGabs : |G (bxor x y)| ≤ Γ * B := by
        simp only [G]; rw [wal_rad]
        calc |∑ j ∈ Finset.range (n + 1), γ j * kraw j (bxor x y)|
            ≤ ∑ j ∈ Finset.range (n + 1), |γ j * kraw j (bxor x y)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range (n + 1), γ j * r⁻¹ ^ j * B := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hkb := kraw_bound (bxor x y) hjn hr0 hr1 (by rw [hwt_bxor]; exact hci)
              rw [hwt_bxor] at hkb
              rw [abs_mul, abs_of_nonneg (hγ0 j), mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (hγ0 j)
              have hrj : 0 < r ^ j := pow_pos hr0 j
              rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hrj]
              exact hkb
          _ = Γ * B := by rw [← Finset.sum_mul]
      have hGsq : G (bxor x y) ^ 2 ≤ Γ ^ 2 * B ^ 2 := by
        rw [← mul_pow]
        exact sq_le_sq' (by linarith [neg_abs_le (G (bxor x y)), abs_nonneg (G (bxor x y))])
          (le_trans (le_abs_self _) hGabs)
      have hBsq := B_sq_le hi hr1 hz0 hρ hr0 hd
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      have hnw : 0 ≤ (n : ℝ) * w := mul_nonneg (Nat.cast_nonneg _) hw0
      calc ((n : ℝ) * w - i) * G (bxor x y) ^ 2 ≤ n * w * G (bxor x y) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ ≤ n * w * (Γ ^ 2 * B ^ 2) := mul_le_mul_of_nonneg_left hGsq hnw
        _ ≤ n * w * (Γ ^ 2 * (K * z ^ i)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBsq (sq_nonneg _)) hnw
        _ = n * w * Γ ^ 2 * K * z ^ i := by ring
    · push Not at hd
      rw [mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  -- assemble
  have hsplit : ∑ a, ∑ b, wal f (bxor (C a) (C b)) ≤
      M * (n * w) * (∑ j ∈ Finset.range (n + 1), γ j * n.choose j) ^ 2 +
      n * w * Γ ^ 2 * K * ∑ a, ∑ b ∈ Finset.univ.erase a,
        (if (hamD (C a) (C b) : ℝ) ≤ n * w then z ^ hamD (C a) (C b) else 0) := by
    rw [Finset.mul_sum]
    have : ∀ a, ∑ b, wal f (bxor (C a) (C b)) ≤ (n * w) *
        (∑ j ∈ Finset.range (n + 1), γ j * n.choose j) ^ 2 +
        n * w * Γ ^ 2 * K * ∑ b ∈ Finset.univ.erase a,
          (if (hamD (C a) (C b) : ℝ) ≤ n * w then z ^ hamD (C a) (C b) else 0) := by
      intro a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), bxor_self, hfval, hwt_false, hG0,
        Finset.mul_sum]
      simp only [Nat.cast_zero, sub_zero]
      exact add_le_add le_rfl (Finset.sum_le_sum fun b _ => hoff _ _)
    calc ∑ a, ∑ b, wal f (bxor (C a) (C b))
        ≤ ∑ a : Fin M, ((n * w) * (∑ j ∈ Finset.range (n + 1), γ j * n.choose j) ^ 2 +
          n * w * Γ ^ 2 * K * ∑ b ∈ Finset.univ.erase a,
            (if (hamD (C a) (C b) : ℝ) ≤ n * w then z ^ hamD (C a) (C b) else 0)) :=
          Finset.sum_le_sum fun a _ => this a
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
  have hM2 : 0 ≤ (M : ℝ) ^ 2 := sq_nonneg _
  have := mul_le_mul_of_nonneg_right hfE hM2
  have hfin := le_trans this (le_trans hdel hsplit)
  refine hfin.trans (le_of_eq ?_)
  rw [hKdef]; ring

end InfoTheory.PaperProofs.CqChannelLowRateReliability
