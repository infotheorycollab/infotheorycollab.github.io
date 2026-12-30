import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.OddReduction

/-!
# Theorem 2(c): the exponential necessary condition

Local estimates for `E[β_i]` and the resulting bound
`Rδ ≤ exp(-∑_{e_i > g_i} max(2/(3(2^{g_i}+1)), (φ(b_i)/b_i)(e_i/g_i - 1)/b_i))` for every nonzero binary
cyclic code of length `2^a ∏ b_i` (`∏ b_i` odd, pairwise coprime).
-/

open Finset

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

noncomputable section
open Classical
open scoped Function

/-! ## Local estimates -/

section LocalEst

variable {b : ℕ} [NeZero b]

lemma plotkinVal_le {p r q ℓ : ℕ} (hq : 2 ≤ q) (hℓ : ℓ < r) :
    (plotkinVal p r q ℓ : ℝ) ≤ ((p - ℓ : ℕ) : ℝ) * (1 - 1 / (q : ℝ)) / (1 - 1 / (q : ℝ) ^ (r - ℓ)) := by
  unfold plotkinVal
  apply Nat.floor_le
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqk : (q : ℝ) ≤ (q : ℝ) ^ (r - ℓ) := by
    calc (q : ℝ) = (q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℝ) ^ (r - ℓ) := pow_le_pow_right₀ (by linarith) (by omega)
  have h1 : 0 ≤ 1 - 1 / (q : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have h2 : 0 < 1 - 1 / (q : ℝ) ^ (r - ℓ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) h1) h2.le

lemma hLoc_pos (hb : Odd b) (g : ℕ) (a : ZMod b) : 0 < hLoc b g a := by
  haveI : NeZero (tildeB b a) := ⟨(tildeB_pos a).ne'⟩
  exact Nat.gcd_pos_of_pos_right _ (ordTwo_pos (Odd.of_dvd_nat hb (tildeB_dvd b a)))

lemma rLoc_pos (hb : Odd b) (g : ℕ) (a : ZMod b) : 0 < rLoc b g a := by
  haveI : NeZero (tildeB b a) := ⟨(tildeB_pos a).ne'⟩
  have hu := ordTwo_pos (Odd.of_dvd_nat hb (tildeB_dvd b a))
  exact Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_right _ _)) (hLoc_pos hb g a)

lemma rLoc_le (hb : Odd b) (g : ℕ) (a : ZMod b) : rLoc b g a ≤ tildeB b a := by
  haveI : NeZero (tildeB b a) := ⟨(tildeB_pos a).ne'⟩
  exact (Nat.div_le_self _ _).trans (ordTwo_le (Odd.of_dvd_nat hb (tildeB_dvd b a)))

lemma beta_le_ratio (hb : Odd b) (g : ℕ) (a : ZMod b) :
    betaLoc b g a ≤ (1 - 1 / (2 : ℝ) ^ hLoc b g a) / (1 - 1 / ((2 : ℝ) ^ hLoc b g a) ^ rLoc b g a) := by
  have hp : (0 : ℝ) < tildeB b a := by exact_mod_cast tildeB_pos a
  have h1 := minFloor_le (p := tildeB b a) (q := 2 ^ hLoc b g a) (rLoc_pos hb g a)
  have h2 := plotkinVal_le (p := tildeB b a) (r := rLoc b g a) (q := 2 ^ hLoc b g a) (ℓ := 0)
    (by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ hLoc b g a := Nat.pow_le_pow_right (by norm_num) (hLoc_pos hb g a))
    (rLoc_pos hb g a)
  unfold betaLoc
  rw [div_le_iff₀ hp]
  have h3 : (minFloor (tildeB b a) (rLoc b g a) (2 ^ hLoc b g a) : ℝ) ≤
      plotkinVal (tildeB b a) (rLoc b g a) (2 ^ hLoc b g a) 0 := by exact_mod_cast h1
  refine h3.trans (h2.trans (le_of_eq ?_))
  simp only [Nat.sub_zero]
  push_cast
  ring

lemma ratio_le_one {q : ℝ} (hq : 2 ≤ q) {r : ℕ} (hr : 1 ≤ r) : (1 - 1 / q) / (1 - 1 / q ^ r) ≤ 1 := by
  have hqr : q ≤ q ^ r := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ r := pow_le_pow_right₀ (by linarith) hr
  have h1 : 1 / q ^ r ≤ 1 / q := one_div_le_one_div_of_le (by linarith) hqr
  have h2 : 0 < 1 - 1 / q ^ r := by
    have : 1 / q ^ r ≤ 1 / 2 := h1.trans (one_div_le_one_div_of_le (by norm_num) hq)
    linarith
  rw [div_le_one h2]; linarith

lemma two_le_two_pow {h : ℕ} (hh : 0 < h) : (2 : ℝ) ≤ 2 ^ h := by
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) hh

lemma beta_le_one (hb : Odd b) (g : ℕ) (a : ZMod b) : betaLoc b g a ≤ 1 :=
  (beta_le_ratio hb g a).trans (ratio_le_one (two_le_two_pow (hLoc_pos hb g a)) (rLoc_pos hb g a))

/-- `β ≤ Q/(Q+1)` off the `2^g`-fixed points. -/
lemma beta_le_Q (hb : Odd b) {g : ℕ} (hg : 0 < g) {a : ZMod b} (ha : (2 : ZMod b) ^ g * a ≠ a) :
    betaLoc b g a ≤ (2 : ℝ) ^ g / (2 ^ g + 1) := by
  refine (beta_le_ratio hb g a).trans ?_
  set h := hLoc b g a
  set r := rLoc b g a
  have hhpos : 0 < h := hLoc_pos hb g a
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by have := rLoc_pos hb g a; omega
    apply ha
    rw [two_pow_mul_eq_self_iff]
    have hu : ordTwo (tildeB b a) = h * r := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    rw [hu, hr1, mul_one]
    exact Nat.gcd_dvd_left _ _
  have hhg : h ≤ g := Nat.le_of_dvd hg (Nat.gcd_dvd_left _ _)
  set q : ℝ := 2 ^ h with hq
  have hq2 : 2 ≤ q := two_le_two_pow hhpos
  have hqQ : q ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hhg
  have hqr : q ^ 2 ≤ q ^ r := pow_le_pow_right₀ (by linarith) hr2
  have hq0 : 0 < q := by linarith
  have h1 : 1 / q ^ r ≤ 1 / q ^ 2 := one_div_le_one_div_of_le (by positivity) hqr
  have h2 : 0 < 1 - 1 / q ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  calc (1 - 1 / q) / (1 - 1 / q ^ r) ≤ (1 - 1 / q) / (1 - 1 / q ^ 2) := by
        apply div_le_div_of_nonneg_left _ h2 (by linarith)
        rw [sub_nonneg, div_le_one hq0]; linarith
    _ = q / (q + 1) := by
        have hq1 : q + 1 ≠ 0 := by linarith
        have hq' : q ≠ 0 := by linarith
        rw [div_eq_div_iff h2.ne' hq1]
        field_simp
        ring
    _ ≤ (2 : ℝ) ^ g / (2 ^ g + 1) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith

lemma tildeB_of_coprime {a : ZMod b} (ha : Nat.Coprime a.val b) : tildeB b a = b := by
  unfold tildeB; rw [ha.gcd_eq_one, Nat.div_one]

/-- `β ≤ 1 - (r-1)/b` at units (Singleton choice `ℓ = r - 1`). -/
lemma beta_le_unit (hb : Odd b) {g : ℕ} (hg : 0 < g) (hge : g ∣ ordTwo b) {a : ZMod b}
    (ha : Nat.Coprime a.val b) :
    betaLoc b g a ≤ 1 - (((ordTwo b / g : ℕ) : ℝ) - 1) / b := by
  have ht : tildeB b a = b := tildeB_of_coprime ha
  have hh : hLoc b g a = g := by
    unfold hLoc; rw [ht]; exact Nat.gcd_eq_left hge
  have hr : rLoc b g a = ordTwo b / g := by unfold rLoc; rw [hh, ht]
  have hrpos := rLoc_pos hb g a
  have hrle := rLoc_le hb g a
  rw [hr] at hrpos; rw [hr, ht] at hrle
  set r := ordTwo b / g
  have hbpos : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have h1 := minFloor_le (p := tildeB b a) (r := rLoc b g a) (q := 2 ^ hLoc b g a) (ℓ := rLoc b g a - 1)
    (by have := rLoc_pos hb g a; omega)
  have hpv : plotkinVal (tildeB b a) (rLoc b g a) (2 ^ hLoc b g a) (rLoc b g a - 1) = b - (r - 1) := by
    unfold plotkinVal
    rw [ht, hr, hh, show r - (r - 1) = 1 by omega, pow_one]
    have hq : (1 : ℝ) - 1 / ((2 ^ g : ℕ) : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by push_cast; exact two_le_two_pow hg
      have : 1 / ((2 ^ g : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    rw [mul_div_assoc, div_self hq, mul_one, Nat.floor_natCast]
  unfold betaLoc
  rw [ht, div_le_iff₀ hbpos]
  have h2 : (minFloor (tildeB b a) (rLoc b g a) (2 ^ hLoc b g a) : ℝ) ≤ ((b - (r - 1) : ℕ) : ℝ) := by
    rw [← hpv]; exact_mod_cast h1
  rw [ht] at h2
  rw [Nat.cast_sub (show r - 1 ≤ b by omega), Nat.cast_sub (show 1 ≤ r by omega)] at h2
  have : (1 - (((r : ℕ) : ℝ) - 1) / b) * b = b - (r - 1) := by field_simp <;> ring
  rw [this]
  push_cast at h2 ⊢
  linarith

/-- The `2^g`-fixed points form a proper subgroup, hence at most a third of `ℤ/b`. -/
lemma card_fixed_le (hb : Odd b) {g : ℕ} (hge : ¬ ordTwo b ∣ g) :
    3 * (univ.filter fun y : ZMod b => (2 : ZMod b) ^ g * y = y).card ≤ b := by
  set H : AddSubgroup (ZMod b) := (AddMonoidHom.mulLeft ((2 : ZMod b) ^ g - 1)).ker
  have hmem : ∀ y, y ∈ H ↔ (2 : ZMod b) ^ g * y = y := by
    intro y
    simp only [H, AddMonoidHom.mem_ker, AddMonoidHom.coe_mulLeft, sub_mul, one_mul, sub_eq_zero]
  have hcardH : Nat.card H = (univ.filter fun y : ZMod b => (2 : ZMod b) ^ g * y = y).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext y; simp [hmem]
  have hdvd : Nat.card H ∣ b := by
    have := AddSubgroup.card_addSubgroup_dvd_card H
    rwa [Nat.card_eq_fintype_card (α := ZMod b), ZMod.card] at this
  have h1 : (1 : ZMod b) ∉ H := by
    rw [hmem, mul_one]
    intro h; apply hge
    rw [ordTwo]; exact orderOf_dvd_of_pow_eq_one h
  obtain ⟨k, hk⟩ := hdvd
  have hbpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hk1 : k ≠ 1 := by
    rintro rfl
    rw [mul_one] at hk
    apply h1
    have hcard : Nat.card H = Nat.card (ZMod b) := by rw [Nat.card_eq_fintype_card (α := ZMod b), ZMod.card]; exact hk.symm
    have htop : H = ⊤ := AddSubgroup.eq_top_of_card_eq H hcard
    rw [htop]; exact AddSubgroup.mem_top _
  have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; omega
  have hkodd : Odd k := Nat.Odd.of_mul_right (by rw [← hk]; exact hb)
  have hk3 : 3 ≤ k := by
    rcases hkodd with ⟨j, rfl⟩; omega
  rw [← hcardH]
  calc 3 * Nat.card H ≤ k * Nat.card H := Nat.mul_le_mul_right _ hk3
    _ = b := by rw [mul_comm]; exact hk.symm

lemma card_coprime_eq_totient :
    (univ.filter fun y : ZMod b => Nat.Coprime y.val b).card = Nat.totient b := by
  rw [Nat.totient]
  refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    simp only [mem_filter, mem_range]
    exact ⟨ZMod.val_lt y, hy.symm⟩
  · intro y _ z _ h; exact ZMod.val_injective b h
  · intro n hn
    simp only [mem_filter, mem_range] at hn
    refine ⟨(n : ZMod b), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn.1]; exact hn.2.symm
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn.1]

/-- Mean of `β` over `ℤ/b`. -/
def meanBeta (b g : ℕ) [NeZero b] : ℝ := (1 / (b : ℝ)) * ∑ y : ZMod b, betaLoc b g y

lemma meanBeta_nonneg (g : ℕ) : 0 ≤ meanBeta b g := by
  unfold meanBeta
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => betaLoc_nonneg _ _ _)

lemma meanBeta_le_one (hb : Odd b) (g : ℕ) : meanBeta b g ≤ 1 := by
  unfold meanBeta
  have hbpos : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have : ∑ y : ZMod b, betaLoc b g y ≤ b := by
    calc ∑ y : ZMod b, betaLoc b g y ≤ ∑ _y : ZMod b, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => beta_le_one hb g y
      _ = b := by simp [ZMod.card]
  rw [one_div, inv_mul_le_iff₀ hbpos]; linarith

lemma meanBeta_le_Q (hb : Odd b) {g : ℕ} (hg : 0 < g) (hge : ¬ ordTwo b ∣ g) :
    meanBeta b g ≤ 1 - 2 / (3 * ((2 : ℝ) ^ g + 1)) := by
  set S := univ.filter fun y : ZMod b => (2 : ZMod b) ^ g * y = y
  have hS := card_fixed_le hb hge
  have hbpos : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  set Q : ℝ := 2 ^ g
  have hQ : 2 ≤ Q := two_le_two_pow hg
  have hsum : ∑ y : ZMod b, betaLoc b g y ≤ S.card + (b - S.card) * (Q / (Q + 1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun y : ZMod b => (2 : ZMod b) ^ g * y = y)]
    have h1 : ∑ y ∈ S, betaLoc b g y ≤ S.card := by
      calc ∑ y ∈ S, betaLoc b g y ≤ ∑ _y ∈ S, (1 : ℝ) := Finset.sum_le_sum fun y _ => beta_le_one hb g y
        _ = S.card := by simp
    have hc : (univ.filter fun y : ZMod b => ¬ ((2 : ZMod b) ^ g * y = y)).card = b - S.card := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod b)))
        (fun y : ZMod b => (2 : ZMod b) ^ g * y = y)
      rw [Finset.card_univ, ZMod.card] at this
      change S.card + _ = b at this
      omega
    have h2 : ∑ y ∈ univ.filter (fun y : ZMod b => ¬ ((2 : ZMod b) ^ g * y = y)), betaLoc b g y ≤
        ((b - S.card : ℕ) : ℝ) * (Q / (Q + 1)) := by
      calc _ ≤ ∑ _y ∈ univ.filter (fun y : ZMod b => ¬ ((2 : ZMod b) ^ g * y = y)), Q / (Q + 1) :=
            Finset.sum_le_sum fun y hy => by
              simp only [mem_filter, mem_univ, true_and] at hy
              exact beta_le_Q hb hg hy
        _ = _ := by rw [Finset.sum_const, hc, nsmul_eq_mul]
    have hle : S.card ≤ b := by have := card_le_univ S; rwa [ZMod.card] at this
    rw [Nat.cast_sub hle] at h2
    linarith
  have hS' : (3 : ℝ) * S.card ≤ b := by
    have h3 : ((3 * S.card : ℕ) : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hS
    push_cast at h3
    exact h3
  unfold meanBeta
  rw [one_div, inv_mul_le_iff₀ hbpos]
  have hQ1 : 0 < Q + 1 := by linarith
  have key : (S.card : ℝ) + (b - S.card) * (Q / (Q + 1)) = b - (b - S.card) / (Q + 1) := by
    field_simp <;> ring
  rw [key] at hsum
  have : (b : ℝ) * (2 / (3 * (Q + 1))) ≤ (b - S.card) / (Q + 1) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) hQ1]
    nlinarith
  nlinarith

lemma meanBeta_le_unit (hb : Odd b) {g : ℕ} (hg : 0 < g) (hge : g ∣ ordTwo b) :
    meanBeta b g ≤ 1 - (Nat.totient b / (b : ℝ)) * ((((ordTwo b / g : ℕ) : ℝ) - 1) / b) := by
  set U := univ.filter fun y : ZMod b => Nat.Coprime y.val b
  have hbpos : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  set x : ℝ := (((ordTwo b / g : ℕ) : ℝ) - 1) / b
  have hsum : ∑ y : ZMod b, betaLoc b g y ≤ U.card * (1 - x) + (b - U.card) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun y : ZMod b => Nat.Coprime y.val b)]
    have h1 : ∑ y ∈ U, betaLoc b g y ≤ U.card * (1 - x) := by
      calc ∑ y ∈ U, betaLoc b g y ≤ ∑ _y ∈ U, (1 - x) := Finset.sum_le_sum fun y hy => by
            simp only [U, mem_filter, mem_univ, true_and] at hy
            exact beta_le_unit hb hg hge hy
        _ = U.card * (1 - x) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (univ.filter fun y : ZMod b => ¬ Nat.Coprime y.val b).card = b - U.card := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod b)))
        (fun y : ZMod b => Nat.Coprime y.val b)
      rw [Finset.card_univ, ZMod.card] at this
      change U.card + _ = b at this
      omega
    have h2 : ∑ y ∈ univ.filter (fun y : ZMod b => ¬ Nat.Coprime y.val b), betaLoc b g y ≤
        ((b - U.card : ℕ) : ℝ) := by
      calc _ ≤ ∑ _y ∈ univ.filter (fun y : ZMod b => ¬ Nat.Coprime y.val b), (1 : ℝ) :=
            Finset.sum_le_sum fun y _ => beta_le_one hb g y
        _ = _ := by rw [Finset.sum_const, hc, nsmul_eq_mul, mul_one]
    have hle : U.card ≤ b := by have := card_le_univ U; rwa [ZMod.card] at this
    rw [Nat.cast_sub hle] at h2
    linarith
  have hU : (U.card : ℝ) = Nat.totient b := by rw [card_coprime_eq_totient]
  rw [hU] at hsum
  unfold meanBeta
  rw [one_div, inv_mul_le_iff₀ hbpos]
  have : (b : ℝ) * (1 - (Nat.totient b / (b : ℝ)) * x) = (Nat.totient b) * (1 - x) + (b - Nat.totient b) := by
    field_simp <;> ring
  rw [this]; exact hsum

end LocalEst

/-! ## The exponential bound -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exponent of Theorem 2(c). -/
def necExp (b : ι → ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => gFac b i < ordTwo (b i)),
    max (2 / (3 * ((2 : ℝ) ^ gFac b i + 1)))
      ((Nat.totient (b i) / (b i : ℝ)) * ((((ordTwo (b i) / gFac b i : ℕ) : ℝ) - 1) / b i))

lemma gFac_pos (b : ι → ℕ) (hodd : Odd (∏ i, b i)) [NeZero (∏ i, b i)] (i : ι) : 0 < gFac b i := by
  haveI := ne_zero_of_prod b i
  exact Nat.gcd_pos_of_pos_left _ (ordTwo_pos (odd_of_prod b hodd i))

lemma gFac_dvd (b : ι → ℕ) (i : ι) : gFac b i ∣ ordTwo (b i) := Nat.gcd_dvd_left _ _

lemma prod_meanBeta_le (b : ι → ℕ) (hodd : Odd (∏ i, b i)) [NeZero (∏ i, b i)] [∀ i, NeZero (b i)] :
    ∏ i, meanBeta (b i) (gFac b i) ≤ Real.exp (-necExp b) := by
  have hloc : ∀ i, meanBeta (b i) (gFac b i) ≤ Real.exp (-(if gFac b i < ordTwo (b i) then
      max (2 / (3 * ((2 : ℝ) ^ gFac b i + 1)))
        ((Nat.totient (b i) / (b i : ℝ)) * ((((ordTwo (b i) / gFac b i : ℕ) : ℝ) - 1) / b i))
      else 0)) := by
    intro i
    have hbi := odd_of_prod b hodd i
    have hg := gFac_pos b hodd i
    split_ifs with hlt
    · have hnd : ¬ ordTwo (b i) ∣ gFac b i := fun h => absurd (Nat.le_of_dvd hg h) (by omega)
      have h1 := meanBeta_le_Q hbi hg hnd
      have h2 := meanBeta_le_unit hbi hg (gFac_dvd b i)
      have h3 : meanBeta (b i) (gFac b i) ≤ 1 - max (2 / (3 * ((2 : ℝ) ^ gFac b i + 1)))
          ((Nat.totient (b i) / (b i : ℝ)) * ((((ordTwo (b i) / gFac b i : ℕ) : ℝ) - 1) / b i)) := by
        rcases le_total (2 / (3 * ((2 : ℝ) ^ gFac b i + 1)))
          ((Nat.totient (b i) / (b i : ℝ)) * ((((ordTwo (b i) / gFac b i : ℕ) : ℝ) - 1) / b i)) with h | h
        · rw [max_eq_right h]; exact h2
        · rw [max_eq_left h]; exact h1
      refine h3.trans ?_
      have := Real.add_one_le_exp (-max (2 / (3 * ((2 : ℝ) ^ gFac b i + 1)))
          ((Nat.totient (b i) / (b i : ℝ)) * ((((ordTwo (b i) / gFac b i : ℕ) : ℝ) - 1) / b i)))
      linarith
    · rw [neg_zero, Real.exp_zero]; exact meanBeta_le_one hbi _
  calc ∏ i, meanBeta (b i) (gFac b i) ≤ ∏ i, Real.exp (-(if gFac b i < ordTwo (b i) then
      max (2 / (3 * ((2 : ℝ) ^ gFac b i + 1)))
        ((Nat.totient (b i) / (b i : ℝ)) * ((((ordTwo (b i) / gFac b i : ℕ) : ℝ) - 1) / b i))
      else 0)) :=
        Finset.prod_le_prod₀ (fun i _ => meanBeta_nonneg _) fun i _ => hloc i
    _ = Real.exp (-necExp b) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib, necExp, Finset.sum_filter]

/-- `Rδ ≤ ∏ E[β_i]` for odd length (Theorem 2(b) at `θ = 1`). -/
lemma rate_relDist_le_prod (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) [NeZero (∏ i, b i)] [∀ i, NeZero (b i)]
    (hodd : Odd (∏ i, b i)) (D : CyclicCode (∏ i, b i)) :
    D.rate * D.relDist ≤ ∏ i, meanBeta (b i) (gFac b i) := by
  have h1 := moment_bound_avg b hcop hodd D (θ := 1) one_pos
  have h2 := moment_avg_le_prod b hcop (θ := 1) one_pos
  simp only [Real.rpow_one] at h1 h2
  exact h1.trans h2

/-- **Theorem 2(c).** -/
theorem exp_bound {N : ℕ} [NeZero N] (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b))
    (hodd : Odd (∏ i, b i)) {a : ℕ} (hN : N = 2 ^ a * ∏ i, b i)
    (C : CyclicCode N) (hC : C.IsNonzero) :
    C.rate * C.relDist ≤ Real.exp (-necExp b) := by
  subst hN
  haveI : NeZero (∏ i, b i) := ⟨fun h => NeZero.ne (2 ^ a * ∏ i, b i) (by rw [h, mul_zero])⟩
  haveI : ∀ i, NeZero (b i) := ne_zero_of_prod b
  obtain ⟨hD, hR, hδ⟩ := odd_reduction C hC
  have h1 : C.rate * C.relDist ≤ (oddCode C).rate * (oddCode C).relDist :=
    mul_le_mul hR hδ C.relDist_nonneg (C.rate_nonneg.trans hR)
  exact h1.trans ((rate_relDist_le_prod b hcop hodd _).trans (prod_meanBeta_le b hodd))

/-- **Theorem 2(c), necessary condition**: if `Rδ ≥ κ > 0` then the order-coupling sum is at most
`(3/2) log(1/κ)`. -/
theorem nec_cond {N : ℕ} [NeZero N] (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b))
    (hodd : Odd (∏ i, b i)) {a : ℕ} (hN : N = 2 ^ a * ∏ i, b i)
    (C : CyclicCode N) (hC : C.IsNonzero) {κ : ℝ} (hκ : 0 < κ)
    (hRδ : κ ≤ C.rate * C.relDist) :
    ∑ i ∈ univ.filter (fun i => gFac b i < ordTwo (b i)),
      max (1 / ((2 : ℝ) ^ gFac b i + 1))
        ((Nat.totient (b i) / (b i : ℝ)) * ((((ordTwo (b i) / gFac b i : ℕ) : ℝ) - 1) / b i)) ≤
      3 / 2 * Real.log (1 / κ) := by
  have h1 := hRδ.trans (exp_bound b hcop hodd hN C hC)
  have h2 : necExp b ≤ Real.log (1 / κ) := by
    rw [one_div, Real.log_inv, le_neg]
    have := Real.log_le_log hκ h1
    rwa [Real.log_exp] at this
  have h3 : ∑ i ∈ univ.filter (fun i => gFac b i < ordTwo (b i)),
      max (1 / ((2 : ℝ) ^ gFac b i + 1))
        ((Nat.totient (b i) / (b i : ℝ)) * ((((ordTwo (b i) / gFac b i : ℕ) : ℝ) - 1) / b i)) ≤
      3 / 2 * necExp b := by
    unfold necExp
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    set x := 1 / ((2 : ℝ) ^ gFac b i + 1)
    set y := (Nat.totient (b i) / (b i : ℝ)) * ((((ordTwo (b i) / gFac b i : ℕ) : ℝ) - 1) / b i)
    have hx : 2 / (3 * ((2 : ℝ) ^ gFac b i + 1)) = 2 / 3 * x := by
      simp only [x]; field_simp <;> ring
    rw [hx]
    have hx0 : 0 ≤ x := by positivity
    rcases le_total x y with h | h
    · rw [max_eq_right h]
      have : y ≤ max (2 / 3 * x) y := le_max_right _ _
      by_cases hy : 0 ≤ y
      · nlinarith
      · nlinarith
    · rw [max_eq_left h]
      have : 2 / 3 * x ≤ max (2 / 3 * x) y := le_max_left _ _
      nlinarith
  linarith

end

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
