import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.Isolation

/-!
# Proposition 2: the equal-order barrier for multi-block product bounds
-/

open Finset

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

noncomputable section
open Classical
open scoped Function

/-! ## (a) the product spectrum -/

/-- `S = ⋃_{x<e} 2^x ({a₁} × A)`. -/
def prodSpec {n₁ n₂ : ℕ} (e : ℕ) (a₁ : ZMod n₁) (A : Finset (ZMod n₂)) :
    Finset (ZMod n₁ × ZMod n₂) :=
  (range e ×ˢ A).image fun p => ((2 : ZMod n₁) ^ p.1 * a₁, (2 : ZMod n₂) ^ p.1 * p.2)

lemma two_pow_cancel {n : ℕ} (hn : Odd n) {x y : ZMod n} (k : ℕ)
    (h : (2 : ZMod n) ^ k * x = 2 ^ k * y) : x = y :=
  ((isUnit_two_zmod hn).pow k).mul_left_cancel h

/-- **Proposition 2(a).** -/
theorem prodSpec_props {n₁ n₂ : ℕ} [NeZero n₁] (hn₁ : Odd n₁) (hn₂ : Odd n₂) {e : ℕ}
    (hn2e : (2 : ZMod n₂) ^ e = 1) (a₁ : ZMod n₁) (ha₁ : ordTwo (tildeB n₁ a₁) = e)
    (A : Finset (ZMod n₂)) :
    (∀ s ∈ prodSpec e a₁ A, ((2 : ZMod n₁) * s.1, (2 : ZMod n₂) * s.2) ∈ prodSpec e a₁ A) ∧
    (prodSpec e a₁ A).card = e * A.card ∧
    (∀ y, (a₁, y) ∈ prodSpec e a₁ A ↔ y ∈ A) := by
  have hper : ∀ x, (2 : ZMod n₁) ^ x * a₁ = a₁ ↔ e ∣ x := fun x => by
    rw [two_pow_mul_eq_self_iff, ha₁]
  have hepos : 0 < e := by
    rw [← ha₁]
    haveI : NeZero (tildeB n₁ a₁) := ⟨(tildeB_pos a₁).ne'⟩
    exact ordTwo_pos (Odd.of_dvd_nat hn₁ (tildeB_dvd n₁ a₁))
  have hpos : ∀ x x', x < e → x' < e → (2 : ZMod n₁) ^ x * a₁ = 2 ^ x' * a₁ → x = x' := by
    intro x x' hx hx' h
    rcases le_total x x' with hle | hle
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      have h2 : (2 : ZMod n₁) ^ x * a₁ = 2 ^ x * (2 ^ d * a₁) := by rw [h]; ring
      have h3 := (hper d).mp (two_pow_cancel hn₁ x h2).symm
      have := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
      omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      have h2 : (2 : ZMod n₁) ^ x' * a₁ = 2 ^ x' * (2 ^ d * a₁) := by rw [← h]; ring
      have h3 := (hper d).mp (two_pow_cancel hn₁ x' h2).symm
      have := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hs
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    rw [mem_range] at hx
    simp only at hx hy
    apply mem_image.mpr
    by_cases hx1 : x + 1 < e
    · refine ⟨(x + 1, y), mem_product.mpr ⟨mem_range.mpr hx1, hy⟩, ?_⟩
      simp only [Prod.mk.injEq]
      constructor <;> ring
    · have hxe : x + 1 = e := by omega
      refine ⟨(0, y), mem_product.mpr ⟨mem_range.mpr hepos, hy⟩, ?_⟩
      have h1 : (2 : ZMod n₁) * (2 ^ x * a₁) = a₁ := by
        rw [← mul_assoc, ← pow_succ', hxe]; exact (hper e).mpr dvd_rfl
      have h2 : (2 : ZMod n₂) * (2 ^ x * y) = y := by
        rw [← mul_assoc, ← pow_succ', hxe, hn2e, one_mul]
      simp only [pow_zero, one_mul]
      rw [h1, h2]
  · unfold prodSpec
    rw [card_image_of_injOn, card_product, card_range]
    rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hxy hxy'
    simp only [Prod.mk.injEq] at h
    have hxx := hpos x x' hxy.1 hxy'.1 h.1
    subst hxx
    have hyy := two_pow_cancel hn₂ x h.2
    rw [hyy]
  · intro y
    constructor
    · intro hy
      obtain ⟨⟨x, y'⟩, hxy, he⟩ := mem_image.mp hy
      obtain ⟨hx, hy'⟩ := mem_product.mp hxy
      rw [mem_range] at hx
      simp only [Prod.mk.injEq] at he
      have hx0 : x = 0 := Nat.eq_zero_of_dvd_of_lt ((hper x).mp he.1) hx
      subst hx0
      simp only [pow_zero, one_mul] at he
      rw [← he.2]; exact hy'
    · intro hy
      exact mem_image.mpr ⟨(0, y), mem_product.mpr ⟨mem_range.mpr hepos, hy⟩, by simp⟩

/-! ## (b) the cofactor-dominated factor is trivial -/

/-- If `ord_b(2) ∣ g`, then `β(a) = 1` for every `a`. -/
lemma betaLoc_eq_one {b : ℕ} [NeZero b] (hb : Odd b) {g : ℕ} (hg : ordTwo b ∣ g) (a : ZMod b) :
    betaLoc b g a = 1 := by
  haveI : NeZero (tildeB b a) := ⟨(tildeB_pos a).ne'⟩
  have hu : ordTwo (tildeB b a) ∣ g := (ordTwo_dvd_of_dvd (tildeB_dvd b a)).trans hg
  have hh : hLoc b g a = ordTwo (tildeB b a) := Nat.gcd_eq_right hu
  have hupos : 0 < ordTwo (tildeB b a) := ordTwo_pos (Odd.of_dvd_nat hb (tildeB_dvd b a))
  have hr : rLoc b g a = 1 := by unfold rLoc; rw [hh, Nat.div_self hupos]
  unfold betaLoc
  rw [hr]
  have hmin : minFloor (tildeB b a) 1 (2 ^ hLoc b g a) = tildeB b a := by
    obtain ⟨ℓ, hℓ, he⟩ := exists_minFloor (p := tildeB b a) (q := 2 ^ hLoc b g a) one_pos
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    rw [← he]
    unfold plotkinVal
    have hq : (1 : ℝ) - 1 / ((2 ^ hLoc b g a : ℕ) : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ ((2 ^ hLoc b g a : ℕ) : ℝ) := by
        push_cast; exact two_le_two_pow (by rw [hh]; exact hupos)
      have : 1 / ((2 ^ hLoc b g a : ℕ) : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    simp only [Nat.sub_zero, pow_one]
    rw [mul_div_assoc, div_self hq, mul_one, Nat.floor_natCast]
  rw [hmin, div_self]
  exact_mod_cast (tildeB_pos a).ne'

/-- **Proposition 2(b).** -/
theorem equal_order_b {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℕ) [NeZero (∏ j, b j)]
    (hodd : Odd (∏ j, b j)) (i : ι) (hdvd : ordTwo (b i) ∣ ordTwo ((∏ j, b j) / b i))
    (a : ZMod (b i)) :
    haveI := ne_zero_of_prod b i; betaLoc (b i) (gFac b i) a = 1 := by
  haveI := ne_zero_of_prod b i
  apply betaLoc_eq_one (odd_of_prod b hodd i)
  unfold gFac
  rw [Nat.gcd_eq_left hdvd]

/-! ## (c) equal-order lengths -/

lemma ordTwo_eq_of_equal_order {n e : ℕ} (hn : n ∣ 2 ^ e - 1)
    (hp : ∀ p, p.Prime → p ∣ n → ordTwo p = e) {d : ℕ} (hd : d ∣ n) (hd1 : d ≠ 1) :
    ordTwo d = e := by
  apply Nat.dvd_antisymm
  · exact ordTwo_dvd_of_dvd_two_pow_sub_one (hd.trans hn)
  · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
    rw [← hp q hq (hqd.trans hd)]
    exact ordTwo_dvd_of_dvd hqd

/-- **Proposition 2(c), multi-block part.** -/
theorem equal_order_multi {n e : ℕ} (hn : n ∣ 2 ^ e - 1)
    (hp : ∀ p, p.Prime → p ∣ n → ordTwo p = e)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℕ) (hprod : ∏ j, b j = n)
    (hb : ∀ j, 1 < b j) (hs : 2 ≤ Fintype.card ι) [NeZero (∏ j, b j)] (hodd : Odd (∏ j, b j))
    (i : ι) :
    ordTwo (b i) = e ∧ gFac b i = e ∧
      (haveI := ne_zero_of_prod b i; meanBeta (b i) (gFac b i) = 1) := by
  have hbi : b i ∣ n := hprod ▸ Finset.dvd_prod_of_mem b (mem_univ i)
  have h1 := ordTwo_eq_of_equal_order hn hp hbi (hb i).ne'
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
    by_contra h
    push_neg at h
    have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => (h x).trans (h y).symm
    omega
  have hbpos : 0 < b i := by have := hb i; omega
  have hcof : (∏ k, b k) / b i ∣ n :=
    hprod ▸ Nat.div_dvd_of_dvd (Finset.dvd_prod_of_mem b (mem_univ i))
  have hcof1 : (∏ k, b k) / b i ≠ 1 := by
    rw [prod_div_eq_prod_erase b i hbpos]
    intro h1'
    have h3 : b j ∣ ∏ k ∈ univ.erase i, b k :=
      Finset.dvd_prod_of_mem b (mem_erase.mpr ⟨hj, mem_univ j⟩)
    rw [h1'] at h3
    have := hb j
    have := Nat.le_of_dvd one_pos h3
    omega
  have h2 := ordTwo_eq_of_equal_order hn hp hcof hcof1
  have hg : gFac b i = e := by unfold gFac; rw [h1, h2, Nat.gcd_self]
  refine ⟨h1, hg, ?_⟩
  haveI := ne_zero_of_prod b i
  have hbo := odd_of_prod b hodd i
  unfold meanBeta
  have hall : ∀ y : ZMod (b i), betaLoc (b i) (gFac b i) y = 1 :=
    fun y => betaLoc_eq_one hbo (by rw [hg, h1]) y
  simp only [hall, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have : (b i : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (b i))
  field_simp

/-- `∏ (1 - x_i) ≥ 1 - ∑ x_i` for `x_i ∈ [0, 1]`. -/
lemma one_sub_sum_le_prod {α : Type*} (s : Finset α) (x : α → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) : 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi))
      (fun i hi => h1 i (mem_insert_of_mem hi))
    have ha0 := h0 a (mem_insert_self a s)
    have ha1 := h1 a (mem_insert_self a s)
    have hS : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    have hP : 0 ≤ ∏ i ∈ s, (1 - x i) :=
      Finset.prod_nonneg fun i hi => by have := h1 i (mem_insert_of_mem hi); linarith
    nlinarith

/-- Lower bound on the local factor at a unit for `g = 1`: `β(a) ≥ 1/2 - e/(2n)`. -/
lemma betaLoc_unit_ge {n : ℕ} [NeZero n] (hn : Odd n) {a : ZMod n} (ha : Nat.Coprime a.val n) :
    (1 : ℝ) / 2 - ordTwo n / (2 * n) ≤ betaLoc n 1 a := by
  have ht : tildeB n a = n := tildeB_of_coprime ha
  have hh : hLoc n 1 a = 1 := by unfold hLoc; exact Nat.gcd_one_left _
  have hr : rLoc n 1 a = ordTwo n := by unfold rLoc; rw [hh, ht, Nat.div_one]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he : 0 < ordTwo n := ordTwo_pos hn
  unfold betaLoc
  rw [hr, hh, ht]
  obtain ⟨ℓ, hℓ, hmin⟩ := exists_minFloor (p := n) (q := 2 ^ 1) he
  rw [← hmin]
  have hfl : (n - ℓ) / 2 ≤ plotkinVal n (ordTwo n) (2 ^ 1) ℓ := by
    unfold plotkinVal
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    apply Nat.floor_le_floor
    push_cast
    have hden : (0 : ℝ) < 1 - 1 / (2 : ℝ) ^ (ordTwo n - ℓ) := by
      have : (2 : ℝ) ≤ 2 ^ (ordTwo n - ℓ) := two_le_two_pow (by omega)
      have : 1 / (2 : ℝ) ^ (ordTwo n - ℓ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have hden1 : 1 - 1 / (2 : ℝ) ^ (ordTwo n - ℓ) ≤ 1 := by
      have : 0 ≤ 1 / (2 : ℝ) ^ (ordTwo n - ℓ) := by positivity
      linarith
    rw [le_div_iff₀ hden]
    have hnl : (0 : ℝ) ≤ ((n - ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hen : ordTwo n ≤ n := ordTwo_le hn
  have hfl2 : ((n : ℝ) - ordTwo n) / 2 ≤ (plotkinVal n (ordTwo n) (2 ^ 1) ℓ : ℝ) := by
    have h3 : n - ordTwo n ≤ 2 * ((n - ℓ) / 2) := by omega
    have h4 : ((n - ordTwo n : ℕ) : ℝ) ≤ 2 * (((n - ℓ) / 2 : ℕ) : ℝ) := by exact_mod_cast h3
    have h5 : (((n - ℓ) / 2 : ℕ) : ℝ) ≤ (plotkinVal n (ordTwo n) (2 ^ 1) ℓ : ℝ) := by
      exact_mod_cast hfl
    have h6 : ((n - ordTwo n : ℕ) : ℝ) = n - ordTwo n := by rw [Nat.cast_sub hen]
    linarith
  rw [le_div_iff₀ hnpos]
  have : ((1 : ℝ) / 2 - ordTwo n / (2 * n)) * n = (n - ordTwo n) / 2 := by field_simp <;> ring
  rw [this]
  exact hfl2

lemma tildeB_ne_one {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) : tildeB n a ≠ 1 := by
  intro h
  apply ha
  unfold tildeB at h
  have hg := Nat.eq_of_dvd_of_div_eq_one (Nat.gcd_dvd_right a.val n) h
  have hd : n ∣ a.val := by
    have := Nat.gcd_dvd_left a.val n
    rwa [hg] at this
  rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]
  exact hd

lemma two_le_ordTwo {t : ℕ} [NeZero t] (ht : Odd t) (ht1 : t ≠ 1) : 2 ≤ ordTwo t := by
  have hpos := ordTwo_pos ht
  by_contra hlt
  have h1' : ordTwo t = 1 := by omega
  have h2 : (2 : ZMod t) ^ 1 = 1 := ordTwo_dvd_iff.mp (by rw [h1'])
  have h3 : ((1 : ℕ) : ZMod t) = 0 := by
    have : (2 : ZMod t) - 1 = 0 := by rw [← pow_one (2 : ZMod t), h2, sub_self]
    rw [Nat.cast_one]
    linear_combination this
  rw [ZMod.natCast_eq_zero_iff] at h3
  exact ht1 (Nat.dvd_one.mp h3)

/-- Upper bound on the local factor for `g = 1` at `a ≠ 0` (`n` odd): `β(a) ≤ 2/3`. -/
lemma betaLoc_one_le {n : ℕ} [NeZero n] (hn : Odd n) {a : ZMod n} (ha : a ≠ 0) :
    betaLoc n 1 a ≤ 2 / 3 := by
  have h1 := beta_le_ratio hn 1 a
  have hh : hLoc n 1 a = 1 := by unfold hLoc; exact Nat.gcd_one_left _
  rw [hh] at h1
  have hr : 2 ≤ rLoc n 1 a := by
    unfold rLoc; rw [hh, Nat.div_one]
    haveI : NeZero (tildeB n a) := ⟨(tildeB_pos a).ne'⟩
    exact two_le_ordTwo (Odd.of_dvd_nat hn (tildeB_dvd n a)) (tildeB_ne_one ha)
  refine h1.trans ?_
  have hp : (4 : ℝ) ≤ ((2 : ℝ) ^ 1) ^ rLoc n 1 a := by
    rw [pow_one]
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ rLoc n 1 a := pow_le_pow_right₀ (by norm_num) hr
  have : 1 / ((2 : ℝ) ^ 1) ^ rLoc n 1 a ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hp
  have hden : (3 : ℝ) / 4 ≤ 1 - 1 / ((2 : ℝ) ^ 1) ^ rLoc n 1 a := by linarith
  rw [div_le_iff₀ (by linarith)]
  norm_num at hden ⊢
  nlinarith

/-- **Proposition 2(c), single-block part.** -/
theorem equal_order_single {n e : ℕ} [NeZero n] (hn : n ∣ 2 ^ e - 1) (hodd : Odd n)
    (hcomp : 1 < n ∧ ¬ n.Prime) (hp : ∀ p, p.Prime → p ∣ n → ordTwo p = e) :
    (1 : ℝ) / 9 < (1 - 1 / Real.logb 2 (e + 1)) * (1 / 2 - e / (2 * n)) ∧
    (1 - 1 / Real.logb 2 (e + 1)) * (1 / 2 - e / (2 * n)) ≤ meanBeta n 1 ∧
    meanBeta n 1 ≤ 2 / 3 + 1 / (3 * n) := by
  have hn1 : n ≠ 1 := by omega
  have hord : ordTwo n = e := ordTwo_eq_of_equal_order hn hp dvd_rfl hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  -- every prime factor is `≥ e + 1`
  have hpge : ∀ p, p.Prime → p ∣ n → e + 1 ≤ p := by
    intro p hpp hpn
    have hp2 : p ≠ 2 := by
      rintro rfl; exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpn)
    have h1 := ordTwo_dvd_sub_one hpp hp2
    rw [hp p hpp hpn] at h1
    have h2 := hpp.two_le
    have := Nat.le_of_dvd (by omega) h1
    omega
  -- `e ≥ 2`
  have he2 : 2 ≤ e := by
    have hm := Nat.minFac_prime hn1
    have hmd := Nat.minFac_dvd n
    have hp2 : n.minFac ≠ 2 := by
      intro h; rw [h] at hmd; exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hmd)
    have h3 := lt_two_pow_ordTwo hm hp2
    rw [hp _ hm hmd] at h3
    have h4 : 3 ≤ n.minFac := by have := hm.two_le; omega
    by_contra hlt
    interval_cases e <;> norm_num at h3 <;> omega
  -- `n ≥ (e+1)^2`
  have hnsq : (e + 1) ^ 2 ≤ n := by
    set p := n.minFac
    have hpp := Nat.minFac_prime hn1
    have hpd := Nat.minFac_dvd n
    obtain ⟨k, hk⟩ := hpd
    have hk1 : k ≠ 1 := by
      rintro rfl; rw [mul_one] at hk; exact hcomp.2 (hk ▸ hpp)
    have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact NeZero.ne n hk
    have hq := Nat.minFac_prime hk1
    have hqd : k.minFac ∣ n := (Nat.minFac_dvd k).trans (Dvd.intro_left _ hk.symm)
    have h1 := hpge p hpp (Nat.minFac_dvd n)
    have h2 := hpge _ hq hqd
    have h3 : k.minFac ≤ k := Nat.minFac_le (Nat.pos_of_ne_zero hk0)
    rw [hk, pow_two]
    exact Nat.mul_le_mul h1 (h2.trans h3)
  have h2e : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn2e : n < 2 ^ e := by
    have := Nat.le_of_dvd (by omega) hn
    omega
  -- the two factors
  set A : ℝ := 1 - 1 / Real.logb 2 (e + 1) with hA
  set Bf : ℝ := 1 / 2 - e / (2 * n) with hB
  have hB79 : (7 : ℝ) / 18 ≤ Bf := by
    have h9 : 9 * e ≤ 2 * n := by nlinarith
    have : (e : ℝ) / (2 * n) ≤ 1 / 9 := by
      rw [div_le_iff₀ (by positivity)]
      have : (9 * e : ℝ) ≤ 2 * n := by exact_mod_cast h9
      linarith
    rw [hB]; linarith
  have hlog3 : (7 : ℝ) / 5 < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    have : (2 : ℝ) ^ ((7 : ℝ) / 5) < 3 := by
      have h1 : ((2 : ℝ) ^ ((7 : ℝ) / 5)) ^ (5 : ℕ) = 128 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      by_contra hge
      push_neg at hge
      have : (3 : ℝ) ^ 5 ≤ ((2 : ℝ) ^ ((7 : ℝ) / 5)) ^ 5 :=
        pow_le_pow_left₀ (by norm_num) hge 5
      rw [h1] at this; norm_num at this
    exact this
  have hlogmono : Real.logb 2 3 ≤ Real.logb 2 (e + 1) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
    have : (2 : ℝ) ≤ e := by exact_mod_cast he2
    linarith
  have hlogpos : 0 < Real.logb 2 (e + 1) := by linarith
  have hA27 : (2 : ℝ) / 7 < A := by
    rw [hA]
    have : 1 / Real.logb 2 (e + 1) < 5 / 7 := by
      rw [div_lt_iff₀ hlogpos]; linarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- `1/9 < A B`
    have : (2 : ℝ) / 7 * (7 / 18) < A * Bf := by
      apply mul_lt_mul hA27 hB79 (by norm_num) (by linarith)
    norm_num at this ⊢; linarith
  · -- lower bound
    set U := univ.filter fun y : ZMod n => Nat.Coprime y.val n
    have hU : U.card = Nat.totient n := card_coprime_eq_totient
    have hBnn : 0 ≤ Bf := by linarith
    -- `φ(n)/n ≥ A`
    have hphi : A ≤ (Nat.totient n : ℝ) / n := by
      have h1 := Nat.totient_eq_mul_prod_factors n
      have h2 : (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
        have := congrArg (fun q : ℚ => (q : ℝ)) h1
        push_cast at this
        exact this
      rw [h2, mul_div_cancel_left₀ _ hnpos.ne']
      set ω := n.primeFactors.card
      have hfac : ∀ p ∈ n.primeFactors, e + 1 ≤ p := fun p hp =>
        hpge p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      have hsum : ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ ≤ ω / (e + 1) := by
        calc ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ ≤ ∑ _p ∈ n.primeFactors, (1 : ℝ) / (e + 1) := by
              apply Finset.sum_le_sum
              intro p hp
              rw [← one_div]
              apply one_div_le_one_div_of_le (by positivity)
              exact_mod_cast hfac p hp
          _ = ω / (e + 1) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hprod := one_sub_sum_le_prod n.primeFactors (fun p => (p : ℝ)⁻¹)
        (fun p _ => by positivity)
        (fun p hp => by
          have := (Nat.prime_of_mem_primeFactors hp).one_lt
          rw [inv_le_one₀ (by positivity)]; exact_mod_cast this.le)
      -- `ω log₂(e+1) ≤ e`
      have hpow : (e + 1) ^ ω < 2 ^ e := by
        calc (e + 1) ^ ω ≤ ∏ p ∈ n.primeFactors, p := Finset.pow_card_le_prod _ _ _ hfac
          _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) (Nat.prod_primeFactors_dvd n)
          _ < 2 ^ e := hn2e
      have hpowR : ((e : ℝ) + 1) ^ ω < 2 ^ e := by exact_mod_cast hpow
      have hω : (ω : ℝ) * Real.logb 2 (e + 1) ≤ e + 1 := by
        have h3 : Real.logb 2 (((e : ℝ) + 1) ^ ω) < Real.logb 2 ((2 : ℝ) ^ e) :=
          Real.logb_lt_logb (by norm_num) (by positivity) hpowR
        rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h3
        linarith
      have hωe : (ω : ℝ) / (e + 1) ≤ 1 / Real.logb 2 (e + 1) := by
        rw [div_le_div_iff₀ (by positivity) hlogpos]; linarith
      rw [hA]
      linarith
    unfold meanBeta
    have hsub : ∑ y ∈ U, betaLoc n 1 y ≤ ∑ y : ZMod n, betaLoc n 1 y :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun y _ _ => betaLoc_nonneg _ _ _)
    have hUb : (Nat.totient n : ℝ) * Bf ≤ ∑ y ∈ U, betaLoc n 1 y := by
      calc (Nat.totient n : ℝ) * Bf = ∑ _y ∈ U, Bf := by
            rw [Finset.sum_const, nsmul_eq_mul, hU]
        _ ≤ ∑ y ∈ U, betaLoc n 1 y := by
            apply Finset.sum_le_sum
            intro y hy
            have hy' : Nat.Coprime y.val n := (mem_filter.mp hy).2
            have := betaLoc_unit_ge hodd hy'
            rw [hord] at this
            exact this
    calc A * Bf ≤ (Nat.totient n : ℝ) / n * Bf := mul_le_mul_of_nonneg_right hphi hBnn
      _ = 1 / (n : ℝ) * ((Nat.totient n : ℝ) * Bf) := by ring
      _ ≤ 1 / (n : ℝ) * ∑ y : ZMod n, betaLoc n 1 y :=
          mul_le_mul_of_nonneg_left (hUb.trans hsub) (by positivity)
  · -- upper bound
    unfold meanBeta
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod n))]
    have h0 := beta_le_one hodd 1 (0 : ZMod n)
    have hsum : ∑ y ∈ univ.erase (0 : ZMod n), betaLoc n 1 y ≤ ((n : ℝ) - 1) * (2 / 3) := by
      calc ∑ y ∈ univ.erase (0 : ZMod n), betaLoc n 1 y
          ≤ ∑ _y ∈ univ.erase (0 : ZMod n), (2 : ℝ) / 3 :=
            Finset.sum_le_sum fun y hy => betaLoc_one_le hodd (ne_of_mem_erase hy)
        _ = ((n : ℝ) - 1) * (2 / 3) := by
            rw [Finset.sum_const, card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card,
              nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    calc 1 / (n : ℝ) * (betaLoc n 1 0 + ∑ y ∈ univ.erase (0 : ZMod n), betaLoc n 1 y)
        ≤ 1 / (n : ℝ) * (1 + ((n : ℝ) - 1) * (2 / 3)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ = 2 / 3 + 1 / (3 * n) := by field_simp <;> ring

end

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
