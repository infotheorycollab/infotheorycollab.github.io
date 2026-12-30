import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.InnerCode
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.OuterCode

/-! # Achievability of `min(J_W(P), A(G_W, P))` -/

open scoped BigOperators
open Classical Filter InfoTheory InfoTheory.Bridge InfoTheory.Problems.AvcDeterministicMaximalError

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]

/-- A code on any finite index set of channel uses extends to every longer block. -/
lemma code_padding [Nonempty X] (W : AVC S X Y) {ι : Type*} [Fintype ι] [DecidableEq ι] {n L : ℕ}
    (hn : Fintype.card ι ≤ n) {ε : ℝ} (enc : Fin L → ι → X) (dec : (ι → Y) → Fin L)
    (h : ∀ j s, ∑ y, (if dec y ≠ j then outLaw W (enc j) s y else 0) ≤ ε) :
    ∃ (enc' : Fin L → Fin n → X) (dec' : (Fin n → Y) → Fin L),
      ∀ j s, avcMsgStateError W n L enc' dec' j s ≤ ε := by
  have hcard : Fintype.card (ι ⊕ Fin (n - Fintype.card ι)) = Fintype.card (Fin n) := by
    simp; omega
  let f : ι ⊕ Fin (n - Fintype.card ι) ≃ Fin n := Fintype.equivOfCardEq hcard
  let x₀ : X := Classical.arbitrary X
  refine ⟨fun j i => Sum.elim (enc j) (fun _ => x₀) (f.symm i),
    fun y => dec fun k => y (f (Sum.inl k)), fun j s => ?_⟩
  refine le_trans (le_of_eq ?_) (h j fun k => s (f (Sum.inl k)))
  unfold avcMsgStateError
  rw [← (Equiv.arrowCongr f (Equiv.refl Y)).sum_comp,
    ← (Equiv.sumArrowEquivProdArrow ι (Fin (n - Fintype.card ι)) Y).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsplit : ∀ z : Fin (n - Fintype.card ι) → Y,
      ∏ i, (W (s i)).trans (Sum.elim (enc j) (fun _ => x₀) (f.symm i))
        ((Equiv.arrowCongr f (Equiv.refl Y))
          ((Equiv.sumArrowEquivProdArrow ι (Fin (n - Fintype.card ι)) Y).symm (y, z)) i) =
      outLaw W (enc j) (fun k => s (f (Sum.inl k))) y *
        outLaw W (fun _ => x₀) (fun k => s (f (Sum.inr k))) z := by
    intro z
    rw [← f.prod_comp, Fintype.prod_sum_type]
    simp [outLaw, Equiv.sumArrowEquivProdArrow, Equiv.arrowCongr]
  have hdec : ∀ z : Fin (n - Fintype.card ι) → Y,
      (fun k => (Equiv.arrowCongr f (Equiv.refl Y))
        ((Equiv.sumArrowEquivProdArrow ι (Fin (n - Fintype.card ι)) Y).symm (y, z))
          (f (Sum.inl k))) = y := by
    intro z; funext k; simp [Equiv.sumArrowEquivProdArrow, Equiv.arrowCongr]
  simp only [hsplit, hdec]
  by_cases hd : dec y = j
  · simp [hd]
  · simp only [hd, ne_eq, not_false_eq_true, ite_true]
    rw [← Finset.mul_sum, outLaw_sum, mul_one]

lemma eventually_error_small {a c₁ c₂ ε : ℝ} (ha : 0 ≤ a) (h1 : 0 < c₁) (h2 : 0 < c₂)
    (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, Real.exp (-(c₁ * N)) +
      (N * a + 2) * (1 / (N : ℝ) ^ 2 + Real.exp (-(c₂ * N))) ≤ ε := by
  have e1 := eventually_poly_le_exp (3 / ε) 0 h1
  have e2 := eventually_poly_le_exp (3 * (a + 2) / ε) 1 h2
  have e3 : ∀ᶠ N : ℕ in atTop, 3 * (a + 2) / ε ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [e1, e2, e3, eventually_gt_atTop 0] with N g1 g2 g3 hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have t1 : Real.exp (-(c₁ * N)) ≤ ε / 3 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    simpa using g1
  have t2 : (N * a + 2) * (1 / (N : ℝ) ^ 2) ≤ ε / 3 := by
    have g3' : 3 * (a + 2) ≤ N * ε := by rwa [div_le_iff₀ hε] at g3
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left g3' (by linarith : (0 : ℝ) ≤ N)]
  have t3 : (N * a + 2) * Real.exp (-(c₂ * N)) ≤ ε / 3 := by
    rw [pow_one] at g2
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have g2' : 3 * (a + 2) * (N + 1) ≤ ε * Real.exp (c₂ * N) := by
      have := mul_le_mul_of_nonneg_left g2 hε.le
      calc 3 * (a + 2) * (N + 1) = ε * (3 * (a + 2) / ε * (N + 1)) := by field_simp
        _ ≤ _ := this
    nlinarith
  rw [mul_add]
  linarith

lemma exp_floor_pow_le {M : ℕ} (hM : 1 ≤ M) {a : ℝ} (ha : 0 ≤ a) :
    (M : ℝ) ^ ⌊a⌋₊ ≤ Real.exp (a * Real.log M) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  calc (M : ℝ) ^ ⌊a⌋₊ = Real.exp (⌊a⌋₊ * Real.log M) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    _ ≤ _ := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.floor_le ha) (Real.log_nonneg hM'))

/-- Outer-code size condition once the net exponent is positive. -/
lemma eventually_size {M l : ℕ} (hM : 1 ≤ M) (hl : 1 ≤ l) {δ β ρ : ℝ} (hδ : 0 ≤ δ) (hβ : 0 ≤ β)
    (hρ : 0 ≤ ρ)
    (hpos : ρ + 2 + Real.log l + (2 * δ + β) * Real.log M < Real.log M) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, (L : ℝ) ≤ Real.exp ((N + 1) * ρ) →
      L * (N ^ 2 * (2 ^ N * l ^ N * M ^ ⌊2 * δ * N⌋₊)) * (2 ^ N * M ^ ⌊β * N⌋₊) ≤ M ^ N := by
  have h := eventually_poly_le_exp (Real.exp ρ) 2
    (κ := Real.log M - (ρ + 2 + Real.log l + (2 * δ + β) * Real.log M)) (by linarith)
  filter_upwards [h] with N hN L hL
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have two : (2 : ℝ) ^ N ≤ Real.exp N := by
    calc (2 : ℝ) ^ N ≤ (Real.exp 1) ^ N := by
          gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = _ := by rw [← Real.exp_nat_mul, mul_one]
  have hlN : (l : ℝ) ^ N = Real.exp (N * Real.log l) := by
    rw [Real.exp_nat_mul, Real.exp_log hl']
  have hMN : (M : ℝ) ^ N = Real.exp (N * Real.log M) := by
    rw [Real.exp_nat_mul, Real.exp_log hM']
  have f1 := exp_floor_pow_le hM (by positivity : 0 ≤ 2 * δ * N)
  have f2 := exp_floor_pow_le hM (by positivity : 0 ≤ β * N)
  have hN2 : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by gcongr; linarith
  have : ((L * (N ^ 2 * (2 ^ N * l ^ N * M ^ ⌊2 * δ * N⌋₊)) * (2 ^ N * M ^ ⌊β * N⌋₊) : ℕ) : ℝ) ≤
      ((M ^ N : ℕ) : ℝ) := by
    push_cast
    calc (L : ℝ) * (N ^ 2 * (2 ^ N * l ^ N * M ^ ⌊2 * δ * N⌋₊)) * (2 ^ N * M ^ ⌊β * N⌋₊)
        ≤ Real.exp ((N + 1) * ρ) * (((N : ℝ) + 1) ^ 2 *
            (Real.exp N * l ^ N * Real.exp (2 * δ * N * Real.log M))) *
            (Real.exp N * Real.exp (β * N * Real.log M)) := by gcongr
      _ = (Real.exp ρ * ((N : ℝ) + 1) ^ 2) * (Real.exp (N * ρ) * (Real.exp N *
            Real.exp (N * Real.log l) * Real.exp (2 * δ * N * Real.log M)) *
            (Real.exp N * Real.exp (β * N * Real.log M))) := by
          rw [hlN, show (N + 1) * ρ = ρ + N * ρ by ring, Real.exp_add]; ring
      _ ≤ Real.exp ((Real.log M - (ρ + 2 + Real.log l + (2 * δ + β) * Real.log M)) * N) *
            (Real.exp (N * ρ) * (Real.exp N *
            Real.exp (N * Real.log l) * Real.exp (2 * δ * N * Real.log M)) *
            (Real.exp N * Real.exp (β * N * Real.log M))) := by gcongr
      _ = _ := by
          rw [hMN]
          simp only [← Real.exp_add]
          congr 1; ring
  exact_mod_cast this

set_option maxHeartbeats 1600000 in
/-- **Achievability.** -/
theorem achievable_of_lt [Nonempty S] [Nonempty Y] (W : AVC S X Y) (P : ProbDist X) {R : ℝ}
    (hR0 : 0 ≤ R) (hR : R < ckValue W P) : IsAvcDetMaxAchievable W R := by
  haveI : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := P.sum_one
    simp at this
  refine ⟨hR0, fun ε hε => ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨R₂, hRR, hR₂⟩ := exists_between hR
  have hR₂J : R₂ < rowConvexInfo W P := hR₂.trans_le (min_le_left _ _)
  have hR₂A : R₂ < typeCapacity (hullGraph W) P := hR₂.trans_le (min_le_right _ _)
  have hR₂0 : 0 < R₂ := hR0.trans_lt hRR
  set g := R₂ - R with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  set ζ := g / (4 * R₂) with hζ
  have hζ0 : 0 < ζ := by positivity
  have hζR : ζ * R₂ = g / 4 := by rw [hζ]; field_simp
  have hζ1 : ζ ≤ 1 / 4 := by
    rw [hζ, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨B, hBζ⟩ := exists_nat_ge (1 / ζ)
  have hB' : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hBζ
  have hB : 0 < B := by exact_mod_cast hB'
  have hBζ' : 1 ≤ B * ζ := by rwa [div_le_iff₀ hζ0] at hBζ
  -- separating statistics
  obtain ⟨η, gs, hη0, hη1, hgs1, hgs⟩ := exists_separator W
  -- slice length
  set LY := Real.log (Fintype.card Y) with hLY
  have hLY0 : 0 ≤ LY := Real.log_natCast_nonneg _
  set c := 8 * (B : ℝ) * (1 + B * LY) + 1 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (eventually_poly_le_exp (2 * (Real.exp 2 * c)) 1
    (κ := B * Real.log 2 * (g / 2)) (by positivity))
  obtain ⟨m, hm, C, T, hmm, hT, homit, hsep⟩ :=
    inner_code W P hR₂0.le hR₂J hR₂A hB (δ := ζ / 4) (by positivity) m₁
  have hmbig := hm₁ m hmm
  rw [pow_one] at hmbig
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let K : ℕ := ⌈(2 : ℝ) ^ ((m : ℝ) * R₂)⌉₊
  have hKpos : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
  haveI : Nonempty (Fin K) := ⟨⟨0, hKpos⟩⟩
  have hlogK : m * R₂ * Real.log 2 ≤ Real.log K := by
    have : Real.log ((2 : ℝ) ^ ((m : ℝ) * R₂)) ≤ Real.log K :=
      Real.log_le_log (by positivity) (Nat.le_ceil _)
    rwa [Real.log_rpow two_pos] at this
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hK'
  set l := ⌊8 * (K : ℝ) * B * (1 + B * m * LY)⌋₊ + 1 with hl
  have hTl : ∀ y, (T y).card ≤ l := fun y => (Nat.le_floor (hT y)).trans (Nat.le_succ _)
  have hlle : (l : ℝ) ≤ K * (c * (m + 1)) := by
    have h1 : (l : ℝ) ≤ 8 * (K : ℝ) * B * (1 + B * m * LY) + 1 := by
      rw [hl]; push_cast
      have := Nat.floor_le (by positivity : 0 ≤ 8 * (K : ℝ) * B * (1 + B * m * LY))
      linarith
    have h2 : 1 + B * m * LY ≤ (1 + B * LY) * (m + 1) := by nlinarith [mul_nonneg hB'.le hLY0]
    have h3 : 8 * (K : ℝ) * B * (1 + B * m * LY) ≤ 8 * K * B * ((1 + B * LY) * (m + 1)) := by
      gcongr
    have h4 : (1 : ℝ) ≤ K * (m + 1) := by nlinarith
    calc (l : ℝ) ≤ _ := h1
      _ ≤ 8 * K * B * ((1 + B * LY) * (m + 1)) + K * (m + 1) := by linarith
      _ = _ := by rw [hc]; ring
  have hlogl : Real.log l ≤ Real.log K + (B * Real.log 2 * (g / 2) * m - 2 - Real.log 2) := by
    have hlpos : (0 : ℝ) < l := by rw [hl]; positivity
    have h1 := Real.log_le_log hlpos hlle
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have h2 := Real.log_le_log (by positivity) hmbig
    rw [Real.log_exp, show 2 * (Real.exp 2 * c) * ((m : ℝ) + 1) =
      2 * (Real.exp 2 * (c * (m + 1))) by ring, Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp] at h2
    linarith
  set M := Fintype.card (Fin B → Fin K) with hM
  have hM1 : 1 ≤ M := Fintype.card_pos
  have hlogM : Real.log M = B * Real.log K := by
    rw [hM]; simp
  set n₀ := B * m with hn₀
  have hn₀pos : 0 < n₀ := Nat.mul_pos hB hm
  set ρ := (n₀ : ℝ) * R * Real.log 2 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hsizepos : ρ + 2 + Real.log l + (2 * (ζ / 4) + ζ / 2) * Real.log M < Real.log M := by
    have hk1 : Real.log K * (B * (1 - 2 * ζ)) ≤ Real.log K * (B * (1 - ζ) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hBζ']) hlogK0
    have hk2 : m * R₂ * Real.log 2 * (B * (1 - 2 * ζ)) ≤ Real.log K * (B * (1 - 2 * ζ)) :=
      mul_le_mul_of_nonneg_right hlogK (mul_nonneg hB'.le (by linarith))
    have hk3 : m * R₂ * Real.log 2 * (B * (1 - 2 * ζ)) =
        ρ + B * Real.log 2 * (g / 2) * m := by
      have : R₂ * (1 - 2 * ζ) = R + g / 2 := by
        have : R₂ = R + g := by rw [hg]; ring
        linear_combination this - 2 * hζR
      calc _ = m * Real.log 2 * B * (R₂ * (1 - 2 * ζ)) := by ring
        _ = _ := by rw [this, hρ, hn₀]; push_cast; ring
    have hk4 : ρ + B * Real.log 2 * (g / 2) * m ≤ Real.log K * (B * (1 - ζ) - 1) :=
      hk3 ▸ hk2.trans hk1
    have hk5 : Real.log K * (B * (1 - ζ) - 1) =
        B * Real.log K - ζ * (B * Real.log K) - Real.log K := by ring
    have hk6 : (2 * (ζ / 4) + ζ / 2) * (B * Real.log K) = ζ * (B * Real.log K) := by ring
    rw [hlogM, hk6]
    linarith
  -- the super-letter channel
  let p : (Fin B → Fin m → S) → (Fin B → Fin K) → (Fin B → Fin m → Y) → ℝ :=
    fun s a y => ∏ t, outLaw W (C a t) (s t) (y t)
  have hp0 : ∀ s a y, 0 ≤ p s a y := fun s a y =>
    Finset.prod_nonneg fun _ _ => outLaw_nonneg _ _ _ _
  have hp1 : ∀ s a, ∑ y, p s a y = 1 := fun s a => by
    simp only [p]
    rw [← Fintype.prod_sum (fun t o => outLaw W (C a t) (s t) o)]
    simp [outLaw_sum]
  have hmarg : ∀ s a t i (q : Y → ℝ), ∑ y, p s a y * q (y t i) =
      ∑ o, (W (s t i)).trans (C a t i) o * q o := by
    intro s a t i q
    have h1 := sum_prod_mul_single (fun t o => outLaw W (C a t) (s t) o)
      (fun t => outLaw_sum W _ _) (fun o => q (o i)) t
    have h2 := sum_prod_mul_single (fun i o => (W (s t i)).trans (C a t i) o)
      (fun i => (W (s t i)).sum_one _) q i
    exact h1.trans h2
  haveI : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  choose! τ₁ ι₁ hpos₁ hadj₁ using hsep
  let F : (Fin B → Fin K) → (Fin B → Fin K) → (Fin B → Fin m → Y) → ℝ := fun a a' y =>
    if a = a' then 0 else gs (C a (τ₁ a a') (ι₁ a a')) (C a' (τ₁ a a') (ι₁ a a'))
      (y (τ₁ a a') (ι₁ a a'))
  have hF1 : ∀ a a' y, |F a a' y| ≤ 1 := fun a a' y => by
    simp only [F]; split_ifs; exacts [by simp, hgs1 _ _ _]
  let f : (Fin B → Fin K) → (Fin B → Fin K) → (Fin B → Fin m → Y) → ℝ := fun a a' y =>
    (F a a' y - F a' a y) / 2
  have hf1 : ∀ a a' y, |f a a' y| ≤ 1 := fun a a' y => by
    have h1 := abs_le.mp (hF1 a a' y); have h2 := abs_le.mp (hF1 a' a y)
    rw [abs_le]; simp only [f]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hanti : ∀ a a' y, f a a' y = -f a' a y := fun a a' y => by simp only [f]; ring
  have hfsep : ∀ s a a', a ≠ a' → η ≤ ∑ y, p s a y * f a a' y := by
    intro s a a' hne
    have e1 : η ≤ ∑ y, p s a y * F a a' y := by
      simp only [F, if_neg hne]
      rw [hmarg s a _ _ (gs (C a (τ₁ a a') (ι₁ a a')) (C a' (τ₁ a a') (ι₁ a a')))]
      exact (hgs _ _ (hpos₁ a a' hne) (hadj₁ a a' hne) _).1
    have e2 : ∑ y, p s a y * F a' a y ≤ -η := by
      simp only [F, if_neg hne.symm]
      rw [hmarg s a _ _ (gs (C a' (τ₁ a' a) (ι₁ a' a)) (C a (τ₁ a' a) (ι₁ a' a)))]
      exact (hgs _ _ (hpos₁ a' a hne.symm) (hadj₁ a' a hne.symm) _).2
    have e3 : ∑ y, p s a y * f a a' y =
        (∑ y, p s a y * F a a' y - ∑ y, p s a y * F a' a y) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by simp only [f]; ring
    rw [e3]; linarith
  -- outer length
  have hev := (eventually_size hM1 (by omega : 1 ≤ l) (by positivity : 0 ≤ ζ / 4)
    (by positivity : 0 ≤ ζ / 2) hρ0 hsizepos).and
    ((eventually_error_small (a := Real.log (Fintype.card (Fin B → Fin K) *
        Fintype.card (Fin B → Fin m → S))) (c₁ := (ζ / 4) ^ 2 / 16)
      (c₂ := (η * (ζ / 2)) ^ 2 / 16) (ε := ε)
      (Real.log_nonneg (by exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos))
      (by positivity) (by positivity) hε).and (eventually_gt_atTop 0))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨(N₀ + 1) * n₀, fun n hn => ?_⟩
  set N := n / n₀ with hNdef
  have hNge : N₀ ≤ N := by
    rw [hNdef, Nat.le_div_iff_mul_le hn₀pos]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hn
  obtain ⟨hsize, herr, hNpos⟩ := hN₀ N hNge
  have hnlt : n < (N + 1) * n₀ := by
    have h1 := Nat.div_add_mod n n₀
    have h2 := Nat.mod_lt n hn₀pos
    have h3 : (n / n₀ + 1) * n₀ = n₀ * (n / n₀) + n₀ := by ring
    rw [hNdef, h3]
    linarith
  have hNn : N * n₀ ≤ n := Nat.div_mul_le_self n n₀
  intro L
  have hLpos : 0 < L := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hLle : (L : ℝ) ≤ Real.exp ((N + 1) * ρ) := by
    have h1 : (L : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
      have hge : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := Real.one_le_rpow one_le_two (by positivity)
      have hfl : 1 ≤ ⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊ := by rwa [Nat.one_le_floor_iff]
      have : L = ⌊(2 : ℝ) ^ ((n : ℝ) * R)⌋₊ := max_eq_right hfl
      rw [this]; exact Nat.floor_le (by positivity)
    refine h1.trans ?_
    rw [Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.mpr ?_
    have h2 : (n : ℝ) ≤ (N + 1) * n₀ := by exact_mod_cast hnlt.le
    calc Real.log 2 * (n * R) ≤ Real.log 2 * (((N + 1) * n₀) * R) := by gcongr
      _ = _ := by rw [hρ]; ring
  have homit' : ∀ s a, ∑ y, (if a ∉ T y then p s a y else 0) ≤ ζ / 4 := by
    intro s a
    have h := homit a s
    simp only [p]
    convert h
  obtain ⟨enc, dec, hcode⟩ := outer_code p T f hp0 hp1 (by omega : 1 ≤ l) hTl
    (δ := ζ / 4) (by positivity) (by linarith)
    (fun s a => le_of_eq_of_le (Finset.sum_congr rfl fun y _ => by
      by_cases hq : a ∈ T y <;> simp [hq]) (homit' s a)) hf1 hanti hη0 hη1 hfsep
    (β := ζ / 2) (by positivity) (by linarith) hNpos hLpos (hsize L hLle)
  -- flatten
  let E : (Fin N × Fin B × Fin m → Y) ≃ (Fin N → Fin B → Fin m → Y) :=
    { toFun := fun y a t i => y (a, t, i)
      invFun := fun y q => y q.1 q.2.1 q.2.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine code_padding W (ι := Fin N × Fin B × Fin m) (by simpa [hn₀, mul_assoc] using hNn)
    (fun j q => C (enc j q.1) q.2.1 q.2.2) (fun y => dec (E y)) fun j s => ?_
  refine le_trans (le_of_eq ?_) ((hcode j fun a t i => s (a, t, i)).trans ?_)
  · rw [← E.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : outLaw W (fun q : Fin N × Fin B × Fin m => C (enc j q.1) q.2.1 q.2.2) s y =
        blockLaw p (fun a t i => s (a, t, i)) (enc j) (E y) := by
      simp only [outLaw, blockLaw, p, Fintype.prod_prod_type]
      rfl
    rw [this]
  · refine le_trans (le_of_eq ?_) herr
    congr 2
    · ring
    · congr 2; ring

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
