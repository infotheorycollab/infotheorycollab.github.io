import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.TypeCap

/-! # Composition-restricted capacity against Shannon capacity -/

open scoped BigOperators Topology
open Classical Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

variable {X : Type*} [Fintype X]

lemma log2_le_log2 {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : log2 a ≤ log2 b :=
  div_le_div_of_nonneg_right (Real.log_le_log ha h) (Real.log_nonneg one_le_two)

lemma log2_pow (a : ℝ) (n : ℕ) : log2 (a ^ n) = n * log2 a := by
  unfold log2; rw [Real.log_pow]; ring

lemma ballIndep_le_indepNumber (G : SimpleGraph X) (P : ProbDist X) (δ : ℝ) (k : ℕ) :
    ballIndep G P δ k ≤ indepNumber (strongPower G k) := by
  obtain ⟨C, h1, _, h3⟩ := exists_ballIndep G P δ k
  rw [← h3]
  exact Known.card_le_indepNumber h1

/-- Any uniform bound `t^k` on the independence numbers of the powers bounds `A(G, P)`. -/
lemma typeCapacity_le_of_pow (G : SimpleGraph X) (P : ProbDist X) {t : ℝ} (ht : 1 ≤ t)
    (h : ∀ k, 0 < k → ∀ δ, (ballIndep G P δ k : ℝ) ≤ t ^ k) : typeCapacity G P ≤ log2 t := by
  refine (typeCapacity_le_limsup G P one_pos).trans ?_
  refine limsup_le_of_le (ballRate_cobdd G P 1) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ht0 : 0 ≤ log2 t := div_nonneg (Real.log_nonneg ht) (Real.log_nonneg one_le_two)
  rcases Nat.eq_zero_or_pos (ballIndep G P 1 k) with h0 | h0
  · simpa [ballRate, h0, log2] using ht0
  · unfold ballRate
    rw [div_le_iff₀ hk', mul_comm, ← log2_pow]
    exact log2_le_log2 (by exact_mod_cast h0) (h k hk 1)

lemma indepNumber_le_shannon_pow (G : SimpleGraph X) {k : ℕ} (hk : 0 < k) :
    (indepNumber (strongPower G k) : ℝ) ≤ shannonCapacity G ^ k := by
  have h := Known.indepNumber_strongPower_rpow_le_shannonCapacity G hk
  have h2 := pow_le_pow_left₀ (by positivity) h k
  rwa [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne'] at h2

/-- `A(G, P) ≤ log₂ Θ(G)`. -/
theorem typeCapacity_le_log_shannon [Nonempty X] (G : SimpleGraph X) (P : ProbDist X) :
    typeCapacity G P ≤ log2 (shannonCapacity G) :=
  typeCapacity_le_of_pow G P (Known.one_le_shannonCapacity G) fun k hk δ =>
    (by exact_mod_cast ballIndep_le_indepNumber G P δ k :
      (ballIndep G P δ k : ℝ) ≤ indepNumber (strongPower G k)).trans
      (indepNumber_le_shannon_pow G hk)

/-- Concatenations of words of an independent set are pairwise separated. -/
lemma concat_sep {G : SimpleGraph X} {r k : ℕ} {C : Finset (Fin k → X)}
    (hC : IsIndepSet (strongPower G k) C) (a a' : Fin r → C) (hne : a ≠ a') :
    ∃ i, concat (fun j => (a j : Fin k → X)) i ≠ concat (fun j => (a' j : Fin k → X)) i ∧
      ¬ G.Adj (concat (fun j => (a j : Fin k → X)) i) (concat (fun j => (a' j : Fin k → X)) i) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hj' : (a j : Fin k → X) ≠ a' j := fun h => hj (Subtype.ext h)
  have hnadj := hC _ (a j).2 _ (a' j).2
  have : ¬ ∀ i, (a j : Fin k → X) i = (a' j : Fin k → X) i ∨
      G.Adj ((a j : Fin k → X) i) ((a' j : Fin k → X) i) := fun h => hnadj ⟨hj', h⟩
  push Not at this
  obtain ⟨i, hi1, hi2⟩ := this
  exact ⟨finProdFinEquiv (j, i), by simpa [concat] using hi1, by simpa [concat] using hi2⟩

/-- A family of pairwise separated words is an independent set of the power. -/
lemma image_indep {G : SimpleGraph X} {n : ℕ} {I : Type*} [Fintype I] (w : I → Fin n → X)
    (h : ∀ a a', a ≠ a' → ∃ i, w a i ≠ w a' i ∧ ¬ G.Adj (w a i) (w a' i)) :
    IsIndepSet (strongPower G n) (Finset.univ.image w) ∧
      (Finset.univ.image w).card = Fintype.card I := by
  constructor
  · intro u hu v hv hadj
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i, h1, h2⟩ := h a a' fun he => hadj.1 (by rw [he])
    rcases hadj.2 i with h3 | h3
    exacts [h1 h3, h2 h3]
  · rw [Finset.card_image_of_injective _ fun a a' he => ?_, Finset.card_univ]
    by_contra hne
    obtain ⟨i, h1, _⟩ := h a a' hne
    exact h1 (congrFun he i)

/-- An independent set of exact type `P` at one length already bounds `A(G, P)` from below. -/
theorem le_typeCapacity_of_code (G : SimpleGraph X) {P : ProbDist X} {n : ℕ} (hn : 0 < n)
    {C : Finset (Fin n → X)} (hC : IsIndepSet (strongPower G n) C) (hCne : C.Nonempty)
    (hty : ∀ x ∈ C, empiricalType hn x = P) : log2 (C.card : ℝ) / n ≤ typeCapacity G P := by
  have : Nonempty { δ : ℝ // 0 < δ } := ⟨⟨1, one_pos⟩⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr hCne
  refine le_ciInf fun δ => ?_
  change _ ≤ limsup (ballRate G P δ) atTop
  have ht : Tendsto (fun r : ℕ => r * n) atTop atTop :=
    tendsto_id.atTop_mul_const' hn
  refine le_limsup_of_frequently_le (ht.frequently (Eventually.frequently ?_)) (ballRate_bdd _ _ _)
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hrn : 0 < r * n := Nat.mul_pos hr hn
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨h1, h2⟩ := image_indep (G := G)
    (fun a : Fin r → C => concat fun j => (a j : Fin n → X)) (concat_sep hC)
  have h3 := card_le_ballIndep (P := P) (δ := (δ : ℝ)) h1 (by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    have he := empiricalType_concat hn hrn (fun j => (a j : Fin n → X)) fun j => hty _ (a j).2
    change ∑ x, |(empiricalType hrn (concat fun j => (a j : Fin n → X))).pmf x - P.pmf x| ≤ _
    rw [he]; simpa using δ.2.le)
  rw [h2] at h3
  have h4 : ((C.card : ℝ)) ^ r ≤ ballIndep G P δ (r * n) := by
    have : C.card ^ r ≤ ballIndep G P δ (r * n) := by simpa using h3
    exact_mod_cast this
  unfold ballRate
  rw [div_le_div_iff₀ hn' (by exact_mod_cast hrn)]
  have h5 := log2_le_log2 (by positivity) h4
  rw [log2_pow] at h5
  push_cast
  nlinarith

/-- Rates below `log₂ Θ(G)` are reached by independent sets of one exact type. -/
theorem exists_typed_code [Nonempty X] (G : SimpleGraph X) {ρ : ℝ}
    (hρ : ρ < log2 (shannonCapacity G)) :
    ∃ (n : ℕ) (hn : 0 < n) (P : ProbDist X) (C : Finset (Fin n → X)),
      IsIndepSet (strongPower G n) C ∧ C.Nonempty ∧ (∀ x ∈ C, empiricalType hn x = P) ∧
      ρ ≤ log2 (C.card : ℝ) / n := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hΘ : 0 < shannonCapacity G := one_pos.trans_le (Known.one_le_shannonCapacity G)
  have h1 : (2 : ℝ) ^ ρ < shannonCapacity G := by
    rw [log2, lt_div_iff₀ hl] at hρ
    rw [Real.rpow_def_of_pos two_pos, ← Real.lt_log_iff_exp_lt hΘ]; linarith
  obtain ⟨_, ⟨k, hk, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (Known.shannonCapacity_set_nonempty G) h1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨C₀, hC₀, hcard⟩ := Known.exists_indepSet_card_eq_indepNumber (strongPower G k)
  have hα : 0 < C₀.card := by
    rw [hcard]
    by_contra h
    have : indepNumber (strongPower G k) = 0 := by omega
    rw [this, Nat.cast_zero, Real.zero_rpow (by positivity)] at h2
    exact absurd h2 (not_lt.mpr (by positivity))
  have hα' : (0 : ℝ) < C₀.card := by exact_mod_cast hα
  have h3 : ρ * k * Real.log 2 < Real.log C₀.card := by
    have h4 := Real.log_lt_log (by positivity) h2
    rw [Real.log_rpow two_pos, ← hcard, Real.log_rpow hα'] at h4
    have := mul_lt_mul_of_pos_right h4 hk'
    calc ρ * k * Real.log 2 = ρ * Real.log 2 * k := by ring
      _ < _ := this
      _ = _ := by field_simp
  obtain ⟨r, hr, hr0⟩ := ((eventually_poly_le_exp ((k : ℝ) ^ Fintype.card X) (Fintype.card X)
    (κ := Real.log C₀.card - ρ * k * Real.log 2) (by linarith)).and
      (eventually_gt_atTop 0)).exists
  have hrk : 0 < r * k := Nat.mul_pos hr0 hk
  let w : (Fin r → C₀) → Fin (r * k) → X := fun a => concat fun j => (a j : Fin k → X)
  have hsep := concat_sep (r := r) hC₀
  have hmaps : ∀ a ∈ (Finset.univ : Finset (Fin r → C₀)),
      empiricalType hrk (w a) ∈ typesSet X hrk := fun a _ => by simp [typesSet]
  have hTne : (typesSet X hrk).Nonempty :=
    ⟨empiricalType hrk fun _ => Classical.arbitrary X, by simp [typesSet]⟩
  have hTpos : (0 : ℝ) < (typesSet X hrk).card := by exact_mod_cast Finset.card_pos.mpr hTne
  have hTcard : ((typesSet X hrk).card : ℝ) ≤ (((r * k : ℕ) : ℝ) + 1) ^ Fintype.card X := by
    exact_mod_cast card_typesSet_le X hrk
  obtain ⟨P, _, hP⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hTne
    (b := (C₀.card : ℝ) ^ r / (typesSet X hrk).card)
    (by rw [nsmul_eq_mul]; simp; field_simp; exact le_rfl)
  set I := Finset.univ.filter fun a => empiricalType hrk (w a) = P with hI
  obtain ⟨g1, g2⟩ := image_indep (G := G) (fun a : I => w a) fun a a' hne =>
    hsep a a' fun h => hne (Subtype.ext h)
  have hIcard : (Finset.univ.image fun a : I => w a).card = I.card := by rw [g2]; simp
  have hbig : Real.exp (ρ * k * Real.log 2 * r) ≤ I.card := by
    refine le_trans ?_ hP
    rw [le_div_iff₀ hTpos]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc Real.exp (ρ * k * Real.log 2 * r) * (typesSet X hrk).card
        ≤ Real.exp (ρ * k * Real.log 2 * r) *
            ((k : ℝ) ^ Fintype.card X * ((r : ℝ) + 1) ^ Fintype.card X) := by
          gcongr
          refine hTcard.trans ?_
          rw [← mul_pow]
          gcongr
          push_cast; nlinarith
      _ ≤ Real.exp (ρ * k * Real.log 2 * r) *
            Real.exp ((Real.log C₀.card - ρ * k * Real.log 2) * r) := by gcongr
      _ = Real.exp (r * Real.log C₀.card) := by rw [← Real.exp_add]; congr 1; ring
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log hα']
  have hIpos : (0 : ℝ) < I.card := (Real.exp_pos _).trans_le hbig
  refine ⟨r * k, hrk, P, Finset.univ.image fun a : I => w a, g1, ?_, ?_, ?_⟩
  · rw [← Finset.card_pos, hIcard]; exact_mod_cast hIpos
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp a.2).2
  · rw [hIcard, le_div_iff₀ (by exact_mod_cast hrk), log2, le_div_iff₀ hl]
    have := Real.log_le_log (Real.exp_pos _) hbig
    rw [Real.log_exp] at this
    push_cast
    linarith

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
