import InfoTheory.PaperProofs.QubitShortBlock

/-!
# Theorem 1, combinatorial core: absorption for a general credit `(γ, u)`

Good vertices have posterior flip probability `b_x ≤ u`. With the credit condition
`2γ ≤ ln(1/u)(1-u)`, the mixing penalty `L` absorbs the good–good part of the quadratic edge
sum with coefficient `2γq = s²/2`, and the remaining bad-edge sum is controlled by the
weighted Jensen bound. The output is
`info ≤ A + z (2 + 1/u) m (1 + ln(1 + 1/m))`, `m = kq`, `z = 4γkq`.
-/

open scoped BigOperators Matrix
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open QubitEdgePenalty QubitShortBlock

section Absorption

variable {V : Type*} [Fintype V] {k : ℕ}

/-- The no-error overlap deficit on good–good edges for the cutoff `u`. -/
noncomputable def goodDef (u : ℝ) (b : V → ℝ) (r : V → V → ℝ) (x y : V) : ℝ :=
  if b x ≤ u ∧ b y ≤ u then 1 - r x y ^ 2 else 0

omit [Fintype V] in
theorem goodDef_nonneg (u : ℝ) (b : V → ℝ) (r : V → V → ℝ)
    (hr : ∀ x y, r x y ∈ Set.Icc (0 : ℝ) 1) (x y : V) : 0 ≤ goodDef u b r x y := by
  unfold goodDef
  split
  · have h : r x y ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (hr x y).1 (hr x y).2 2
    linarith
  · exact le_rfl

omit [Fintype V] in
theorem goodDef_comm (u : ℝ) (b : V → ℝ) (r : V → V → ℝ) (hr : ∀ x y, r x y = r y x)
    (x y : V) : goodDef u b r x y = goodDef u b r y x := by
  simp only [goodDef, @and_comm (b x ≤ u) (b y ≤ u), hr x y]

omit [Fintype V] in
theorem goodDef_bound {u : ℝ} (hu : 0 < u) (b : V → ℝ) (r c : V → V → ℝ)
    (hb : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1) (hr : ∀ x y, r x y ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ x y, 0 ≤ c x y)
    (hover : ∀ x y, Real.sqrt ((1 - b x) * (1 - b y)) * r x y -
      Real.sqrt (b x * b y) ≤ c x y) (x y : V) :
    1 - c x y ^ 2 ≤ goodDef u b r x y + (2 + 1 / u) * (b x + b y) := by
  have hn := add_nonneg (hb x).1 (hb y).1
  unfold goodDef
  split
  · have h := overlap_deficit_le (hb x) (hb y) (hr x y) (hc x y) (hover x y)
    have h' := mul_nonneg (div_nonneg zero_le_one hu.le) hn
    nlinarith only [h, h']
  · rename_i hbad
    have hbad' : u ≤ b x + b y := by
      rcases not_and_or.mp hbad with hx | hy
      · linarith [(hb y).1, lt_of_not_ge hx]
      · linarith [(hb x).1, lt_of_not_ge hy]
    have hmul : 1 ≤ (b x + b y) / u := (one_le_div hu).2 hbad'
    rw [div_eq_mul_inv, mul_comm, ← one_div] at hmul
    nlinarith only [hmul, hn, sq_nonneg (c x y)]

/-- Good–good absorption with credit `c₀ ≤ Λ q (1-u)`. -/
theorem good_edge_absorption_gen (step : Fin k → V → V)
    (hstep : ∀ i, Function.Involutive (step i))
    (d b P loss : V → ℝ) (r : V → V → ℝ)
    (hd : ∀ x, 0 < d x) (hP : ∀ x, 0 ≤ P x) (hloss : ∀ x, 0 ≤ loss x)
    (hr : ∀ x y, r x y ∈ Set.Icc (0 : ℝ) 1) (hrsym : ∀ x y, r x y = r y x)
    {q u Λ c₀ : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hΛ : 0 ≤ Λ) (hc₀ : 0 ≤ c₀)
    (hcredit : c₀ ≤ Λ * q * (1 - u))
    (hposterior : ∀ x, d x * (1 - b x) = (1 - q) ^ k * P x)
    (hlocal : ∀ x, b x ≤ u →
      Λ * q * (1 - q) ^ (k - 1) * (∑ i, P (step i x) * (1 - r x (step i x) ^ 2)) ≤ loss x) :
    c₀ * edgeSum step (fun x y => edgeWeight (d x) (d y) * goodDef u b r x y) ≤
      ∑ x, loss x := by
  set g := goodDef u b r with hg_def
  set t := (1 - q) ^ (k - 1) with ht
  have ht0 : 0 ≤ t := pow_nonneg (by linarith) _
  have hg (x y : V) : 0 ≤ g x y := goodDef_nonneg u b r hr x y
  have hgsym (x y : V) : g x y = g y x := goodDef_comm u b r hrsym x y
  have hΛq : 0 ≤ Λ * q := mul_nonneg hΛ hq
  have hL : Λ * q * edgeSum step (fun x y => t * P y * g x y) ≤ ∑ x, loss x := by
    rw [edgeSum, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : b x ≤ u
    · refine le_trans ?_ (hlocal x hx)
      calc _ ≤ Λ * q * ∑ i, t * (P (step i x) * (1 - r x (step i x) ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hΛq
        _ = _ := by rw [← Finset.mul_sum]; ring
      change t * P (step i x) * g x (step i x) ≤ t * (P (step i x) * (1 - r x (step i x) ^ 2))
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ht0
      apply mul_le_mul_of_nonneg_left _ (hP _)
      simp only [hg_def, goodDef, hx, true_and]
      split
      · exact le_rfl
      · have h : r x (step i x) ^ 2 ≤ 1 := by
          simpa using pow_le_pow_left₀ (hr x (step i x)).1 (hr x (step i x)).2 2
        linarith
    · have : ∀ i, g x (step i x) = 0 := fun i => by simp [hg_def, goodDef, hx]
      simp only [this, mul_zero, Finset.sum_const_zero]
      exact hloss x
  have hPgood (y : V) (hy : b y ≤ u) : (1 - u) * d y ≤ t * P y := by
    have hpow : (1 - q) ^ k ≤ t :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le k 1)
    calc
      (1 - u) * d y ≤ d y * (1 - b y) := by
        rw [mul_comm (1 - u)]
        exact mul_le_mul_of_nonneg_left (by linarith) (hd y).le
      _ = (1 - q) ^ k * P y := hposterior y
      _ ≤ t * P y := mul_le_mul_of_nonneg_right hpow (hP y)
  have hPsum : (1 - u) * edgeSum step (fun x y => d y * g x y) ≤
      edgeSum step (fun x y => t * P y * g x y) := by
    unfold edgeSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    change (1 - u) * (d (step e.2 e.1) * g e.1 (step e.2 e.1)) ≤
      t * P (step e.2 e.1) * g e.1 (step e.2 e.1)
    by_cases hy : b (step e.2 e.1) ≤ u
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hPgood _ hy) (hg _ _)
    · simp [hg_def, goodDef, hy]
  have hsym : edgeSum step (fun x y => d x * g x y) =
      edgeSum step (fun x y => d y * g x y) := by
    calc
      _ = edgeSum step (fun x y => d y * g y x) :=
        edgeSum_swap step hstep (fun x y => d y * g y x)
      _ = _ := by congr 1; funext x y; rw [hgsym y x]
  have hmean : edgeSum step (fun x y => ((d x + d y) / 2) * g x y) =
      edgeSum step (fun x y => d y * g x y) := by
    have hsplit (x y : V) : ((d x + d y) / 2) * g x y =
        (d x * g x y + d y * g x y) / 2 := by ring
    simp only [hsplit, edgeSum, ← Finset.sum_div, Finset.sum_add_distrib]
    unfold edgeSum at hsym
    rw [hsym]
    ring
  have hW : edgeSum step (fun x y => edgeWeight (d x) (d y) * g x y) ≤
      edgeSum step (fun x y => d y * g x y) := by
    rw [← hmean]
    apply Finset.sum_le_sum
    intro e _
    exact mul_le_mul_of_nonneg_right (edgeWeight_le_mean (hd _) (hd _)) (hg _ _)
  have hnn : 0 ≤ edgeSum step (fun x y => d y * g x y) :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hd _).le (hg _ _)
  calc
    _ ≤ c₀ * edgeSum step (fun x y => d y * g x y) := mul_le_mul_of_nonneg_left hW hc₀
    _ ≤ Λ * q * (1 - u) * edgeSum step (fun x y => d y * g x y) :=
      mul_le_mul_of_nonneg_right hcredit hnn
    _ ≤ Λ * q * edgeSum step (fun x y => t * P y * g x y) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hPsum hΛq
    _ ≤ _ := hL

/-- **Theorem 1, combinatorial core.** -/
theorem le_converse_gen (step : Fin k → V → V)
    (hstep : ∀ i, Function.Involutive (step i)) (hk : 0 < k)
    (d b P loss : V → ℝ) (r c : V → V → ℝ)
    (hd : ∀ x, 0 < d x) (hd1 : ∑ x, d x = 1)
    (hb : ∀ x, b x ∈ Set.Icc (0 : ℝ) 1)
    (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (hloss : ∀ x, 0 ≤ loss x)
    (hr : ∀ x y, r x y ∈ Set.Icc (0 : ℝ) 1) (hrsym : ∀ x y, r x y = r y x)
    (hc : ∀ x y, 0 ≤ c x y)
    (hover : ∀ x y, Real.sqrt ((1 - b x) * (1 - b y)) * r x y -
      Real.sqrt (b x * b y) ≤ c x y)
    {q u Λ γ A info : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hu : 0 < u) (hΛ : 0 ≤ Λ) (hγ : 0 ≤ γ)
    (hcredit : 2 * γ ≤ Λ * (1 - u))
    (hposterior : ∀ x, d x * (1 - b x) = (1 - q) ^ k * P x)
    (hlocal : ∀ x, b x ≤ u →
      Λ * q * (1 - q) ^ (k - 1) * (∑ i, P (step i x) * (1 - r x (step i x) ^ 2)) ≤ loss x)
    (hinfo : info ≤ A - (∑ x, loss x) +
      2 * γ * q * edgeSum step (fun x y => edgeWeight (d x) (d y) * (1 - c x y ^ 2))) :
    info ≤ A + 4 * γ * (k : ℝ) * q * (2 + 1 / u) * ((k : ℝ) * q) *
      (1 + Real.log (1 + 1 / ((k : ℝ) * q))) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  set m := (k : ℝ) * q with hm_def
  have hm : 0 < m := mul_pos hk0 hq
  have hmass : ∑ x, d x * b x ≤ m := by
    have heq : (∑ x, d x * b x) = 1 - (1 - q) ^ k := by
      have hsum : ∑ x, d x * (1 - b x) = (1 - q) ^ k := by
        simp only [hposterior, ← Finset.mul_sum, hP1, mul_one]
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hd1] at hsum
      linarith
    rw [heq]
    have hbern := one_add_mul_le_pow (a := -q) (by linarith : (-2 : ℝ) ≤ -q) k
    rw [← sub_eq_add_neg] at hbern
    linarith only [hbern]
  set W : V → V → ℝ := fun x y => edgeWeight (d x) (d y) with hW_def
  set G := goodDef u b r with hG_def
  set R := 2 + 1 / u with hR_def
  set S := edgeSum step (fun x y => W x y * b x) with hS_def
  have hR : 0 ≤ R := by positivity
  have hWnn (x y : V) : 0 ≤ W x y := edgeWeight_nonneg (hd x) (hd y)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun e _ => mul_nonneg (hWnn _ _) (hb _).1
  have hS := weighted_edge_sum_le step hstep hk d b hd hd1 (fun x => (hb x).1)
    (fun x => (hb x).2) hm hmass
  have hc₀ : 0 ≤ 2 * γ * q := by positivity
  have hcred : 2 * γ * q ≤ Λ * q * (1 - u) := by nlinarith
  have hGa := good_edge_absorption_gen step hstep d b P loss r hd hP hloss hr hrsym hq.le hq1
    hΛ hc₀ hcred hposterior hlocal
  have hswap : edgeSum step (fun x y => W x y * b y) = S := by
    calc
      _ = edgeSum step (fun x y => W y x * b x) :=
        (edgeSum_swap step hstep (fun x y => W x y * b y)).symm
      _ = S := by simp only [hW_def, hS_def, edgeWeight_comm (d _) (d _)]
  have hedge : edgeSum step (fun x y => W x y * (1 - c x y ^ 2)) ≤
      edgeSum step (fun x y => W x y * G x y) + 2 * R * S := by
    calc
      _ ≤ edgeSum step (fun x y => W x y * (G x y + R * (b x + b y))) := by
        apply Finset.sum_le_sum
        intro e _
        exact mul_le_mul_of_nonneg_left (goodDef_bound hu b r c hb hr hc hover _ _) (hWnn _ _)
      _ = _ := by
        have hsplit (x y : V) : W x y * (G x y + R * (b x + b y)) =
            W x y * G x y + (R * (W x y * b x) + R * (W x y * b y)) := by ring
        unfold edgeSum at hswap hS_def ⊢
        simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
        rw [hS_def]
        ring
  have h1 := mul_le_mul_of_nonneg_left hedge hc₀
  have h2 : 2 * (2 * γ * q) * R * S ≤ 2 * (2 * γ * q) * R * ((k : ℝ) * m *
      (1 + Real.log (1 + 1 / m))) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  have hfin : 2 * (2 * γ * q) * R * ((k : ℝ) * m * (1 + Real.log (1 + 1 / m))) =
      4 * γ * (k : ℝ) * q * R * m * (1 + Real.log (1 + 1 / m)) := by ring
  change info ≤ A - (∑ x, loss x) + 2 * γ * q * edgeSum step (fun x y => W x y * (1 - c x y ^ 2))
    at hinfo
  change 2 * γ * q * edgeSum step (fun x y => W x y * G x y) ≤ ∑ x, loss x at hGa
  nlinarith [hinfo, hGa, h1, h2, hfin]

end Absorption

/-! ### Entropy penalty with cutoff `u` -/

theorem nats_penalty_retained_gen {n : ℕ} (τ ω : DensityMatrix n)
    (ψ : Fin n → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1)
    {a d retained u : ℝ} (hu : 0 < u) (hu4 : u ≤ 1 / 4) (ha : 1 - u ≤ a) (ha1 : a ≤ 1)
    (hd : 0 ≤ d)
    (hmix : τ.mat = (a : ℂ) • (pureState ψ hψ).mat + ((1 - a : ℝ) : ℂ) • ω.mat)
    (hretain : retained ≤ d * (1 - ((pureState ψ hψ).mat * τ.mat).trace.re)) :
    Real.log (1 / u) * retained ≤ d * (Real.log 2 * vonNeumannEntropy τ) := by
  have h := QubitMixingPenalty.vonNeumannEntropy_ge_overlap_deficit τ ω ψ hψ hu hu4 ha ha1 hmix
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΛ : 0 ≤ Real.log (1 / u) :=
    Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hu).2 (by linarith))
  rw [log2, ← mul_div_assoc] at h
  have hnat := (div_le_iff₀ hln).1 h
  calc
    _ ≤ Real.log (1 / u) * (d * (1 - ((pureState ψ hψ).mat * τ.mat).trace.re)) :=
      mul_le_mul_of_nonneg_left hretain hΛ
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left hnat hd]

theorem nats_penalty_selected_gen {n k : ℕ} {E : Type*} [Fintype E]
    (τ ω : DensityMatrix n) (ψ : Fin n → ℂ) (φ : E → Fin n → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (hφ : ∀ e, ∑ i, ‖φ e i‖ ^ 2 = 1)
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e)
    (hτ : τ.mat = ∑ e, (p e : ℂ) • (pureState (φ e) (hφ e)).mat)
    (single : Fin k ↪ E) (P : Fin k → ℝ)
    {a d q u : ℝ} (hu : 0 < u) (hu4 : u ≤ 1 / 4) (ha : 1 - u ≤ a) (ha1 : a ≤ 1) (hd : 0 ≤ d)
    (hmix : τ.mat = (a : ℂ) • (pureState ψ hψ).mat + ((1 - a : ℝ) : ℂ) • ω.mat)
    (hmass : ∀ i, d * p (single i) = q * (1 - q) ^ (k - 1) * P i) :
    Real.log (1 / u) * q * (1 - q) ^ (k - 1) *
      (∑ i, P i * (1 - ‖∑ j, star (ψ j) * φ (single i) j‖ ^ 2)) ≤
      d * (Real.log 2 * vonNeumannEntropy τ) := by
  have h := posterior_overlap_retain τ ψ φ hψ hφ p hp hτ (Finset.univ.map single)
  rw [Finset.sum_map] at h
  have h' := mul_le_mul_of_nonneg_left h hd
  have hrearrange : d * (∑ i, p (single i) * (1 - ‖∑ j, star (ψ j) * φ (single i) j‖ ^ 2)) =
      q * (1 - q) ^ (k - 1) * (∑ i, P i * (1 - ‖∑ j, star (ψ j) * φ (single i) j‖ ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, hmass, mul_assoc (q * (1 - q) ^ (k - 1))]
  rw [hrearrange] at h'
  have hpen := nats_penalty_retained_gen τ ω ψ hψ hu hu4 ha ha1 hd hmix h'
  convert hpen using 1
  ring

/-! ### The ensemble form -/

section Ensemble

variable {k : ℕ} {q : ℝ} (E : Ensemble k q)

/-- The Hamming neighbours of `x`. -/
def neighborEmb (x : Word k) : Fin k ↪ Word k :=
  ⟨fun i => flipBit i x, by
    intro i j hij
    by_contra h
    have hh := congrFun hij i
    cases hx : x i <;> simp [flipBit, h, hx] at hh⟩

/-- **Theorem 1** on a posterior ensemble: the quadratic edge sum with coefficient `2γq`
is absorbed by the mixing penalty. -/
theorem ensemble_converse_gen (hk : 0 < k) (hq : 0 < q) (hq1 : q ≤ 1)
    {u γ A info : ℝ} (hu : 0 < u) (hu4 : u ≤ 1 / 4) (hγ : 0 ≤ γ)
    (hcredit : 2 * γ ≤ Real.log (1 / u) * (1 - u))
    (hinfo : info ≤ A - (∑ x, loss E x) + 2 * γ * q *
      ∑ x, ∑ y ∈ Finset.univ.filter (fun y => hammingDist x y = 1),
        edgeWeight (E.d x) (E.d y) * (1 - ‖overlap E x y‖ ^ 2)) :
    info ≤ A + 4 * γ * (k : ℝ) * q * (2 + 1 / u) * ((k : ℝ) * q) *
      (1 + Real.log (1 + 1 / ((k : ℝ) * q))) := by
  have hΛ : 0 ≤ Real.log (1 / u) :=
    Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hu).2 (by linarith))
  refine le_converse_gen flipBit flipBit_involutive hk E.d E.b E.P (loss E)
    (fun x y => ‖base E x y‖) (fun x y => ‖overlap E x y‖)
    E.hd E.hd1 E.hb E.hP E.hP1 ?_ ?_ ?_ (fun _ _ => norm_nonneg _) ?_
    hq hq1 hu hΛ hγ hcredit E.hzero ?_ ?_
  · intro x
    exact mul_nonneg (E.hd x).le (mul_nonneg (Real.log_nonneg (by norm_num))
      (vonNeumannEntropy_nonneg _))
  · intro x y
    refine ⟨norm_nonneg _, ?_⟩
    have h : ‖base E x y‖ ^ 2 ≤ 1 := unit_overlap_sq_le_one _ _ (E.hψ x) (E.hψ y)
    nlinarith
  · intro x y
    have hs : star (base E x y) = base E y x := by
      simp [base, star_sum, star_mul', mul_comm]
    rw [← hs, norm_star]
  · intro x y
    exact overlap_lower_of_components _ _ _ _ (E.hb x).1 (E.herr x) (E.herr y) rfl
  · intro x hx
    have hm := E.hmix x
    exact nats_penalty_selected_gen (E.τ x) (E.ω x) (E.ψ x) E.ψ
      (E.hψ x) E.hψ (E.p x) (E.hp x) (E.hτ x) (neighborEmb x) (fun i => E.P (flipBit i x))
      (a := 1 - E.b x) (q := q) hu hu4 (sub_le_sub_left hx 1) (sub_le_self _ (E.hb x).1)
      (E.hd x).le (by simpa only [sub_sub_cancel] using hm) (E.hsingle x)
  · rw [cube_edgeSum_eq_hamming_filter]
    exact hinfo

end Ensemble

end InfoTheory.PaperProofs.QubitUnboundedHorizon
