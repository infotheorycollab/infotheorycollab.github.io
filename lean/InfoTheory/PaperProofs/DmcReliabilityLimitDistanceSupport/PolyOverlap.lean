import InfoTheory.PaperProofs.DmcReliabilityLimitDistanceSupport.Chernoff
import InfoTheory.PaperProofs.DmcReliabilityLimitDistanceSupport.CitedInputs

/-!
# Lemma 2 (uniform polynomial pairwise-overlap lower bound)

For a strictly positive DMC `W` with `q = |𝒳|`, `v = |𝒴|`, `w_* = min W`,
`d_W = max |log₂ W(y|x)/W(y|x')|`, and `c_W = exp(-q(q-1)v/w_*) 2^{-q(q-1)v d_W}`,
every pair of words satisfies
`c_W (n+1)^{-q(q-1)v} w(u,v') ≤ ∑ min(P_u, P_{v'}) ≤ w(u,v')`.

The proof follows the paper: an interior Chernoff minimizer `s*`, the tilted laws per ordered
letter pair, integer rounding of the tilted counts, the type-class size bound (cited), and the
bound `ln x ≤ x - 1`.
-/

open scoped BigOperators
open Filter Topology

universe uα uβ

namespace InfoTheory.PaperProofs.DmcReliabilityLimitDistance

open InfoTheory

/-- Integer rounding of a nonnegative real vector with integer total `N`. -/
lemma exists_rounding {γ : Type*} [Fintype γ] [DecidableEq γ] (t : γ → ℝ) (ht : ∀ b, 0 ≤ t b)
    (N : ℕ) (hsum : ∑ b, t b = N) :
    ∃ m : γ → ℕ, ∑ b, m b = N ∧ ∀ b, |(m b : ℝ) - t b| ≤ 1 := by
  set f : γ → ℕ := fun b => ⌊t b⌋₊
  have hf_le : ∀ b, (f b : ℝ) ≤ t b := fun b => Nat.floor_le (ht b)
  have hf_gt : ∀ b, t b < f b + 1 := fun b => Nat.lt_floor_add_one (t b)
  have hsf : ∑ b, f b ≤ N := by
    have : ((∑ b, f b : ℕ) : ℝ) ≤ N := by
      push_cast; rw [← hsum]; exact Finset.sum_le_sum fun b _ => hf_le b
    exact_mod_cast this
  have hD : N - ∑ b, f b ≤ (Finset.univ : Finset γ).card := by
    have h1 : (N : ℝ) ≤ ∑ b, (f b : ℝ) + (Finset.univ : Finset γ).card := by
      rw [← hsum, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun b _ => by push_cast; linarith [hf_gt b]
    have : (N : ℝ) ≤ ((∑ b, f b + (Finset.univ : Finset γ).card : ℕ) : ℝ) := by
      push_cast; exact h1
    have := (Nat.cast_le (α := ℝ)).mp this
    omega
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq hD
  refine ⟨fun b => f b + if b ∈ S then 1 else 0, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, hS]
    simp only [Nat.cast_id]
    omega
  · intro b
    have h1 := hf_le b
    have h2 := hf_gt b
    dsimp only
    rw [abs_le]
    split_ifs <;> push_cast <;> constructor <;> linarith

/-- `-(|γ|)/w ≤ N H(m/N) + ∑ m_b ln T_b` (in nats) for a rounding `m` of `N T`. -/
lemma kl_rounding_bound {γ : Type*} [Fintype γ] (m : γ → ℕ) (T : γ → ℝ) (N : ℕ) {w : ℝ}
    (hw : 0 < w) (hT : ∀ b, w ≤ T b) (hTsum : ∑ b, T b = 1) (hm : ∑ b, m b = N)
    (hround : ∀ b, |(m b : ℝ) - N * T b| ≤ 1) :
    -((Fintype.card γ : ℝ) / w) ≤
      (N : ℝ) * ∑ b, Real.negMulLog ((m b : ℝ) / N) + ∑ b, (m b : ℝ) * Real.log (T b) := by
  have hTpos : ∀ b, 0 < T b := fun b => lt_of_lt_of_le hw (hT b)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have hm0 : ∀ b, m b = 0 := by
      intro b
      have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      omega
    simp only [hN, hm0, Nat.cast_zero, zero_mul, div_zero, Real.negMulLog_zero,
      Finset.sum_const_zero, add_zero]
    exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) hw.le)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpt : ∀ b, (N : ℝ) * Real.negMulLog ((m b : ℝ) / N) + (m b : ℝ) * Real.log (T b) ≥
      -(1 / (N * w)) + ((N : ℝ) * T b - m b) := by
    intro b
    have hNT : 0 < (N : ℝ) * T b := mul_pos hNr (hTpos b)
    have hsq : ((m b : ℝ) - N * T b) ^ 2 ≤ 1 := by
      have := hround b
      rw [abs_le] at this
      nlinarith
    have hfrac : ((m b : ℝ) - N * T b) ^ 2 / (N * T b) ≤ 1 / (N * w) := by
      apply div_le_div₀ zero_le_one hsq (mul_pos hNr hw)
      exact mul_le_mul_of_nonneg_left (hT b) hNr.le
    have key : (N : ℝ) * Real.negMulLog ((m b : ℝ) / N) + (m b : ℝ) * Real.log (T b) ≥
        (m b : ℝ) - (m b : ℝ) ^ 2 / (N * T b) := by
      rcases Nat.eq_zero_or_pos (m b) with h0 | hpos
      · simp [h0]
      · have hmr : (0 : ℝ) < m b := Nat.cast_pos.mpr hpos
        have hx : 0 < (m b : ℝ) / (N * T b) := div_pos hmr hNT
        have hlog := Real.log_le_sub_one_of_pos hx
        have heq : (N : ℝ) * Real.negMulLog ((m b : ℝ) / N) + (m b : ℝ) * Real.log (T b) =
            -(m b : ℝ) * Real.log ((m b : ℝ) / (N * T b)) := by
          rw [Real.negMulLog, Real.log_div hmr.ne' hNT.ne', Real.log_div hmr.ne' hNr.ne',
            Real.log_mul hNr.ne' (hTpos b).ne']
          field_simp
          ring
        rw [heq]
        have : (m b : ℝ) * Real.log ((m b : ℝ) / (N * T b)) ≤
            (m b : ℝ) * ((m b : ℝ) / (N * T b) - 1) := mul_le_mul_of_nonneg_left hlog hmr.le
        have e2 : (m b : ℝ) * ((m b : ℝ) / (N * T b) - 1) = (m b : ℝ) ^ 2 / (N * T b) - m b := by
          field_simp
        linarith
    have halg0 : ∀ y : ℝ, y ≠ 0 → (m b : ℝ) - (m b : ℝ) ^ 2 / y =
        -(((m b : ℝ) - y) ^ 2 / y) + (y - m b) := by
      intro y hy; field_simp; ring
    have halg := halg0 _ hNT.ne'
    linarith
  have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hpt b
  rw [Finset.sum_add_distrib] at hsum
  have hz : ∑ b, ((N : ℝ) * T b - m b) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hTsum, mul_one]
    have : ((∑ b, m b : ℕ) : ℝ) = N := by exact_mod_cast hm
    push_cast at this; linarith
  rw [hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_zero] at hsum
  have hfin : (Fintype.card γ : ℝ) * -(1 / (N * w)) ≥ -((Fintype.card γ : ℝ) / w) := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : (Fintype.card γ : ℝ) * (1 / (N * w)) ≤ (Fintype.card γ : ℝ) / w := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hw (by nlinarith)
    linarith
  rw [Finset.sum_add_distrib] at hsum
  rw [Finset.mul_sum]
  linarith

/-- `∑_i f(t_i) = ∑_b #{i : t_i = b} f(b)`. -/
lemma sum_comp_count {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ] (t : ι → γ)
    (f : γ → ℝ) :
    ∑ i, f (t i) = ∑ b, ((Finset.univ.filter (fun i => t i = b)).card : ℝ) * f b := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := t) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f b) (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
    Finset.sum_const, nsmul_eq_mul]

/-- `∏_i f(t_i) = ∏_b f(b)^{#{i : t_i = b}}`. -/
lemma prod_comp_count {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ] (t : ι → γ)
    (f : γ → ℝ) :
    ∏ i, f (t i) = ∏ b, f b ^ (Finset.univ.filter (fun i => t i = b)).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := t) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => f b) (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
    Finset.prod_const]

variable {α : Type uα} {β : Type uβ} [Fintype α] [Fintype β]

/-- Minimum transition probability `w_*`. -/
noncomputable def wmin (W : DMC α β) [Nonempty α] [Nonempty β] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : α × β => W.trans p.1 p.2)

/-- Maximum single-letter log-likelihood ratio `d_W` (bits). -/
noncomputable def dW (W : DMC α β) [Nonempty α] [Nonempty β] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : α × α × β => |Real.logb 2 (W.trans p.1 p.2.2 / W.trans p.2.1 p.2.2)|)

/-- Exponent `q(q-1)v`. -/
noncomputable def Kexp (α β : Type*) [Fintype α] [Fintype β] : ℝ :=
  (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) * Fintype.card β

/-- `c_W = exp(-q(q-1)v/w_*) 2^{-q(q-1)v d_W}`. -/
noncomputable def cW (W : DMC α β) [Nonempty α] [Nonempty β] : ℝ :=
  Real.exp (-(Kexp α β) / wmin W) * (2 : ℝ) ^ (-(Kexp α β) * dW W)

/-- `c_n = c_W (n+1)^{-q(q-1)v}`. -/
noncomputable def cn (W : DMC α β) [Nonempty α] [Nonempty β] (n : ℕ) : ℝ :=
  cW W * ((n : ℝ) + 1) ^ (-(Kexp α β))

lemma wmin_pos (W : DMC α β) [Nonempty α] [Nonempty β] (hW : W.IsPositive) : 0 < wmin W := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun p : α × β => W.trans p.1 p.2)
  rw [wmin, hp]; exact hW _ _

lemma wmin_le (W : DMC α β) [Nonempty α] [Nonempty β] (x : α) (y : β) :
    wmin W ≤ W.trans x y :=
  Finset.inf'_le (fun p : α × β => W.trans p.1 p.2) (Finset.mem_univ (x, y))

lemma abs_log_ratio_le (W : DMC α β) [Nonempty α] [Nonempty β] (hW : W.IsPositive)
    (x x' : α) (y : β) :
    |Real.log (W.trans x y) - Real.log (W.trans x' y)| ≤ dW W * Real.log 2 := by
  have h := Finset.le_sup' (fun p : α × α × β => |Real.logb 2 (W.trans p.1 p.2.2 /
    W.trans p.2.1 p.2.2)|) (Finset.mem_univ (x, x', y))
  simp only at h
  rw [← Real.log_div (hW _ _).ne' (hW _ _).ne']
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, abs_div, abs_of_pos hl2, div_le_iff₀ hl2] at h
  exact h

lemma Kexp_nonneg [Nonempty α] : 0 ≤ Kexp α β := by
  unfold Kexp
  have : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have : (0 : ℝ) ≤ (Fintype.card α : ℝ) - 1 := by linarith
  positivity

lemma dW_nonneg (W : DMC α β) [Nonempty α] [Nonempty β] : 0 ≤ dW W := by
  obtain ⟨x⟩ := ‹Nonempty α›; obtain ⟨y⟩ := ‹Nonempty β›
  exact (abs_nonneg _).trans (Finset.le_sup' (fun p : α × α × β => |Real.logb 2
    (W.trans p.1 p.2.2 / W.trans p.2.1 p.2.2)|) (Finset.mem_univ (x, x, y)))

lemma cW_pos (W : DMC α β) [Nonempty α] [Nonempty β] : 0 < cW W := by
  unfold cW; positivity

lemma cW_le_one (W : DMC α β) [Nonempty α] [Nonempty β] (hW : W.IsPositive) : cW W ≤ 1 := by
  unfold cW
  have h1 : Real.exp (-(Kexp α β) / wmin W) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Kexp_nonneg) (wmin_pos W hW).le
  have h2 : (2 : ℝ) ^ (-(Kexp α β) * dW W) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Kexp_nonneg) (dW_nonneg W))
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = 1 := by ring

lemma cn_pos (W : DMC α β) [Nonempty α] [Nonempty β] (n : ℕ) : 0 < cn W n := by
  unfold cn; have := cW_pos W; positivity

lemma cn_le_one (W : DMC α β) [Nonempty α] [Nonempty β] (hW : W.IsPositive) (n : ℕ) :
    cn W n ≤ 1 := by
  unfold cn
  have h2 : ((n : ℝ) + 1) ^ (-(Kexp α β)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      (neg_nonpos.mpr Kexp_nonneg)
  calc _ ≤ 1 * 1 := mul_le_mul (cW_le_one W hW) h2 (by positivity) zero_le_one
    _ = 1 := by ring

section Split

variable {n : ℕ} {G : Type*} [Fintype G] [DecidableEq G]

/-- Splitting outputs by the coordinate classes of `gr : Fin n → G`. -/
def splitEquiv (gr : Fin n → G) (γ : Type*) :
    (Fin n → γ) ≃ ((g : G) → {h : Fin n // gr h = g} → γ) where
  toFun y g i := y i.1
  invFun z h := z (gr h) ⟨h, rfl⟩
  left_inv y := rfl
  right_inv z := by
    funext g i
    obtain ⟨h, rfl⟩ := i
    rfl

lemma prod_split (gr : Fin n → G) (F : Fin n → ℝ) :
    ∏ h, F h = ∏ g, ∏ i : {h : Fin n // gr h = g}, F i.1 :=
  (Fintype.prod_fiberwise gr F).symm

lemma sum_split (gr : Fin n → G) (F : Fin n → ℝ) :
    ∑ h, F h = ∑ g, ∑ i : {h : Fin n // gr h = g}, F i.1 :=
  (Fintype.sum_fiberwise gr F).symm

end Split

/-- **Lemma 2** (lower bound): `c_n w(u, v') ≤ ∑ min(P_u, P_{v'})`. -/
theorem overlap2_ge (hTC : TypeClassLowerBound.{0, uβ}) [DecidableEq α] [DecidableEq β]
    [Nonempty α] [Nonempty β] (W : DMC α β) (hW : W.IsPositive) {n : ℕ} (u v : Fin n → α) :
    cn W n * chernoffCoeff W u v ≤ overlap2 W u v := by
  classical
  obtain ⟨s, hs, hmin⟩ := exists_interior_min W hW u v
  have hwc := chernoffCoeff_eq_of_isMinOn W u v (Set.Ioo_subset_Icc_self hs) hmin
  have hstat := stationarity W hW u v hs hmin
  have hs0 : 0 ≤ s := hs.1.le
  have hs1 : s ≤ 1 := hs.2.le
  set gr : Fin n → α × α := fun h => (u h, v h) with hgr
  set N : α × α → ℕ := fun g => Fintype.card {h : Fin n // gr h = g} with hN
  set Z : α × α → ℝ := fun g => Zs W g.1 g.2 s with hZ
  set T : α × α → β → ℝ := fun g b => W.trans g.1 b ^ s * W.trans g.2 b ^ (1 - s) / Z g with hT
  set ℓ : α × α → β → ℝ := fun g b => Real.log (W.trans g.1 b) - Real.log (W.trans g.2 b)
    with hℓ
  have hZpos : ∀ g, 0 < Z g := fun g => Zs_pos W hW _ _ _
  have hZle : ∀ g, Z g ≤ 1 := fun g => Zs_le_one W _ _ hs0 hs1
  have hTsum : ∀ g, ∑ b, T g b = 1 := by
    intro g; simp only [hT]; rw [← Finset.sum_div]; exact div_self (hZpos g).ne'
  have hTge : ∀ g b, wmin W ≤ T g b := by
    intro g b
    simp only [hT]
    rw [le_div_iff₀ (hZpos g)]
    have hgm : min (W.trans g.1 b) (W.trans g.2 b) ≤ W.trans g.1 b ^ s * W.trans g.2 b ^ (1 - s) :=
      by
      have h0 : 0 ≤ min (W.trans g.1 b) (W.trans g.2 b) := le_min (W.nonneg _ _) (W.nonneg _ _)
      calc min (W.trans g.1 b) (W.trans g.2 b)
          = min (W.trans g.1 b) (W.trans g.2 b) ^ s *
              min (W.trans g.1 b) (W.trans g.2 b) ^ (1 - s) := by
            rw [← Real.rpow_add' h0 (by norm_num)]; simp
        _ ≤ _ := mul_le_mul (Real.rpow_le_rpow h0 (min_le_left _ _) hs0)
            (Real.rpow_le_rpow h0 (min_le_right _ _) (by linarith)) (Real.rpow_nonneg h0 _)
            (Real.rpow_nonneg (W.nonneg _ _) _)
    have hwm : wmin W ≤ min (W.trans g.1 b) (W.trans g.2 b) :=
      le_min (wmin_le W _ _) (wmin_le W _ _)
    calc wmin W * Z g ≤ wmin W * 1 := mul_le_mul_of_nonneg_left (hZle g) (wmin_pos W hW).le
      _ ≤ _ := by linarith
  -- stationarity in grouped form
  have hstatg : ∑ g, (N g : ℝ) * ∑ b, T g b * ℓ g b = 0 := by
    rw [sum_split gr] at hstat
    rw [← hstat]
    refine Finset.sum_congr rfl fun g _ => ?_
    have : ∀ i : {h : Fin n // gr h = g},
        dZs W (u i.1) (v i.1) s / Zs W (u i.1) (v i.1) s = ∑ b, T g b * ℓ g b := by
      rintro ⟨h, rfl⟩
      simp only [dZs, hT, hℓ, hZ, gr]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- rounding
  have hround : ∀ g, ∃ m : β → ℕ, ∑ b, m b = N g ∧ ∀ b, |(m b : ℝ) - N g * T g b| ≤ 1 := by
    intro g
    refine exists_rounding (fun b => (N g : ℝ) * T g b) (fun b => ?_) (N g) ?_
    · exact mul_nonneg (Nat.cast_nonneg _) ((wmin_pos W hW).le.trans (hTge g b))
    · rw [← Finset.mul_sum, hTsum, mul_one]
  choose m hmsum hmround using hround
  -- the restricted output set
  set TC : (g : α × α) → Finset ({h : Fin n // gr h = g} → β) := fun g =>
    Finset.univ.filter (fun t => ∀ b, (Finset.univ.filter (fun i => t i = b)).card = m g b)
    with hTC'
  set E : (g : α × α) → Finset ({h : Fin n // gr h = g} → β) := fun g =>
    if g.1 = g.2 then Finset.univ else TC g with hE
  set e := splitEquiv gr β
  set P : ((g : α × α) → {h : Fin n // gr h = g} → β) → ℝ := fun z => law W u (e.symm z)
  set Q : ((g : α × α) → {h : Fin n // gr h = g} → β) → ℝ := fun z => law W v (e.symm z)
  have hPprod : ∀ z, P z = ∏ g, ∏ i : {h : Fin n // gr h = g}, W.trans g.1 (z g i) := by
    intro z
    simp only [P, law, DMC.power]
    rw [prod_split gr]
    refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨h, rfl⟩ := i; rfl
  have hQprod : ∀ z, Q z = ∏ g, ∏ i : {h : Fin n // gr h = g}, W.trans g.2 (z g i) := by
    intro z
    simp only [Q, law, DMC.power]
    rw [prod_split gr]
    refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨h, rfl⟩ := i; rfl
  have hPpos : ∀ z, 0 < P z := fun z => law_pos W hW _ _
  have hQpos : ∀ z, 0 < Q z := fun z => law_pos W hW _ _
  -- log-likelihood ratio on the restricted set
  set Kd : ℝ := Kexp α β * dW W * Real.log 2 with hKd
  have hLam : ∀ z ∈ Fintype.piFinset E, |Real.log (P z) - Real.log (Q z)| ≤ Kd := by
    intro z hz
    have hlogP : Real.log (P z) = ∑ g, ∑ i : {h : Fin n // gr h = g},
        Real.log (W.trans g.1 (z g i)) := by
      rw [hPprod, Real.log_prod (fun g _ => (Finset.prod_pos fun i _ => hW _ _).ne')]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Real.log_prod (fun i _ => (hW _ _).ne')]
    have hlogQ : Real.log (Q z) = ∑ g, ∑ i : {h : Fin n // gr h = g},
        Real.log (W.trans g.2 (z g i)) := by
      rw [hQprod, Real.log_prod (fun g _ => (Finset.prod_pos fun i _ => hW _ _).ne')]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Real.log_prod (fun i _ => (hW _ _).ne')]
    have hgroup : ∀ g, ∑ i : {h : Fin n // gr h = g}, (Real.log (W.trans g.1 (z g i)) -
        Real.log (W.trans g.2 (z g i))) = ∑ b, (m g b : ℝ) * ℓ g b := by
      intro g
      have hzg := Fintype.mem_piFinset.mp hz g
      rw [sum_comp_count (z g) (fun b => Real.log (W.trans g.1 b) - Real.log (W.trans g.2 b))]
      by_cases hgg : g.1 = g.2
      · simp [hℓ, hgg]
      · simp only [hE, hgg, if_false, hTC', Finset.mem_filter, Finset.mem_univ, true_and] at hzg
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hzg b]
    have hdiff : Real.log (P z) - Real.log (Q z) =
        ∑ g, ∑ b, ((m g b : ℝ) - N g * T g b) * ℓ g b := by
      rw [hlogP, hlogQ, ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib, hgroup]
      have : ∑ g, ∑ b, ((m g b : ℝ) - N g * T g b) * ℓ g b =
          ∑ g, ∑ b, (m g b : ℝ) * ℓ g b - ∑ g, (N g : ℝ) * ∑ b, T g b * ℓ g b := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [this, hstatg, sub_zero]
    rw [hdiff]
    calc |∑ g, ∑ b, ((m g b : ℝ) - N g * T g b) * ℓ g b|
        ≤ ∑ g, ∑ b, |((m g b : ℝ) - N g * T g b) * ℓ g b| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ =>
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ g : α × α, ∑ _b : β, (if g.1 = g.2 then 0 else dW W * Real.log 2) := by
          refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul]
          split_ifs with hgg
          · simp [hℓ, hgg]
          · calc |(m g b : ℝ) - N g * T g b| * |ℓ g b| ≤ 1 * (dW W * Real.log 2) :=
                  mul_le_mul (hmround g b) (abs_log_ratio_le W hW _ _ _) (abs_nonneg _)
                    zero_le_one
              _ = _ := one_mul _
      _ = Kd := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, zero_add,
            Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun g : α × α => ¬ g.1 = g.2)).card =
              Fintype.card α * Fintype.card α - Fintype.card α := by
            have hfo : (Finset.univ.filter (fun g : α × α => ¬ g.1 = g.2)) =
                (Finset.univ : Finset α).offDiag := by ext g; simp [Finset.mem_offDiag]
            rw [hfo, Finset.offDiag_card, Finset.card_univ]
          rw [hcard, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, hKd, Kexp]
          ring
  -- pointwise lower bound of min by the tilted product
  have hmin_ge : ∀ z ∈ Fintype.piFinset E,
      Real.exp (-Kd) * (P z ^ s * Q z ^ (1 - s)) ≤ min (P z) (Q z) := by
    intro z hz
    have hl := hLam z hz
    rw [abs_le] at hl
    rw [rpow_mul_rpow_eq_exp (hPpos z) (hQpos z), ← Real.exp_add]
    have hP := Real.exp_log (hPpos z)
    have hQ := Real.exp_log (hQpos z)
    rcases le_total (P z) (Q z) with h | h
    · rw [min_eq_left h]
      have : Real.log (P z) ≤ Real.log (Q z) := Real.log_le_log (hPpos z) h
      refine le_trans (Real.exp_le_exp.mpr ?_) (le_of_eq hP)
      nlinarith [mul_nonneg hs0 (sub_nonneg.mpr this), hl.1, hl.2]
    · rw [min_eq_right h]
      have : Real.log (Q z) ≤ Real.log (P z) := Real.log_le_log (hQpos z) h
      refine le_trans (Real.exp_le_exp.mpr ?_) (le_of_eq hQ)
      nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr this), hl.1, hl.2]
  -- the tilted product factorizes over groups
  set φ : (g : α × α) → ({h : Fin n // gr h = g} → β) → ℝ := fun g t =>
    ∏ i, W.trans g.1 (t i) ^ s * W.trans g.2 (t i) ^ (1 - s) with hφ
  have htilt : ∀ z, P z ^ s * Q z ^ (1 - s) = ∏ g, φ g (z g) := by
    intro z
    rw [hPprod, hQprod, ← Real.finsetProd_rpow _ _ (fun g _ => Finset.prod_nonneg
      fun i _ => W.nonneg _ _), ← Real.finsetProd_rpow _ _ (fun g _ => Finset.prod_nonneg
      fun i _ => W.nonneg _ _), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun g _ => ?_
    rw [← Real.finsetProd_rpow _ _ (fun i _ => W.nonneg _ _),
      ← Real.finsetProd_rpow _ _ (fun i _ => W.nonneg _ _), ← Finset.prod_mul_distrib]
  -- per-group lower bound
  set c0 : ℝ := ((n : ℝ) + 1) ^ (-(Fintype.card β : ℝ)) * Real.exp (-(Fintype.card β : ℝ) /
    wmin W) with hc0
  have hc0pos : 0 < c0 := by positivity
  have hgroup_lb : ∀ g, (if g.1 = g.2 then 1 else c0) * Z g ^ N g ≤ ∑ t ∈ E g, φ g t := by
    intro g
    by_cases hgg : g.1 = g.2
    · simp only [hE, hgg, if_true, one_mul]
      have hZ1 : Z g = 1 := by simp only [hZ]; rw [hgg]; exact Zs_self W hW _ _
      rw [hZ1, one_pow]
      have : ∀ t : {h : Fin n // gr h = g} → β, φ g t = ∏ i, W.trans g.2 (t i) := by
        intro t; simp only [hφ, hgg]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Real.rpow_add (hW _ _)]; simp
      simp_rw [this]
      rw [← Fintype.prod_sum]
      simp [W.sum_one]
    · simp only [hE, hgg, if_false]
      have hφeq : ∀ t ∈ TC g, φ g t = Z g ^ N g * ∏ b, T g b ^ m g b := by
        intro t ht
        simp only [hTC', Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [hφ]
        rw [prod_comp_count t (fun b => W.trans g.1 b ^ s * W.trans g.2 b ^ (1 - s))]
        simp_rw [ht]
        have : ∀ b, W.trans g.1 b ^ s * W.trans g.2 b ^ (1 - s) = Z g * T g b := by
          intro b; simp only [hT]; field_simp [(hZpos g).ne']
        simp_rw [this, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hmsum]
      rw [Finset.sum_congr rfl hφeq, Finset.sum_const, nsmul_eq_mul]
      -- cited type-class bound
      have hcard := hTC {h : Fin n // gr h = g} β (m g) (hmsum g)
      have hNle : (N g : ℝ) ≤ n := by
        have : N g ≤ n := by
          simp only [hN]
          exact (Fintype.card_subtype_le _).trans (by simp)
        exact_mod_cast this
      have hkl := kl_rounding_bound (m g) (T g) (N g) (wmin_pos W hW) (hTge g) (hTsum g)
        (hmsum g) (hmround g)
      have hprodT : ∏ b, T g b ^ m g b = Real.exp (∑ b, (m g b : ℝ) * Real.log (T g b)) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (lt_of_lt_of_le (wmin_pos W hW)
          (hTge g b))]
        ring_nf
      have hTCcard : (TC g).card = (Finset.univ.filter (fun t : {h : Fin n // gr h = g} → β =>
          ∀ b, (Finset.univ.filter (fun i => t i = b)).card = m g b)).card := rfl
      rw [hprodT]
      have hZN : 0 ≤ Z g ^ N g := pow_nonneg (hZpos g).le _
      have hpowN : ((n : ℝ) + 1) ^ (-(Fintype.card β : ℝ)) ≤
          ((N g : ℝ) + 1) ^ (-(Fintype.card β : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
          (neg_nonpos.mpr (Nat.cast_nonneg _))
      calc c0 * Z g ^ N g
          = ((n : ℝ) + 1) ^ (-(Fintype.card β : ℝ)) * Real.exp (-(Fintype.card β : ℝ) / wmin W) *
              Z g ^ N g := rfl
        _ ≤ ((N g : ℝ) + 1) ^ (-(Fintype.card β : ℝ)) *
              Real.exp ((N g : ℝ) * ∑ b, Real.negMulLog ((m g b : ℝ) / N g) +
                ∑ b, (m g b : ℝ) * Real.log (T g b)) * Z g ^ N g := by
            apply mul_le_mul_of_nonneg_right _ hZN
            apply mul_le_mul hpowN (Real.exp_le_exp.mpr (by rw [neg_div]; exact hkl))
              (by positivity) (by positivity)
        _ = (((N g : ℝ) + 1) ^ (-(Fintype.card β : ℝ)) *
              Real.exp ((N g : ℝ) * ∑ b, Real.negMulLog ((m g b : ℝ) / N g))) *
              (Z g ^ N g * Real.exp (∑ b, (m g b : ℝ) * Real.log (T g b))) := by
            rw [Real.exp_add]; ring
        _ ≤ ((TC g).card : ℝ) * (Z g ^ N g * Real.exp (∑ b, (m g b : ℝ) * Real.log (T g b))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [hTCcard]
            simpa [hN, Fintype.card_subtype] using hcard
  -- assemble
  have hw_prod : chernoffFun W u v s = ∏ g, Z g ^ N g := by
    rw [chernoffFun_eq_prod, prod_split gr]
    refine Finset.prod_congr rfl fun g _ => ?_
    rw [Finset.prod_congr rfl (g := fun _ => Z g) (fun i _ => by obtain ⟨h, rfl⟩ := i; rfl),
      Finset.prod_const, Finset.card_univ]
  have hkappa : ∏ g : α × α, (if g.1 = g.2 then (1 : ℝ) else c0) =
      c0 ^ (Fintype.card α * Fintype.card α - Fintype.card α) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have hfo : (Finset.univ.filter (fun g : α × α => ¬ g.1 = g.2)) =
        (Finset.univ : Finset α).offDiag := by ext g; simp [Finset.mem_offDiag]
    rw [hfo, Finset.offDiag_card, Finset.card_univ]
  have hc0pow : c0 ^ (Fintype.card α * Fintype.card α - Fintype.card α) =
      ((n : ℝ) + 1) ^ (-(Kexp α β)) * Real.exp (-(Kexp α β) / wmin W) := by
    have hq : (1 : ℕ) ≤ Fintype.card α := Fintype.card_pos
    set k := Fintype.card α * Fintype.card α - Fintype.card α
    have hk : (k : ℝ) = (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) := by
      simp only [k]; rw [Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]; ring
    rw [hc0, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (Real.exp _),
      ← Real.rpow_mul (by positivity), ← Real.exp_mul, hk, Kexp]
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hKd2 : Real.exp (-Kd) = (2 : ℝ) ^ (-(Kexp α β) * dW W) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hKd]; congr 1; ring
  calc cn W n * chernoffCoeff W u v
      = Real.exp (-Kd) * (∏ g : α × α, (if g.1 = g.2 then (1 : ℝ) else c0)) *
          ∏ g, Z g ^ N g := by
        rw [hkappa, hc0pow, hKd2, hwc, hw_prod, cn, cW]; ring
    _ = Real.exp (-Kd) * ∏ g, ((if g.1 = g.2 then (1 : ℝ) else c0) * Z g ^ N g) := by
        rw [Finset.prod_mul_distrib]; ring
    _ ≤ Real.exp (-Kd) * ∏ g, ∑ t ∈ E g, φ g t := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        refine Finset.prod_le_prod₀ (fun g _ => mul_nonneg ?_ (pow_nonneg (hZpos g).le _))
          (fun g _ => hgroup_lb g)
        split_ifs
        · exact zero_le_one
        · exact hc0pos.le
    _ = Real.exp (-Kd) * ∑ z ∈ Fintype.piFinset E, ∏ g, φ g (z g) := by
        rw [Finset.prod_univ_sum]
    _ = ∑ z ∈ Fintype.piFinset E, Real.exp (-Kd) * (P z ^ s * Q z ^ (1 - s)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by rw [htilt]
    _ ≤ ∑ z ∈ Fintype.piFinset E, min (P z) (Q z) := Finset.sum_le_sum hmin_ge
    _ ≤ ∑ z, min (P z) (Q z) := Finset.sum_le_univ_sum_of_nonneg fun z =>
        le_min (hPpos z).le (hQpos z).le
    _ = overlap2 W u v := by
        unfold overlap2
        exact Fintype.sum_equiv e.symm _ _ (fun z => rfl)

/-- **Lemma 2** (uniform polynomial pairwise-overlap bound). -/
theorem poly_overlap (hTC : TypeClassLowerBound.{0, uβ}) [DecidableEq α] [DecidableEq β]
    [Nonempty α] [Nonempty β] (W : DMC α β) (hW : W.IsPositive) {n : ℕ} (u v : Fin n → α) :
    cn W n * chernoffCoeff W u v ≤ overlap2 W u v ∧ overlap2 W u v ≤ chernoffCoeff W u v :=
  ⟨overlap2_ge hTC W hW u v, overlap2_le_chernoffCoeff W hW u v⟩

end InfoTheory.PaperProofs.DmcReliabilityLimitDistance
