import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.Defs
import InfoTheory.Bridge.Mathlib
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Known.Entropy

/-!
# Basic Corner Infrastructure and Elementary Lemmas (Lemmas 1–3, Proposition 1)

Formalizes:
- **Lemma 1** (`lem_corner_exists_sw`, `lem_corner_exists_si`): monotonicity, boundedness,
  existence and finiteness of `E_↗(P)` and `lim_{R₁ ↑ log₂ |X|} E_SI(P, R₁)`.
- **Lemma 2** (`lem_envelope_equiv`, `hatE1_eq_E1Star_of_card_two`): affine equivalence of
  source and channel concave envelopes, and `Ê₁(P) = E₁*(P)` when `|X| = 2`.
- **Proposition 1** (`prop_classical_corner_Er`, `prop_classical_corner_Esp`): exact closed-form
  values of `E_r^SW` and `E_sp^SW` at the corner `(log₂ |X|, log₂ |Y|)`.
- **Lemma 3** (`lem_sym_test`): tilted Chebyshev lower bound for symmetric binary hypothesis
  testing with zero tilted mean log-likelihood ratio.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.SlepianWolfErrorExponent
open InfoTheory.Known.Certificates.SlepianWolfErrorExponent

namespace InfoTheory.PaperProofs.SlepianWolfHighRateCorner

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-! ### Helper lemmas for `log2` and `ProbDist` -/

lemma log2_eq_logb (x : ℝ) : log2 x = Real.logb 2 x := rfl

lemma log2_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2
  rw [Real.log_mul hx.ne' hy.ne', add_div]

lemma log2_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x / y) = log2 x - log2 y := by
  unfold log2
  rw [Real.log_div hx.ne' hy.ne', sub_div]

lemma log2_sqrt {x : ℝ} (hx : 0 ≤ x) : log2 (Real.sqrt x) = log2 x / 2 := by
  unfold log2
  rw [Real.log_sqrt hx]
  ring

lemma log2_pow (x : ℝ) (n : ℕ) : log2 (x ^ n) = (n : ℝ) * log2 x := by
  unfold log2
  rw [Real.log_pow, mul_div_assoc]

lemma log2_rpow {x : ℝ} (hx : 0 < x) (y : ℝ) : log2 (x ^ y) = y * log2 x := by
  unfold log2
  rw [Real.log_rpow hx, mul_div_assoc]

lemma log2_two : log2 2 = 1 := by
  unfold log2
  exact div_self (Real.log_pos one_lt_two).ne'

lemma log2_two_rpow (y : ℝ) : log2 ((2 : ℝ) ^ y) = y := by
  rw [log2_rpow (by norm_num), log2_two, mul_one]

lemma two_rpow_log2 {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ (log2 x) = x := by
  exact Real.rpow_logb (by norm_num) (by norm_num) hx

lemma log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  Real.logb_le_logb_of_le one_lt_two hx hxy

lemma log2_lt_log2 {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y :=
  Real.logb_lt_logb one_lt_two hx hxy

lemma log2_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    log2 (∏ i ∈ s, f i) = ∑ i ∈ s, log2 (f i) := by
  unfold log2
  rw [Real.log_prod (fun i hi => (hf i hi).ne'), Finset.sum_div]

lemma probDist_fst_pos [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) (x : X) : 0 < P.fst.pmf x :=
  Finset.sum_pos (fun y _ => hpos x y) Finset.univ_nonempty

lemma probDist_snd_pos [Nonempty X] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) (y : Y) : 0 < P.snd.pmf y :=
  Finset.sum_pos (fun x _ => hpos x y) Finset.univ_nonempty

lemma bhattKernelX_pos [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) (x x' : X) : 0 < bhattKernelX P x x' := by
  unfold bhattKernelX
  exact Finset.sum_pos (fun y _ => Real.sqrt_pos.mpr (mul_pos (hpos x y) (hpos x' y)))
    Finset.univ_nonempty

lemma bhattCoeff_pos [Nonempty Y] (W : DMC X Y)
    (hpos : ∀ x y, 0 < W.trans x y) (x x' : X) : 0 < bhattCoeff W x x' := by
  unfold bhattCoeff
  exact Finset.sum_pos (fun y _ => Real.sqrt_pos.mpr (mul_pos (hpos x y) (hpos x' y)))
    Finset.univ_nonempty

lemma bhattCoeff_le_one (W : DMC X Y) (x x' : X) : bhattCoeff W x x' ≤ 1 := by
  unfold bhattCoeff
  have h1 : ∀ y : Y, Real.sqrt (W.trans x y * W.trans x' y) ≤
      (W.trans x y + W.trans x' y) / 2 := fun y => by
    have ha := W.nonneg x y
    have hb := W.nonneg x' y
    have hsq : (Real.sqrt (W.trans x y) - Real.sqrt (W.trans x' y)) ^ 2 ≥ 0 := sq_nonneg _
    rw [Real.sqrt_mul ha]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  calc ∑ y : Y, Real.sqrt (W.trans x y * W.trans x' y)
      ≤ ∑ y : Y, (W.trans x y + W.trans x' y) / 2 := Finset.sum_le_sum fun y _ => h1 y
    _ = (∑ y : Y, W.trans x y + ∑ y : Y, W.trans x' y) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = 1 := by rw [W.sum_one x, W.sum_one x']; norm_num

lemma bhattCoeff_self (W : DMC X Y) (x : X) : bhattCoeff W x x = 1 := by
  unfold bhattCoeff
  simp_rw [Real.sqrt_mul_self (W.nonneg x _)]
  exact W.sum_one x

lemma channelBhattDist_nonneg [Nonempty Y] (W : DMC X Y)
    (hpos : ∀ x y, 0 < W.trans x y) (x x' : X) : 0 ≤ channelBhattDist W x x' := by
  unfold channelBhattDist
  have hle : log2 (bhattCoeff W x x') ≤ log2 1 :=
    log2_le_log2 (bhattCoeff_pos W hpos x x') (bhattCoeff_le_one W x x')
  have h0 : log2 1 = 0 := by simp [log2]
  linarith

lemma channelBhattDist_self (W : DMC X Y) (x : X) : channelBhattDist W x x = 0 := by
  unfold channelBhattDist
  rw [bhattCoeff_self W x]
  simp [log2]

lemma channelBhattDist_symm (W : DMC X Y) (x x' : X) :
    channelBhattDist W x x' = channelBhattDist W x' x := by
  unfold channelBhattDist bhattCoeff
  congr 2; exact Finset.sum_congr rfl fun y _ => by rw [mul_comm]

/-! ### Symmetry of `slepianWolfErrorExponent` and comparison with `siErrorExponent` -/

lemma swCodeError_swap [DecidableEq X] [DecidableEq Y] (P : ProbDist (X × Y))
    (n M₁ M₂ : ℕ) (f : (Fin n → X) → Fin M₁) (g : (Fin n → Y) → Fin M₂)
    (dec : Fin M₁ × Fin M₂ → (Fin n → X) × (Fin n → Y)) :
    swCodeError (swapDist P) n M₂ M₁ g f (fun m => ((dec (m.2, m.1)).2, (dec (m.2, m.1)).1)) =
      swCodeError P n M₁ M₂ f g dec := by
  unfold swCodeError swapDist
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hiff : (((dec (f x, g y)).2, (dec (f x, g y)).1) ≠ (y, x)) ↔ (dec (f x, g y) ≠ (x, y)) := by
    constructor <;> intro h heq <;> apply h
    · rw [heq]
    · exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
  by_cases h : dec (f x, g y) ≠ (x, y)
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

lemma swMinError_swap [DecidableEq X] [DecidableEq Y] (P : ProbDist (X × Y))
    (n M₁ M₂ : ℕ) :
    swMinError (swapDist P) n M₂ M₁ = swMinError P n M₁ M₂ := by
  unfold swMinError
  congr 1
  ext e
  constructor
  · rintro ⟨g, f, dec, rfl⟩
    refine ⟨f, g, fun m => ((dec (m.2, m.1)).2, (dec (m.2, m.1)).1), ?_⟩
    have := swCodeError_swap (swapDist P) n M₂ M₁ g f dec
    simpa [swapDist_swapDist] using this.symm
  · rintro ⟨f, g, dec, rfl⟩
    exact ⟨g, f, fun m => ((dec (m.2, m.1)).2, (dec (m.2, m.1)).1),
      (swCodeError_swap P n M₁ M₂ f g dec).symm⟩

theorem slepianWolfErrorExponent_swap [DecidableEq X] [DecidableEq Y] (P : ProbDist (X × Y))
    (R₁ R₂ : ℝ) :
    slepianWolfErrorExponent (swapDist P) R₂ R₁ = slepianWolfErrorExponent P R₁ R₂ := by
  unfold slepianWolfErrorExponent
  congr 1
  ext E
  simp_rw [swMinError_swap]

lemma siCodeError_nonneg [DecidableEq X] (P : ProbDist (X × Y)) (n M₁ : ℕ)
    (f : (Fin n → X) → Fin M₁) (dec : Fin M₁ × (Fin n → Y) → (Fin n → X)) :
    0 ≤ siCodeError P n M₁ f dec := by
  unfold siCodeError
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun i _ => P.nonneg _
  · exact le_rfl

lemma siMinError_bddBelow [DecidableEq X] (P : ProbDist (X × Y)) (n M₁ : ℕ) :
    BddBelow { e : ℝ | ∃ (f : (Fin n → X) → Fin M₁)
      (dec : Fin M₁ × (Fin n → Y) → (Fin n → X)), e = siCodeError P n M₁ f dec } := by
  refine ⟨0, ?_⟩
  rintro e ⟨f, dec, rfl⟩
  exact siCodeError_nonneg P n M₁ f dec

lemma siCodeError_le_one [DecidableEq X] (P : ProbDist (X × Y)) (n M₁ : ℕ)
    (f : (Fin n → X) → Fin M₁) (dec : Fin M₁ × (Fin n → Y) → (Fin n → X)) :
    siCodeError P n M₁ f dec ≤ 1 := by
  unfold siCodeError
  have htot : ∑ x : Fin n → X, ∑ y : Fin n → Y, ∏ i : Fin n, P.pmf (x i, y i) = 1 := by
    let e : ((Fin n → X) × (Fin n → Y)) ≃ (Fin n → X × Y) :=
      { toFun := fun xy i => (xy.1 i, xy.2 i)
        invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_prod_type',
      Fintype.sum_equiv e (fun xy => ∏ i : Fin n, P.pmf (xy.1 i, xy.2 i))
        (fun z => ∏ i : Fin n, P.pmf (z i)) (fun _ => rfl),
      ← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => P.sum_one
  calc ∑ x : Fin n → X, ∑ y : Fin n → Y,
        (if dec (f x, y) ≠ x then ∏ i : Fin n, P.pmf (x i, y i) else 0)
      ≤ ∑ x : Fin n → X, ∑ y : Fin n → Y, ∏ i : Fin n, P.pmf (x i, y i) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · exact le_rfl
        · exact Finset.prod_nonneg fun i _ => P.nonneg _
    _ = 1 := htot

lemma siMinError_le_one [DecidableEq X] [Nonempty X] (P : ProbDist (X × Y))
    (n M₁ : ℕ) (hM₁ : 0 < M₁) : siMinError P n M₁ ≤ 1 := by
  unfold siMinError
  let f₀ : (Fin n → X) → Fin M₁ := fun _ => ⟨0, hM₁⟩
  let dec₀ : Fin M₁ × (Fin n → Y) → (Fin n → X) := fun _ _ => Classical.arbitrary X
  exact le_trans (csInf_le (siMinError_bddBelow P n M₁) ⟨f₀, dec₀, rfl⟩)
    (siCodeError_le_one P n M₁ f₀ dec₀)

/-- `P_e^SI(P, n, M₁) ≤ P_e*(P, n, M₁, M₂)` for all `M₂ > 0`. -/
lemma siMinError_le_swMinError [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (n M₁ M₂ : ℕ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    siMinError P n M₁ ≤ swMinError P n M₁ M₂ := by
  unfold swMinError
  have hne : ({ e : ℝ | ∃ (f : (Fin n → X) → Fin M₁) (g : (Fin n → Y) → Fin M₂)
      (dec : Fin M₁ × Fin M₂ → (Fin n → X) × (Fin n → Y)),
      e = swCodeError P n M₁ M₂ f g dec }).Nonempty :=
    ⟨swCodeError P n M₁ M₂ (fun _ => ⟨0, hM₁⟩) (fun _ => ⟨0, hM₂⟩)
      (fun _ => (fun _ => Classical.arbitrary X, fun _ => Classical.arbitrary Y)),
      ⟨_, _, _, rfl⟩⟩
  refine le_csInf hne ?_
  rintro e ⟨f, g, dec, rfl⟩
  let decSI : Fin M₁ × (Fin n → Y) → (Fin n → X) := fun my => (dec (my.1, g my.2)).1
  have hle : siMinError P n M₁ ≤ siCodeError P n M₁ f decSI :=
    csInf_le (siMinError_bddBelow P n M₁) ⟨f, decSI, rfl⟩
  refine le_trans hle ?_
  unfold siCodeError swCodeError
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases h1 : decSI (f x, y) ≠ x
  · have h2 : dec (f x, g y) ≠ (x, y) := fun heq => h1 (by simp [decSI, heq])
    simp [h1, h2]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact Finset.prod_nonneg fun i _ => P.nonneg _
    · exact le_rfl

/-- Pigeonhole lower bound for one-sided side-information coding. -/
lemma siMinError_ge_minP_pow [DecidableEq X] [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (hpos : ∀ x y, 0 < P.pmf (x, y))
    (n M₁ : ℕ) (hM₁ : 0 < M₁) (hlt : M₁ < (Fintype.card X) ^ n) :
    (minP P) ^ n ≤ siMinError P n M₁ := by
  have hmin_nonneg : 0 ≤ minP P := (minP_pos P hpos).le
  unfold siMinError
  have hne : ({ e : ℝ | ∃ (f : (Fin n → X) → Fin M₁)
      (dec : Fin M₁ × (Fin n → Y) → (Fin n → X)),
      e = siCodeError P n M₁ f dec }).Nonempty :=
    ⟨siCodeError P n M₁ (fun _ => ⟨0, hM₁⟩) (fun _ _ => Classical.arbitrary X), ⟨_, _, rfl⟩⟩
  refine le_csInf hne ?_
  rintro e ⟨f, dec, rfl⟩
  have hcard : Fintype.card (Fin M₁) < Fintype.card (Fin n → X) := by simp [hlt]
  obtain ⟨x₁, x₂, hne_x, hfx⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let y₀ : Fin n → Y := fun _ => Classical.arbitrary Y
  have hex : ∃ x : Fin n → X, dec (f x, y₀) ≠ x := by
    by_cases h1 : dec (f x₁, y₀) = x₁
    · exact ⟨x₂, by rw [← hfx, h1]; exact hne_x⟩
    · exact ⟨x₁, h1⟩
  obtain ⟨xstar, hxstar⟩ := hex
  have hprod_ge : (minP P) ^ n ≤ ∏ i : Fin n, P.pmf (xstar i, y₀ i) := by
    calc (minP P) ^ n = ∏ _i : Fin n, minP P := by simp
      _ ≤ ∏ i : Fin n, P.pmf (xstar i, y₀ i) :=
          Finset.prod_le_prod₀ (fun _ _ => hmin_nonneg) fun i _ => minP_le P (xstar i) (y₀ i)
  unfold siCodeError
  calc (minP P) ^ n ≤ ∏ i : Fin n, P.pmf (xstar i, y₀ i) := hprod_ge
    _ = (if dec (f xstar, y₀) ≠ xstar then ∏ i : Fin n, P.pmf (xstar i, y₀ i) else 0) := by
        simp [hxstar]
    _ ≤ ∑ y : Fin n → Y,
          if dec (f xstar, y) ≠ xstar then ∏ i : Fin n, P.pmf (xstar i, y i) else 0 :=
        Finset.single_le_sum
          (f := fun y : Fin n → Y =>
            if dec (f xstar, y) ≠ xstar then ∏ i : Fin n, P.pmf (xstar i, y i) else 0)
          (fun y _ => by
            split_ifs
            · exact Finset.prod_nonneg fun i _ => P.nonneg _
            · exact le_rfl) (Finset.mem_univ y₀)
    _ ≤ ∑ x : Fin n → X, ∑ y : Fin n → Y,
          if dec (f x, y) ≠ x then ∏ i : Fin n, P.pmf (x i, y i) else 0 :=
        Finset.single_le_sum
          (f := fun x : Fin n → X => ∑ y : Fin n → Y,
            if dec (f x, y) ≠ x then ∏ i : Fin n, P.pmf (x i, y i) else 0)
          (fun x _ => Finset.sum_nonneg fun y _ => by
            split_ifs
            · exact Finset.prod_nonneg fun i _ => P.nonneg _
            · exact le_rfl) (Finset.mem_univ xstar)

lemma zero_mem_siExpSet [DecidableEq X] [Nonempty X] (P : ProbDist (X × Y)) (R₁ : ℝ) :
    (0 : ℝ) ∈ { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
      siMinError P n M₁ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  dsimp only
  have hM₁ : 0 < Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * (0 - ε)) :=
    Real.one_le_rpow (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  exact le_trans (siMinError_le_one P n _ hM₁) hpow

lemma siExp_le_neg_log_minP [DecidableEq X] [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (hpos : ∀ x y, 0 < P.pmf (x, y)) {R₁ E : ℝ}
    (hR₁_nonneg : 0 ≤ R₁) (hR₁_lt : R₁ < log2 (Fintype.card X : ℝ))
    (hE : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
      siMinError P n M₁ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε))) :
    E ≤ -log2 (minP P) := by
  have hmin_pos : 0 < minP P := minP_pos P hpos
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hXgt1 : (1 : ℝ) < (Fintype.card X : ℝ) := by
    by_contra hle; push Not at hle
    have h1 : log2 (Fintype.card X : ℝ) ≤ log2 1 := log2_le_log2 hXpos hle
    have h0 : log2 1 = 0 := by simp [log2]
    linarith
  have hX2 : 2 ≤ Fintype.card X := by
    have : 1 < Fintype.card X := by exact_mod_cast hXgt1
    omega
  by_contra hgt; push Not at hgt
  set δ := (E - (-log2 (minP P))) / 2 with hδ_def
  have hδpos : 0 < δ := by linarith
  rcases hE δ hδpos with ⟨N, hN⟩
  set n := max N 1
  have hnN : N ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := le_max_right _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
  have hM₁pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM₁_lt : M₁ < (Fintype.card X) ^ n := by
    refine max_lt ?_ ?_
    · calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn1
        _ ≤ (Fintype.card X) ^ n := Nat.pow_le_pow_left hX2 n
    · have hrpow_lt : (2 : ℝ) ^ ((n : ℝ) * R₁) < ((Fintype.card X : ℝ)) ^ n := by
        have h1 : (2 : ℝ) ^ ((n : ℝ) * R₁) < (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card X : ℝ)) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_left hR₁_lt hn_pos)
        have h2 : (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card X : ℝ)) = ((Fintype.card X : ℝ)) ^ n := by
          rw [mul_comm, Real.rpow_mul (by norm_num), two_rpow_log2 hXpos, Real.rpow_natCast]
        linarith
      have hfl : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) :=
        Nat.floor_le (by positivity)
      have hlt_real : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) < (((Fintype.card X) ^ n : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hlt_real
  have hineq := le_trans (siMinError_ge_minP_pow P hpos n M₁ hM₁pos hM₁_lt) (hN n hnN)
  have hlog := log2_le_log2 (by positivity) hineq
  rw [log2_pow, log2_two_rpow] at hlog
  have hEd : E - δ = -log2 (minP P) + δ := by dsimp only [δ]; ring
  rw [hEd] at hlog
  nlinarith

theorem siErrorExponent_nonneg [DecidableEq X] [Nonempty X]
    (P : ProbDist (X × Y)) (R₁ : ℝ) : 0 ≤ siErrorExponent P R₁ := by
  unfold siErrorExponent
  by_cases hbdd : BddAbove { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
      siMinError P n M₁ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }
  · exact le_csSup hbdd (zero_mem_siExpSet P R₁)
  · rw [Real.sSup_of_not_bddAbove hbdd]

theorem siErrorExponent_le_neg_log_min [DecidableEq X] [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (hpos : ∀ x y, 0 < P.pmf (x, y)) {R₁ : ℝ}
    (hR₁_nonneg : 0 ≤ R₁) (hR₁_lt : R₁ < log2 (Fintype.card X : ℝ)) :
    siErrorExponent P R₁ ≤ -log2 (minP P) := by
  unfold siErrorExponent
  exact csSup_le ⟨0, zero_mem_siExpSet P R₁⟩ fun E hE =>
    siExp_le_neg_log_minP P hpos hR₁_nonneg hR₁_lt hE

lemma siMinError_antitone [DecidableEq X] [Nonempty X] (P : ProbDist (X × Y)) (n : ℕ)
    {M₁ M₁' : ℕ} (hM₁ : 0 < M₁) (h1 : M₁ ≤ M₁') :
    siMinError P n M₁' ≤ siMinError P n M₁ := by
  unfold siMinError
  have hne : ({ e : ℝ | ∃ (f : (Fin n → X) → Fin M₁)
      (dec : Fin M₁ × (Fin n → Y) → (Fin n → X)), e = siCodeError P n M₁ f dec }).Nonempty :=
    ⟨siCodeError P n M₁ (fun _ => ⟨0, hM₁⟩) (fun _ _ => Classical.arbitrary X), ⟨_, _, rfl⟩⟩
  refine csInf_le_csInf (siMinError_bddBelow P n M₁') hne ?_
  rintro e ⟨f, dec, rfl⟩
  let f' : (Fin n → X) → Fin M₁' := fun x => Fin.castLE h1 (f x)
  let dec' : Fin M₁' × (Fin n → Y) → (Fin n → X) := fun my =>
    if h : my.1.1 < M₁ then dec (⟨my.1.1, h⟩, my.2) else fun _ => Classical.arbitrary X
  refine ⟨f', dec', ?_⟩
  unfold siCodeError
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hdec : dec' (f' x, y) = dec (f x, y) := by
    simp only [dec', f', Fin.val_castLE, (f x).2, ↓reduceDIte, Fin.eta]
  rw [hdec]

theorem siErrorExponent_monotone [DecidableEq X] [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (hpos : ∀ x y, 0 < P.pmf (x, y)) {R₁ R₁' : ℝ}
    (h1 : R₁ ≤ R₁') (hR₁'_nonneg : 0 ≤ R₁') (hR₁'_lt : R₁' < log2 (Fintype.card X : ℝ)) :
    siErrorExponent P R₁ ≤ siErrorExponent P R₁' := by
  unfold siErrorExponent
  have hne : ({ E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
      siMinError P n M₁ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }).Nonempty :=
    ⟨0, zero_mem_siExpSet P R₁⟩
  have hbdd : BddAbove { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁')))
      siMinError P n M₁ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } :=
    ⟨-log2 (minP P), fun E hE => siExp_le_neg_log_minP P hpos hR₁'_nonneg hR₁'_lt hE⟩
  refine csSup_le_csSup hbdd hne ?_
  intro E hE ε hε
  rcases hE ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  dsimp only
  have hM₁le : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) ≤
      Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁'))) :=
    max_le_max_left 1 (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n))))
  have hM₁pos : 0 < Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  exact le_trans (siMinError_antitone P n hM₁pos hM₁le) (hN n hn)

/-- `E_SW(P, R₁, R₂) ≤ E_SI(P, R₁)` whenever `0 ≤ R₁ < log₂ |X|`. -/
theorem slepianWolfErrorExponent_le_siErrorExponent [DecidableEq X] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y)) (hpos : ∀ x y, 0 < P.pmf (x, y))
    {R₁ R₂ : ℝ} (hR₁_nonneg : 0 ≤ R₁) (hR₁_lt : R₁ < log2 (Fintype.card X : ℝ)) :
    slepianWolfErrorExponent P R₁ R₂ ≤ siErrorExponent P R₁ := by
  unfold slepianWolfErrorExponent siErrorExponent
  have hbdd : BddAbove { E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
      siMinError P n M₁ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) } :=
    ⟨-log2 (minP P), fun E hE => siExp_le_neg_log_minP P hpos hR₁_nonneg hR₁_lt hE⟩
  have hne : ({ E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
      let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
      swMinError P n M₁ M₂ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) }).Nonempty :=
    ⟨0, by
      intro ε hε; refine ⟨0, fun n _ => ?_⟩; dsimp only
      have hM₁ : 0 < Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) :=
        lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      have hM₂ : 0 < Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) :=
        lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      have hle1 : swMinError P n (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))))
          (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))) ≤ 1 := by
        unfold swMinError
        refine le_trans (csInf_le ⟨0, by rintro e ⟨f, g, dec, rfl⟩; exact swCodeError_nonneg P n _ _ f g dec⟩
          ⟨fun _ => ⟨0, hM₁⟩, fun _ => ⟨0, hM₂⟩,
            fun _ => (fun _ => Classical.arbitrary X, fun _ => Classical.arbitrary Y), rfl⟩)
          (swCodeError_le_one P n _ _ _ _ _)
      exact le_trans hle1 (Real.one_le_rpow (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))⟩
  refine csSup_le_csSup hbdd hne ?_
  intro E hE ε hε
  rcases hE ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  dsimp only
  have hM₁ : 0 < Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))) :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM₂ : 0 < Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  exact le_trans (siMinError_le_swMinError P n _ _ hM₁ hM₂) (hN n hn)

/-! ### Lemma 1: Existence and finiteness of the high-rate corner limit -/

/-- **Lemma 1 (Two-encoder part):** For every strictly positive source `P` on `X × Y` with
    `|X|, |Y| ≥ 2`, `swCornerLimit P` is finite (`0 ≤ E_↗(P) ≤ -log₂(min P)`) and equals the
    high-rate corner limit `lim_{R₁ ↑ log₂ |X|, R₂ ↑ log₂ |Y|} E_SW(P, R₁, R₂)`. -/
theorem lem_corner_exists_sw [DecidableEq X] [DecidableEq Y]
    (P : ProbDist (X × Y)) (hpos : ∀ x y, 0 < P.pmf (x, y))
    (hX : 2 ≤ Fintype.card X) (hY : 2 ≤ Fintype.card Y) :
    haveI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    haveI : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
    0 ≤ swCornerLimit P ∧ swCornerLimit P ≤ -log2 (minP P) ∧
    (∀ R₁ R₂ : ℝ, 0 ≤ R₁ → R₁ < log2 (Fintype.card X : ℝ) →
      0 ≤ R₂ → R₂ < log2 (Fintype.card Y : ℝ) →
      slepianWolfErrorExponent P R₁ R₂ ≤ swCornerLimit P) ∧
    (∀ ε > 0, ∃ R₁₀ R₂₀ : ℝ,
      0 ≤ R₁₀ ∧ R₁₀ < log2 (Fintype.card X : ℝ) ∧
      0 ≤ R₂₀ ∧ R₂₀ < log2 (Fintype.card Y : ℝ) ∧
      ∀ R₁ R₂ : ℝ, R₁₀ ≤ R₁ → R₁ < log2 (Fintype.card X : ℝ) →
        R₂₀ ≤ R₂ → R₂ < log2 (Fintype.card Y : ℝ) →
        swCornerLimit P - ε < slepianWolfErrorExponent P R₁ R₂) := by
  haveI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  have hlogX : 0 < log2 (Fintype.card X : ℝ) := by
    have h1 : (1 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card X)
    have := log2_lt_log2 one_pos h1
    simpa [log2] using this
  have hlogY : 0 < log2 (Fintype.card Y : ℝ) := by
    have h1 : (1 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card Y)
    have := log2_lt_log2 one_pos h1
    simpa [log2] using this
  set S := { E : ℝ | ∃ R₁ R₂ : ℝ,
    0 ≤ R₁ ∧ R₁ < log2 (Fintype.card X : ℝ) ∧
    0 ≤ R₂ ∧ R₂ < log2 (Fintype.card Y : ℝ) ∧
    E = slepianWolfErrorExponent P R₁ R₂ }
  have hne : S.Nonempty := ⟨slepianWolfErrorExponent P 0 0, 0, 0, le_rfl, hlogX, le_rfl, hlogY, rfl⟩
  have hbdd_val : ∀ E ∈ S, E ≤ -log2 (minP P) := by
    rintro E ⟨R₁, R₂, h10, h1lt, _, _, rfl⟩
    exact slepianWolfErrorExponent_le_neg_log_min P hpos h10 h1lt
  have hbdd : BddAbove S := ⟨-log2 (minP P), hbdd_val⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (slepianWolfErrorExponent_nonneg P 0 0)
      (le_csSup hbdd ⟨0, 0, le_rfl, hlogX, le_rfl, hlogY, rfl⟩)
  · exact csSup_le hne hbdd_val
  · intro R₁ R₂ h10 h1lt h20 h2lt
    exact le_csSup hbdd ⟨R₁, R₂, h10, h1lt, h20, h2lt, rfl⟩
  · intro ε hε
    have hlt : swCornerLimit P - ε < sSup S := by unfold swCornerLimit; linarith
    obtain ⟨E, ⟨R₁₀, R₂₀, h10, h1lt, h20, h2lt, rfl⟩, hEgt⟩ := exists_lt_of_lt_csSup hne hlt
    refine ⟨R₁₀, R₂₀, h10, h1lt, h20, h2lt, fun R₁ R₂ hR₁ hR₁lt hR₂ hR₂lt => ?_⟩
    have hmono := slepianWolfErrorExponent_monotone P hpos hR₁ hR₂ (le_trans h10 hR₁) hR₁lt
    linarith

/-- **Lemma 1 (One-sided part):** Existence, finiteness, and corner convergence of `siCornerLimit P`. -/
theorem lem_corner_exists_si [DecidableEq X] [Nonempty Y]
    (P : ProbDist (X × Y)) (hpos : ∀ x y, 0 < P.pmf (x, y))
    (hX : 2 ≤ Fintype.card X) :
    haveI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    0 ≤ siCornerLimit P ∧ siCornerLimit P ≤ -log2 (minP P) ∧
    (∀ R₁ : ℝ, 0 ≤ R₁ → R₁ < log2 (Fintype.card X : ℝ) →
      siErrorExponent P R₁ ≤ siCornerLimit P) ∧
    (∀ ε > 0, ∃ R₁₀ : ℝ, 0 ≤ R₁₀ ∧ R₁₀ < log2 (Fintype.card X : ℝ) ∧
      ∀ R₁ : ℝ, R₁₀ ≤ R₁ → R₁ < log2 (Fintype.card X : ℝ) →
        siCornerLimit P - ε < siErrorExponent P R₁) := by
  haveI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hlogX : 0 < log2 (Fintype.card X : ℝ) := by
    have h1 : (1 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card X)
    simpa [log2] using log2_lt_log2 one_pos h1
  set S := { E : ℝ | ∃ R₁ : ℝ, 0 ≤ R₁ ∧ R₁ < log2 (Fintype.card X : ℝ) ∧
    E = siErrorExponent P R₁ }
  have hne : S.Nonempty := ⟨siErrorExponent P 0, 0, le_rfl, hlogX, rfl⟩
  have hbdd_val : ∀ E ∈ S, E ≤ -log2 (minP P) := by
    rintro E ⟨R₁, h10, h1lt, rfl⟩
    exact siErrorExponent_le_neg_log_min P hpos h10 h1lt
  have hbdd : BddAbove S := ⟨-log2 (minP P), hbdd_val⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (siErrorExponent_nonneg P 0) (le_csSup hbdd ⟨0, le_rfl, hlogX, rfl⟩)
  · exact csSup_le hne hbdd_val
  · intro R₁ h10 h1lt
    exact le_csSup hbdd ⟨R₁, h10, h1lt, rfl⟩
  · intro ε hε
    have hlt : siCornerLimit P - ε < sSup S := by unfold siCornerLimit; linarith
    obtain ⟨E, ⟨R₁₀, h10, h1lt, rfl⟩, hEgt⟩ := exists_lt_of_lt_csSup hne hlt
    refine ⟨R₁₀, h10, h1lt, fun R₁ hR₁ hR₁lt => ?_⟩
    have hmono := siErrorExponent_monotone P hpos hR₁ (le_trans h10 hR₁) hR₁lt
    linarith

lemma swCornerLimit_swap [DecidableEq X] [DecidableEq Y] (P : ProbDist (X × Y)) :
    swCornerLimit (swapDist P) = swCornerLimit P := by
  unfold swCornerLimit
  congr 1; ext E
  constructor
  · rintro ⟨R₂, R₁, h20, h2lt, h10, h1lt, rfl⟩
    exact ⟨R₁, R₂, h10, h1lt, h20, h2lt, slepianWolfErrorExponent_swap P R₁ R₂⟩
  · rintro ⟨R₁, R₂, h10, h1lt, h20, h2lt, rfl⟩
    exact ⟨R₂, R₁, h20, h2lt, h10, h1lt, (slepianWolfErrorExponent_swap P R₁ R₂).symm⟩

/-! ### Lemma 2: Affine equivalence of source and channel envelopes -/

lemma sourceBhattDistX_eq_add_channelBhattDist [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) (x x' : X) :
    sourceBhattDistX P x x' =
      -(1 / 2 : ℝ) * log2 (P.fst.pmf x) - (1 / 2 : ℝ) * log2 (P.fst.pmf x') +
        channelBhattDist (condChannelYgivenX P hpos) x x' := by
  have hpx : 0 < P.fst.pmf x := probDist_fst_pos P hpos x
  have hpx' : 0 < P.fst.pmf x' := probDist_fst_pos P hpos x'
  have hK : bhattKernelX P x x' =
      Real.sqrt (P.fst.pmf x * P.fst.pmf x') * bhattCoeff (condChannelYgivenX P hpos) x x' := by
    unfold bhattKernelX bhattCoeff condChannelYgivenX
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Real.sqrt_mul (mul_nonneg hpx.le hpx'.le)]
    congr 1
    field_simp [hpx.ne', hpx'.ne']
  have hWpos : ∀ a b, 0 < (condChannelYgivenX P hpos).trans a b := fun a b =>
    div_pos (hpos a b) (probDist_fst_pos P hpos a)
  unfold sourceBhattDistX channelBhattDist
  rw [hK, log2_mul (Real.sqrt_pos.mpr (mul_pos hpx hpx')) (bhattCoeff_pos _ hWpos x x'),
    log2_sqrt (mul_nonneg hpx.le hpx'.le), log2_mul hpx hpx']
  ring

/-- **Lemma 2 (Part 1):** `f_P(q) = -∑_x q(x) log₂ P_X(x) + f_{P_{Y|X}}(q)`. -/
theorem sourceQuadFormX_eq_affine_add [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) (q : ProbDist X) :
    sourceQuadFormX P q =
      (-∑ x : X, q.pmf x * log2 (P.fst.pmf x)) +
        channelQuadForm (condChannelYgivenX P hpos) q := by
  unfold sourceQuadFormX channelQuadForm
  simp_rw [sourceBhattDistX_eq_add_channelBhattDist P hpos]
  have hsplit : ∀ x x' : X,
      q.pmf x * q.pmf x' *
        (-(1 / 2) * log2 (P.fst.pmf x) - 1 / 2 * log2 (P.fst.pmf x') +
          channelBhattDist (condChannelYgivenX P hpos) x x') =
      (-(1 / 2) * (q.pmf x * log2 (P.fst.pmf x)) * q.pmf x' +
       -(1 / 2) * q.pmf x * (q.pmf x' * log2 (P.fst.pmf x'))) +
      q.pmf x * q.pmf x' * channelBhattDist (condChannelYgivenX P hpos) x x' := by
    intro x x'; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : ∑ x : X, ∑ x' : X, -(1 / 2 : ℝ) * (q.pmf x * log2 (P.fst.pmf x)) * q.pmf x' =
      -(1 / 2) * ∑ x : X, q.pmf x * log2 (P.fst.pmf x) := by
    simp_rw [← Finset.mul_sum, q.sum_one, mul_one, ← Finset.mul_sum]
  have h2 : ∑ x : X, ∑ x' : X, -(1 / 2 : ℝ) * q.pmf x * (q.pmf x' * log2 (P.fst.pmf x')) =
      -(1 / 2) * ∑ x' : X, q.pmf x' * log2 (P.fst.pmf x') := by
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, q.sum_one, one_mul]
  rw [h1, h2]
  ring

/-- Affine shift commutes with `concaveEnvelope` for any bounded-above function `g`. -/
lemma concaveEnvelope_add_affine_of_bddAbove (c : X → ℝ) (g : ProbDist X → ℝ) (q₀ : ProbDist X)
    (M : ℝ) (hM : ∀ q : ProbDist X, g q ≤ M) :
    concaveEnvelope (fun q => (∑ x : X, q.pmf x * c x) + g q) q₀ =
      (∑ x : X, q₀.pmf x * c x) + concaveEnvelope g q₀ := by
  unfold concaveEnvelope
  set L := ∑ x : X, q₀.pmf x * c x
  set S := { v : ℝ | ∃ (K : ℕ) (lam : Fin K → ℝ) (qs : Fin K → ProbDist X),
    0 < K ∧ (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin K, lam j = 1) ∧
    (∀ x : X, ∑ j : Fin K, lam j * (qs j).pmf x = q₀.pmf x) ∧
    v = ∑ j : Fin K, lam j * g (qs j) }
  have hset : { v : ℝ | ∃ (K : ℕ) (lam : Fin K → ℝ) (qs : Fin K → ProbDist X),
      0 < K ∧ (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin K, lam j = 1) ∧
      (∀ x : X, ∑ j : Fin K, lam j * (qs j).pmf x = q₀.pmf x) ∧
      v = ∑ j : Fin K, lam j * ((∑ x : X, (qs j).pmf x * c x) + g (qs j)) } =
      (fun u => L + u) '' S := by
    ext v
    constructor
    · rintro ⟨K, lam, qs, hK, hlam, hsum, hmix, rfl⟩
      refine ⟨∑ j : Fin K, lam j * g (qs j), ⟨K, lam, qs, hK, hlam, hsum, hmix, rfl⟩, ?_⟩
      simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
      calc L = ∑ x : X, (∑ j : Fin K, lam j * (qs j).pmf x) * c x := by
              refine Finset.sum_congr rfl fun x _ => by rw [hmix x]
        _ = ∑ x : X, ∑ j : Fin K, lam j * ((qs j).pmf x * c x) := by
              refine Finset.sum_congr rfl fun x _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin K, lam j * ∑ x : X, (qs j).pmf x * c x := by
              rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    · rintro ⟨u, ⟨K, lam, qs, hK, hlam, hsum, hmix, rfl⟩, rfl⟩
      refine ⟨K, lam, qs, hK, hlam, hsum, hmix, ?_⟩
      simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
      calc L = ∑ x : X, (∑ j : Fin K, lam j * (qs j).pmf x) * c x := by
              refine Finset.sum_congr rfl fun x _ => by rw [hmix x]
        _ = ∑ x : X, ∑ j : Fin K, lam j * ((qs j).pmf x * c x) := by
              refine Finset.sum_congr rfl fun x _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin K, lam j * ∑ x : X, (qs j).pmf x * c x := by
              rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  rw [hset]
  have hne : S.Nonempty := ⟨g q₀, 1, fun _ => 1, fun _ => q₀, Nat.one_pos,
    fun _ => zero_le_one, by simp, fun x => by simp, by simp⟩
  have hbdd_val : ∀ u ∈ S, u ≤ M := by
    rintro _ ⟨K, lam, qs, _, hlam, hsum, _, rfl⟩
    calc ∑ j : Fin K, lam j * g (qs j) ≤ ∑ j : Fin K, lam j * M :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM (qs j)) (hlam j)
      _ = M := by rw [← Finset.sum_mul, hsum, one_mul]
  have hbdd : BddAbove S := ⟨M, hbdd_val⟩
  have hbdd' : BddAbove ((fun u => L + u) '' S) :=
    ⟨L + M, by rintro _ ⟨u, hu, rfl⟩; linarith [hbdd_val u hu]⟩
  apply le_antisymm
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    linarith [le_csSup hbdd hu]
  · have hle : ∀ u ∈ S, L + u ≤ sSup ((fun u => L + u) '' S) := fun u hu =>
      le_csSup hbdd' ⟨u, hu, rfl⟩
    have : sSup S ≤ sSup ((fun u => L + u) '' S) - L :=
      csSup_le hne fun u hu => by linarith [hle u hu]
    linarith

lemma channelQuadForm_bddAbove (W : DMC X Y) :
    ∃ M : ℝ, ∀ q : ProbDist X, channelQuadForm W q ≤ M := by
  by_cases hX : Nonempty X
  · let M := Finset.univ.sup' (Finset.univ_nonempty (α := X × X))
      (fun p : X × X => max (channelBhattDist W p.1 p.2) 0)
    refine ⟨M, fun q => ?_⟩
    unfold channelQuadForm
    calc ∑ x : X, ∑ x' : X, q.pmf x * q.pmf x' * channelBhattDist W x x'
        ≤ ∑ x : X, ∑ x' : X, q.pmf x * q.pmf x' * M := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (q.nonneg x) (q.nonneg x'))
          exact le_trans (le_max_left _ _)
            (Finset.le_sup' (f := fun p : X × X => max (channelBhattDist W p.1 p.2) 0)
              (Finset.mem_univ (x, x')))
      _ = M := by
          have h1 : ∀ x : X, ∑ x' : X, q.pmf x * q.pmf x' * M = q.pmf x * M := fun x => by
            rw [← Finset.sum_mul, ← Finset.mul_sum, q.sum_one, mul_one]
          simp_rw [h1]
          rw [← Finset.sum_mul, q.sum_one, one_mul]
  · refine ⟨0, fun q => ?_⟩
    haveI : IsEmpty X := not_nonempty_iff.mp hX
    simp [channelQuadForm]

lemma klDivergence_uniform_eq [Nonempty X] (P : ProbDist X) (hpos : ∀ x, 0 < P.pmf x) :
    klDivergence (ProbDist.uniform : ProbDist X) P =
      -log2 (Fintype.card X : ℝ) - ∑ x : X, ((1 : ℝ) / (Fintype.card X : ℝ)) * log2 (P.pmf x) := by
  have hcard : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold klDivergence ProbDist.uniform
  have h1 : ¬ ((1 : ℝ) / (Fintype.card X : ℝ) ≤ 0) := not_le.mpr (by positivity)
  simp only [h1, ↓reduceIte]
  have hterm : ∀ x : X,
      (1 / (Fintype.card X : ℝ)) * log2 ((1 / (Fintype.card X : ℝ)) / P.pmf x) =
      (1 / (Fintype.card X : ℝ)) * (-log2 (Fintype.card X : ℝ)) -
      (1 / (Fintype.card X : ℝ)) * log2 (P.pmf x) := fun x => by
    rw [log2_div (by positivity) (hpos x), log2_div one_pos hcard]
    simp only [log2, Real.log_one, zero_div]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard.ne']

/-- **Lemma 2 (Part 2):** `Ê₁(P) = D(U_X ‖ P_X) + C[f_{P_{Y|X}}](U_X)`. -/
theorem lem_envelope_equiv [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) :
    hatE1 P = klDivergence (ProbDist.uniform : ProbDist X) P.fst +
      concaveEnvelope (channelQuadForm (condChannelYgivenX P hpos)) ProbDist.uniform ∧
    E1Star P = klDivergence (ProbDist.uniform : ProbDist X) P.fst +
      channelQuadForm (condChannelYgivenX P hpos) ProbDist.uniform := by
  have hW := channelQuadForm_bddAbove (condChannelYgivenX P hpos)
  rcases hW with ⟨M, hM⟩
  have hkl := klDivergence_uniform_eq P.fst (probDist_fst_pos P hpos)
  constructor
  · unfold hatE1
    have hfun : sourceQuadFormX P =
        fun q => (∑ x : X, q.pmf x * (-log2 (P.fst.pmf x))) +
          channelQuadForm (condChannelYgivenX P hpos) q := by
      ext q
      rw [sourceQuadFormX_eq_affine_add P hpos q]
      simp_rw [mul_neg, Finset.sum_neg_distrib]
    rw [hfun, concaveEnvelope_add_affine_of_bddAbove _ _ _ M hM]
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    unfold ProbDist.uniform at hkl ⊢
    linarith
  · unfold E1Star
    rw [sourceQuadFormX_eq_affine_add P hpos ProbDist.uniform]
    unfold ProbDist.uniform at hkl ⊢
    linarith

/-- **Lemma 2 (Part 3):** When `|X| = 2`, `f_W` is concave on `P(X)`, so `Ê₁(P) = E₁*(P)`. -/
theorem hatE1_eq_E1Star_of_card_two [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) (hX : Fintype.card X = 2) :
    hatE1 P = E1Star P := by
  have h2 := lem_envelope_equiv P hpos
  rw [h2.1, h2.2]
  congr 1
  set W := condChannelYgivenX P hpos
  have hWpos : ∀ x y, 0 < W.trans x y := fun x y => div_pos (hpos x y) (probDist_fst_pos P hpos x)
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hX
  let x₀ : X := e.symm 0
  let x₁ : X := e.symm 1
  have hne : x₀ ≠ x₁ := fun h => by
    have := e.symm.injective h
    exact absurd this (by decide)
  have huniv : (Finset.univ : Finset X) = {x₀, x₁} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hlt : (e x).val < 2 := (e x).isLt
    by_cases h0 : (e x).val = 0
    · left; exact (e.eq_symm_apply.mpr (Fin.ext h0))
    · right; exact (e.eq_symm_apply.mpr (Fin.ext (by omega : (e x).val = 1)))
  have hform : ∀ q : ProbDist X,
      channelQuadForm W q = 2 * q.pmf x₀ * (1 - q.pmf x₀) * channelBhattDist W x₀ x₁ := by
    intro q
    have hsum1 : q.pmf x₀ + q.pmf x₁ = 1 := by
      have := q.sum_one; rw [huniv, Finset.sum_pair hne] at this; exact this
    have hq1 : q.pmf x₁ = 1 - q.pmf x₀ := by linarith
    unfold channelQuadForm
    rw [huniv]
    simp only [Finset.sum_pair hne, channelBhattDist_self, mul_zero, zero_add, add_zero,
      channelBhattDist_symm W x₁ x₀, hq1]
    ring
  have hd : 0 ≤ channelBhattDist W x₀ x₁ := channelBhattDist_nonneg W hWpos x₀ x₁
  have hU0 : (ProbDist.uniform : ProbDist X).pmf x₀ = 1 / 2 := by
    simp [ProbDist.uniform, hX]
  unfold concaveEnvelope
  apply le_antisymm
  · refine csSup_le ⟨channelQuadForm W ProbDist.uniform, 1, fun _ => 1, fun _ => ProbDist.uniform,
      Nat.one_pos, fun _ => zero_le_one, by simp, fun x => by simp, by simp⟩ ?_
    rintro _ ⟨K, lam, qs, _, hlam, hsum, hmix, rfl⟩
    simp_rw [hform]
    rw [hU0]
    have hmix0 : ∑ j : Fin K, lam j * (qs j).pmf x₀ = 1 / 2 := by
      simpa [hU0] using hmix x₀
    have hsq : ∑ j : Fin K, lam j * (2 * (qs j).pmf x₀ * (1 - (qs j).pmf x₀)) ≤ 1 / 2 := by
      have hterm : ∀ j : Fin K,
          lam j * (2 * (qs j).pmf x₀ * (1 - (qs j).pmf x₀)) ≤ lam j * (1 / 2) := fun j =>
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((qs j).pmf x₀ - 1 / 2)]) (hlam j)
      calc ∑ j : Fin K, lam j * (2 * (qs j).pmf x₀ * (1 - (qs j).pmf x₀))
          ≤ ∑ j : Fin K, lam j * (1 / 2) := Finset.sum_le_sum fun j _ => hterm j
        _ = 1 / 2 := by rw [← Finset.sum_mul, hsum, one_mul]
    calc ∑ j : Fin K, lam j * (2 * (qs j).pmf x₀ * (1 - (qs j).pmf x₀) * channelBhattDist W x₀ x₁)
        = (∑ j : Fin K, lam j * (2 * (qs j).pmf x₀ * (1 - (qs j).pmf x₀))) *
            channelBhattDist W x₀ x₁ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (1 / 2) * channelBhattDist W x₀ x₁ := mul_le_mul_of_nonneg_right hsq hd
      _ = 2 * (1 / 2) * (1 - 1 / 2) * channelBhattDist W x₀ x₁ := by ring
  · rcases channelQuadForm_bddAbove W with ⟨M, hM⟩
    have hbdd : BddAbove { v : ℝ | ∃ (K : ℕ) (lam : Fin K → ℝ) (qs : Fin K → ProbDist X),
        0 < K ∧ (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin K, lam j = 1) ∧
        (∀ x : X, ∑ j : Fin K, lam j * (qs j).pmf x = (ProbDist.uniform : ProbDist X).pmf x) ∧
        v = ∑ j : Fin K, lam j * channelQuadForm W (qs j) } := by
      refine ⟨M, ?_⟩
      rintro _ ⟨K, lam, qs, _, hlam, hsum, _, rfl⟩
      calc ∑ j : Fin K, lam j * channelQuadForm W (qs j)
          ≤ ∑ j : Fin K, lam j * M := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hM (qs j)) (hlam j)
        _ = M := by rw [← Finset.sum_mul, hsum, one_mul]
    exact le_csSup hbdd ⟨1, fun _ => 1, fun _ => ProbDist.uniform, Nat.one_pos,
      fun _ => zero_le_one, by simp, fun x => by simp, by simp⟩

/-! ### Proposition 1: Classical corner values of `E_r^SW` and `E_sp^SW` -/

/-- Helper: Gibbs's inequality in unnormalized form `∑ a, q(a) log₂(q(a) / w(a)) ≥ -log₂(∑ a, w(a))`. -/
lemma gibbs_unnormalized {α : Type*} [Fintype α] [Nonempty α]
    (q : ProbDist α) (w : α → ℝ) (hw : ∀ a, 0 < w a) :
    -log2 (∑ a : α, w a) ≤
      ∑ a : α, if q.pmf a ≤ 0 then 0 else q.pmf a * log2 (q.pmf a / w a) := by
  set Z := ∑ a : α, w a
  have hZ : 0 < Z := Finset.sum_pos (fun a _ => hw a) Finset.univ_nonempty
  let R : ProbDist α :=
    { pmf := fun a => w a / Z
      nonneg := fun a => div_nonneg (hw a).le hZ.le
      sum_one := by rw [← Finset.sum_div, div_self hZ.ne'] }
  have hac : AbsCont q R := fun a hR => by
    exfalso; exact (div_pos (hw a) hZ).ne' hR
  have hkl : 0 ≤ klDivergence q R := klDivergence_nonneg q R hac
  have heq : klDivergence q R =
      (∑ a : α, if q.pmf a ≤ 0 then 0 else q.pmf a * log2 (q.pmf a / w a)) + log2 Z := by
    unfold klDivergence
    have h1 : ∀ a : α,
        (if q.pmf a ≤ 0 then 0 else q.pmf a * log2 (q.pmf a / R.pmf a)) =
        (if q.pmf a ≤ 0 then 0 else q.pmf a * log2 (q.pmf a / w a)) + q.pmf a * log2 Z := fun a => by
      by_cases hqa : q.pmf a ≤ 0
      · have h0 : q.pmf a = 0 := le_antisymm hqa (q.nonneg a)
        simp [h0]
      · push Not at hqa
        simp only [not_le.mpr hqa, ↓reduceIte, R]
        have hdiv : q.pmf a / (w a / Z) = (q.pmf a / w a) * Z := by field_simp [hZ.ne', (hw a).ne']
        rw [hdiv, log2_mul (div_pos hqa (hw a)) hZ]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, q.sum_one, one_mul]
  linarith

/-- Helper: KL + `log₂|X| - H_Q(X|Y)` minimized over `Q` gives `log₂|X| - log₂ ∑_y (∑_x √P(x,y))²`. -/
private lemma Er_term1_eq [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) :
    sInf { v : ℝ | ∃ Q : ProbDist (X × Y),
      v = klDivergence Q P + (log2 (Fintype.card X : ℝ) - condEntropy Q) } =
    log2 (Fintype.card X : ℝ) - log2 (∑ y : Y, (∑ x : X, Real.sqrt (P.pmf (x, y))) ^ 2) := by
  set S := { v : ℝ | ∃ Q : ProbDist (X × Y),
    v = klDivergence Q P + (log2 (Fintype.card X : ℝ) - condEntropy Q) }
  set W := fun y : Y => (∑ x : X, Real.sqrt (P.pmf (x, y))) ^ 2
  have hWpos : ∀ y : Y, 0 < W y := fun y =>
    sq_pos_of_pos (Finset.sum_pos (fun x _ => Real.sqrt_pos.mpr (hpos x y)) Finset.univ_nonempty)
  set Z := ∑ y : Y, W y
  have hZpos : 0 < Z := Finset.sum_pos (fun y _ => hWpos y) Finset.univ_nonempty
  -- Construct achieving distribution `Q*(x,y) = (∑_{x'} √P(x',y)) * √P(x,y) / Z`
  let Qstar : ProbDist (X × Y) :=
    { pmf := fun xy => (∑ x' : X, Real.sqrt (P.pmf (x', xy.2))) * Real.sqrt (P.pmf xy) / Z
      nonneg := fun xy => div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)) hZpos.le
      sum_one := by
        rw [Fintype.sum_prod_type_right]
        simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← sq]
        exact div_self hZpos.ne' }
  have hQstar_snd : ∀ y : Y, Qstar.snd.pmf y = W y / Z := fun y => by
    change ∑ x : X, (∑ x' : X, Real.sqrt (P.pmf (x', y))) * Real.sqrt (P.pmf (x, y)) / Z = W y / Z
    rw [← Finset.sum_div, ← Finset.mul_sum, ← sq]
  have hQstar_pos : ∀ x y, 0 < Qstar.pmf (x, y) := fun x y =>
    div_pos (mul_pos (Finset.sum_pos (fun x' _ => Real.sqrt_pos.mpr (hpos x' y)) Finset.univ_nonempty)
      (Real.sqrt_pos.mpr (hpos x y))) hZpos
  -- Identity for any `Q`: `D(Q‖P) - H_Q(X|Y) = ∑_{x,y} Q(x,y) log₂(Q(x,y)^2 / (Q_Y(y) P(x,y)))`
  have hident : ∀ Q : ProbDist (X × Y),
      klDivergence Q P - condEntropy Q =
        ∑ y : Y, ∑ x : X,
          if Q.pmf (x, y) ≤ 0 then 0
          else Q.pmf (x, y) * (2 * log2 (Q.pmf (x, y) / Real.sqrt (P.pmf (x, y))) - log2 (Q.snd.pmf y)) := by
    intro Q
    unfold klDivergence condEntropy shannonEntropy
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    have hQ_snd : ∀ y : Y,
        negPLogP (Q.snd.pmf y) =
          ∑ x : X, if Q.pmf (x, y) ≤ 0 then 0 else -Q.pmf (x, y) * log2 (Q.snd.pmf y) := fun y => by
      by_cases hy : Q.snd.pmf y ≤ 0
      · have hy0 : Q.snd.pmf y = 0 := le_antisymm hy (Q.snd.nonneg y)
        have hall : ∀ x : X, Q.pmf (x, y) = 0 := fun x => by
          have hle : Q.pmf (x, y) ≤ Q.snd.pmf y :=
            Finset.single_le_sum (fun a _ => Q.nonneg (a, y)) (Finset.mem_univ x)
          linarith [Q.nonneg (x, y)]
        simp [negPLogP, hy0, hall]
      · push Not at hy
        simp only [negPLogP, not_le.mpr hy, ↓reduceIte]
        have : ∑ x : X, (if Q.pmf (x, y) ≤ 0 then 0 else -Q.pmf (x, y) * log2 (Q.snd.pmf y)) =
            ∑ x : X, -Q.pmf (x, y) * log2 (Q.snd.pmf y) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs with hx
          · have h0 : Q.pmf (x, y) = 0 := le_antisymm hx (Q.nonneg (x, y))
            simp [h0]
          · rfl
        rw [this, ← Finset.sum_mul, Finset.sum_neg_distrib]
        rfl
    simp_rw [hQ_snd]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hq : Q.pmf (x, y) ≤ 0
    · have h0 : Q.pmf (x, y) = 0 := le_antisymm hq (Q.nonneg (x, y))
      simp [negPLogP, h0]
    · push Not at hq
      have hpy : 0 < Q.snd.pmf y := lt_of_lt_of_le hq
        (Finset.single_le_sum (fun a _ => Q.nonneg (a, y)) (Finset.mem_univ x))
      simp only [negPLogP, not_le.mpr hq, ↓reduceIte]
      rw [log2_div hq (hpos x y), log2_div hq (Real.sqrt_pos.mpr (hpos x y)),
        log2_sqrt (hpos x y).le]
      ring
  -- Lower bound for every `Q` via Gibbs
  have hlb : ∀ Q : ProbDist (X × Y),
      log2 (Fintype.card X : ℝ) - log2 Z ≤
        klDivergence Q P + (log2 (Fintype.card X : ℝ) - condEntropy Q) := by
    intro Q
    have h1 : -log2 Z ≤ klDivergence Q P - condEntropy Q := by
      rw [hident Q]
      have hinner : ∀ y : Y,
          (if Q.snd.pmf y ≤ 0 then 0 else Q.snd.pmf y * log2 (Q.snd.pmf y / W y)) ≤
          ∑ x : X, if Q.pmf (x, y) ≤ 0 then 0
            else Q.pmf (x, y) * (2 * log2 (Q.pmf (x, y) / Real.sqrt (P.pmf (x, y))) - log2 (Q.snd.pmf y)) := by
        intro y
        by_cases hy : Q.snd.pmf y ≤ 0
        · have hy0 : Q.snd.pmf y = 0 := le_antisymm hy (Q.snd.nonneg y)
          have hall : ∀ x : X, Q.pmf (x, y) = 0 := fun x => by
            have hle : Q.pmf (x, y) ≤ Q.snd.pmf y :=
              Finset.single_le_sum (fun a _ => Q.nonneg (a, y)) (Finset.mem_univ x)
            linarith [Q.nonneg (x, y)]
          simp [hy0, hall]
        · push Not at hy
          simp only [not_le.mpr hy, ↓reduceIte]
          let condQ : ProbDist X :=
            { pmf := fun x => Q.pmf (x, y) / Q.snd.pmf y
              nonneg := fun x => div_nonneg (Q.nonneg (x, y)) hy.le
              sum_one := by rw [← Finset.sum_div]; exact div_self hy.ne' }
          have hg := gibbs_unnormalized condQ (fun x => Real.sqrt (P.pmf (x, y)))
            (fun x => Real.sqrt_pos.mpr (hpos x y))
          have hWlog : log2 (W y) = 2 * log2 (∑ x : X, Real.sqrt (P.pmf (x, y))) := by
            unfold W; rw [log2_pow]; norm_num
          have hmul := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ 2 * Q.snd.pmf y)
          have hrhs : 2 * Q.snd.pmf y *
              (∑ x : X, if condQ.pmf x ≤ 0 then 0
                else condQ.pmf x * log2 (condQ.pmf x / Real.sqrt (P.pmf (x, y)))) =
              (∑ x : X, if Q.pmf (x, y) ≤ 0 then 0
                else Q.pmf (x, y) * (2 * log2 (Q.pmf (x, y) / Real.sqrt (P.pmf (x, y))) - log2 (Q.snd.pmf y))) -
              Q.snd.pmf y * log2 (Q.snd.pmf y) := by
            rw [Finset.mul_sum]
            have hsum_q : Q.snd.pmf y * log2 (Q.snd.pmf y) =
                ∑ x : X, if Q.pmf (x, y) ≤ 0 then 0 else Q.pmf (x, y) * log2 (Q.snd.pmf y) := by
              have : ∑ x : X, (if Q.pmf (x, y) ≤ 0 then 0 else Q.pmf (x, y) * log2 (Q.snd.pmf y)) =
                  ∑ x : X, Q.pmf (x, y) * log2 (Q.snd.pmf y) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                split_ifs with hx
                · have h0 : Q.pmf (x, y) = 0 := le_antisymm hx (Q.nonneg (x, y)); simp [h0]
                · rfl
              rw [this, ← Finset.sum_mul]; rfl
            rw [hsum_q, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hq : Q.pmf (x, y) ≤ 0
            · have h0 : Q.pmf (x, y) = 0 := le_antisymm hq (Q.nonneg (x, y))
              simp [condQ, h0]
            · push Not at hq
              have hcpos : 0 < condQ.pmf x := div_pos hq hy
              simp only [not_le.mpr hcpos, not_le.mpr hq, ↓reduceIte, condQ]
              have hdiv : (Q.pmf (x, y) / Q.snd.pmf y) / Real.sqrt (P.pmf (x, y)) =
                  (Q.pmf (x, y) / Real.sqrt (P.pmf (x, y))) / Q.snd.pmf y := by ring
              rw [hdiv, log2_div (div_pos hq (Real.sqrt_pos.mpr (hpos x y))) hy]
              field_simp [hy.ne']
              ring
          rw [log2_div hy (hWpos y), hWlog]
          linarith
      exact le_trans (gibbs_unnormalized Q.snd W hWpos) (Finset.sum_le_sum fun y _ => hinner y)
    linarith
  -- Evaluation at `Qstar`
  have hQstar_val : klDivergence Qstar P + (log2 (Fintype.card X : ℝ) - condEntropy Qstar) =
      log2 (Fintype.card X : ℝ) - log2 Z := by
    have hdiff : klDivergence Qstar P - condEntropy Qstar = -log2 Z := by
      rw [hident Qstar]
      have hterm : ∀ y : Y, ∀ x : X,
          (if Qstar.pmf (x, y) ≤ 0 then 0
            else Qstar.pmf (x, y) * (2 * log2 (Qstar.pmf (x, y) / Real.sqrt (P.pmf (x, y))) -
              log2 (Qstar.snd.pmf y))) = Qstar.pmf (x, y) * (-log2 Z) := fun y x => by
        simp only [not_le.mpr (hQstar_pos x y), ↓reduceIte]
        congr 1
        have hspos : 0 < ∑ x' : X, Real.sqrt (P.pmf (x', y)) :=
          Finset.sum_pos (fun x' _ => Real.sqrt_pos.mpr (hpos x' y)) Finset.univ_nonempty
        have h1 : Qstar.pmf (x, y) / Real.sqrt (P.pmf (x, y)) =
            (∑ x' : X, Real.sqrt (P.pmf (x', y))) / Z := by
          change ((∑ x' : X, Real.sqrt (P.pmf (x', y))) * Real.sqrt (P.pmf (x, y)) / Z) /
            Real.sqrt (P.pmf (x, y)) = _
          have hr : Real.sqrt (P.pmf (x, y)) ≠ 0 := (Real.sqrt_pos.mpr (hpos x y)).ne'
          field_simp [hr, hZpos.ne']
        rw [h1, hQstar_snd y, log2_div hspos hZpos, log2_div (hWpos y) hZpos]
        unfold W; rw [log2_pow]; push_cast; ring
      simp_rw [hterm, ← Finset.sum_mul, ← Fintype.sum_prod_type_right, Qstar.sum_one, one_mul]
    linarith
  apply le_antisymm
  · exact csInf_le ⟨log2 (Fintype.card X : ℝ) - log2 Z, by rintro v ⟨Q, rfl⟩; exact hlb Q⟩
      ⟨Qstar, hQstar_val.symm⟩
  · exact le_csInf ⟨_, ⟨Qstar, rfl⟩⟩ (by rintro v ⟨Q, rfl⟩; exact hlb Q)

/-- Helper: KL + `log₂(|X||Y|) - H(Q)` minimized over `Q` gives `log₂(|X||Y|) - 2 log₂ ∑ √P`. -/
private lemma Er_term3_eq [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) :
    sInf { v : ℝ | ∃ Q : ProbDist (X × Y),
      v = klDivergence Q P + (log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) - shannonEntropy Q) } =
    log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) -
      2 * log2 (∑ xy : X × Y, Real.sqrt (P.pmf xy)) := by
  set S_rt := ∑ xy : X × Y, Real.sqrt (P.pmf xy)
  have hSpos : 0 < S_rt := Finset.sum_pos (fun xy _ => Real.sqrt_pos.mpr (hpos xy.1 xy.2))
    Finset.univ_nonempty
  let Qstar : ProbDist (X × Y) :=
    { pmf := fun xy => Real.sqrt (P.pmf xy) / S_rt
      nonneg := fun xy => div_nonneg (Real.sqrt_nonneg _) hSpos.le
      sum_one := by rw [← Finset.sum_div]; exact div_self hSpos.ne' }
  have hident : ∀ Q : ProbDist (X × Y),
      klDivergence Q P - shannonEntropy Q =
        2 * ∑ xy : X × Y, if Q.pmf xy ≤ 0 then 0
          else Q.pmf xy * log2 (Q.pmf xy / Real.sqrt (P.pmf xy)) := by
    intro Q
    unfold klDivergence shannonEntropy
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun xy _ => ?_
    by_cases hq : Q.pmf xy ≤ 0
    · have h0 : Q.pmf xy = 0 := le_antisymm hq (Q.nonneg xy)
      simp [negPLogP, h0]
    · push Not at hq
      simp only [negPLogP, not_le.mpr hq, ↓reduceIte]
      rw [log2_div hq (hpos xy.1 xy.2), log2_div hq (Real.sqrt_pos.mpr (hpos xy.1 xy.2)),
        log2_sqrt (hpos xy.1 xy.2).le]
      ring
  have hlb : ∀ Q : ProbDist (X × Y),
      log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) - 2 * log2 S_rt ≤
        klDivergence Q P + (log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) - shannonEntropy Q) := by
    intro Q
    have hg := gibbs_unnormalized Q (fun xy => Real.sqrt (P.pmf xy))
      (fun xy => Real.sqrt_pos.mpr (hpos xy.1 xy.2))
    have hi := hident Q
    linarith
  have hval : klDivergence Qstar P +
      (log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) - shannonEntropy Qstar) =
      log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) - 2 * log2 S_rt := by
    have hdiff : klDivergence Qstar P - shannonEntropy Qstar = -2 * log2 S_rt := by
      rw [hident Qstar]
      have hterm : ∀ xy : X × Y,
          (if Qstar.pmf xy ≤ 0 then 0 else Qstar.pmf xy * log2 (Qstar.pmf xy / Real.sqrt (P.pmf xy))) =
          Qstar.pmf xy * (-log2 S_rt) := fun xy => by
        have hqp : 0 < Qstar.pmf xy := div_pos (Real.sqrt_pos.mpr (hpos xy.1 xy.2)) hSpos
        simp only [not_le.mpr hqp, ↓reduceIte]
        congr 1
        have h1 : Qstar.pmf xy / Real.sqrt (P.pmf xy) = 1 / S_rt := by
          change (Real.sqrt (P.pmf xy) / S_rt) / Real.sqrt (P.pmf xy) = 1 / S_rt
          field_simp [(Real.sqrt_pos.mpr (hpos xy.1 xy.2)).ne', hSpos.ne']
        rw [h1, log2_div one_pos hSpos]; simp [log2]
      simp_rw [hterm, ← Finset.sum_mul, Qstar.sum_one, one_mul]; ring
    linarith
  apply le_antisymm
  · exact csInf_le ⟨_, by rintro v ⟨Q, rfl⟩; exact hlb Q⟩ ⟨Qstar, hval.symm⟩
  · exact le_csInf ⟨_, ⟨Qstar, rfl⟩⟩ (by rintro v ⟨Q, rfl⟩; exact hlb Q)

/-- **Proposition 1 (Part 1, `E_r^SW` at the corner):** Exact closed form for
    `swRandomBinningExp P (log2 |X|) (log2 |Y|)`. -/
theorem prop_classical_corner_Er [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) :
    swRandomBinningExp P (log2 (Fintype.card X : ℝ)) (log2 (Fintype.card Y : ℝ)) =
      min (log2 (Fintype.card X : ℝ) - log2 (∑ y : Y, (∑ x : X, Real.sqrt (P.pmf (x, y))) ^ 2))
        (min (log2 (Fintype.card Y : ℝ) - log2 (∑ x : X, (∑ y : Y, Real.sqrt (P.pmf (x, y))) ^ 2))
          (log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) -
            2 * log2 (∑ xy : X × Y, Real.sqrt (P.pmf xy)))) := by
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_log : log2 (Fintype.card X : ℝ) + log2 (Fintype.card Y : ℝ) =
      log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := (log2_mul hXpos hYpos).symm
  -- At the corner, all three `max (·) 0` are nonnegative, so `min` distributes over `sInf`.
  have hQ_eq : ∀ Q : ProbDist (X × Y),
      klDivergence Q P +
        min (max (log2 (Fintype.card X : ℝ) - condEntropy Q) 0)
          (min (max (log2 (Fintype.card Y : ℝ) - condEntropy (swapDist Q)) 0)
            (max (log2 (Fintype.card X : ℝ) + log2 (Fintype.card Y : ℝ) - shannonEntropy Q) 0)) =
      min (klDivergence Q P + (log2 (Fintype.card X : ℝ) - condEntropy Q))
        (min (klDivergence (swapDist Q) (swapDist P) +
            (log2 (Fintype.card Y : ℝ) - condEntropy (swapDist Q)))
          (klDivergence Q P + (log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) - shannonEntropy Q))) := by
    intro Q
    have h1 : 0 ≤ log2 (Fintype.card X : ℝ) - condEntropy Q := by
      linarith [condEntropy_le_log2_card Q]
    have h2 : 0 ≤ log2 (Fintype.card Y : ℝ) - condEntropy (swapDist Q) := by
      linarith [condEntropy_le_log2_card (swapDist Q)]
    have h3 : 0 ≤ log2 (Fintype.card X : ℝ) + log2 (Fintype.card Y : ℝ) - shannonEntropy Q := by
      have := shannonEntropy_le_log2_card Q
      rw [Fintype.card_prod, Nat.cast_mul, log2_mul hXpos hYpos] at this
      linarith
    have hkl_swap : klDivergence (swapDist Q) (swapDist P) = klDivergence Q P := by
      unfold klDivergence swapDist
      exact Fintype.sum_equiv (Equiv.prodComm Y X) _ _ (fun _ => rfl)
    rw [max_eq_left h1, max_eq_left h2, max_eq_left h3, hsum_log, hkl_swap, add_min, add_min]
  set T1 := log2 (Fintype.card X : ℝ) - log2 (∑ y : Y, (∑ x : X, Real.sqrt (P.pmf (x, y))) ^ 2)
  set T2 := log2 (Fintype.card Y : ℝ) - log2 (∑ x : X, (∑ y : Y, Real.sqrt (P.pmf (x, y))) ^ 2)
  set T3 := log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) -
    2 * log2 (∑ xy : X × Y, Real.sqrt (P.pmf xy))
  have hE1 := Er_term1_eq P hpos
  have hE2 := Er_term1_eq (swapDist P) (fun y x => hpos x y)
  have hE3 := Er_term3_eq P hpos
  have hbdd1 : BddBelow { v : ℝ | ∃ Q : ProbDist (X × Y),
      v = klDivergence Q P + (log2 (Fintype.card X : ℝ) - condEntropy Q) } := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Q, rfl⟩
    have hkl : 0 ≤ klDivergence Q P := klDivergence_nonneg Q P (fun a h => absurd h (hpos a.1 a.2).ne')
    have hce : condEntropy Q ≤ log2 (Fintype.card X : ℝ) := condEntropy_le_log2_card Q
    linarith
  have hbdd2 : BddBelow { v : ℝ | ∃ Q : ProbDist (Y × X),
      v = klDivergence Q (swapDist P) + (log2 (Fintype.card Y : ℝ) - condEntropy Q) } := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Q, rfl⟩
    have hkl : 0 ≤ klDivergence Q (swapDist P) :=
      klDivergence_nonneg Q (swapDist P) (fun a h => absurd h (hpos a.2 a.1).ne')
    have hce : condEntropy Q ≤ log2 (Fintype.card Y : ℝ) := condEntropy_le_log2_card Q
    linarith
  have hbdd3 : BddBelow { v : ℝ | ∃ Q : ProbDist (X × Y),
      v = klDivergence Q P + (log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) - shannonEntropy Q) } := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Q, rfl⟩
    have hkl : 0 ≤ klDivergence Q P := klDivergence_nonneg Q P (fun a h => absurd h (hpos a.1 a.2).ne')
    have hH := shannonEntropy_le_log2_card Q
    rw [Fintype.card_prod, Nat.cast_mul] at hH
    linarith
  unfold swRandomBinningExp
  simp_rw [hQ_eq]
  set S := { v : ℝ | ∃ Q : ProbDist (X × Y),
    v = min (klDivergence Q P + (log2 (Fintype.card X : ℝ) - condEntropy Q))
      (min (klDivergence (swapDist Q) (swapDist P) +
          (log2 (Fintype.card Y : ℝ) - condEntropy (swapDist Q)))
        (klDivergence Q P +
          (log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) - shannonEntropy Q))) }
  have hS_lb : ∀ v ∈ S, min T1 (min T2 T3) ≤ v := by
    rintro v ⟨Q, rfl⟩
    have b1 : T1 ≤ klDivergence Q P + (log2 (Fintype.card X : ℝ) - condEntropy Q) := by
      dsimp only [T1]; rw [← hE1]; exact csInf_le hbdd1 ⟨Q, rfl⟩
    have b2 : T2 ≤ klDivergence (swapDist Q) (swapDist P) +
        (log2 (Fintype.card Y : ℝ) - condEntropy (swapDist Q)) := by
      have hE2' : sInf { v : ℝ | ∃ Q' : ProbDist (Y × X),
          v = klDivergence Q' (swapDist P) + (log2 (Fintype.card Y : ℝ) - condEntropy Q') } = T2 := by
        simpa [T2, swapDist] using hE2
      rw [← hE2']; exact csInf_le hbdd2 ⟨swapDist Q, rfl⟩
    have b3 : T3 ≤ klDivergence Q P +
        (log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) - shannonEntropy Q) := by
      dsimp only [T3]; rw [← hE3]; exact csInf_le hbdd3 ⟨Q, rfl⟩
    exact le_min (le_trans (min_le_left _ _) b1)
      (le_min (le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) b2)
        (le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) b3))
  have hS_ne : S.Nonempty := ⟨_, ⟨P, rfl⟩⟩
  have hS_bdd : BddBelow S := ⟨min T1 (min T2 T3), hS_lb⟩
  apply le_antisymm
  · refine le_min ?_ (le_min ?_ ?_)
    · dsimp only [T1]; rw [← hE1]
      refine le_csInf ⟨_, ⟨P, rfl⟩⟩ ?_
      rintro v ⟨Q, rfl⟩
      exact le_trans (csInf_le hS_bdd ⟨Q, rfl⟩) (min_le_left _ _)
    · have hE2' : sInf { v : ℝ | ∃ Q' : ProbDist (Y × X),
          v = klDivergence Q' (swapDist P) + (log2 (Fintype.card Y : ℝ) - condEntropy Q') } = T2 := by
        simpa [T2, swapDist] using hE2
      rw [← hE2']
      refine le_csInf ⟨_, ⟨swapDist P, rfl⟩⟩ ?_
      rintro v ⟨Q', rfl⟩
      have hmem : min (klDivergence (swapDist Q') P +
          (log2 (Fintype.card X : ℝ) - condEntropy (swapDist Q')))
          (min (klDivergence Q' (swapDist P) + (log2 (Fintype.card Y : ℝ) - condEntropy Q'))
            (klDivergence (swapDist Q') P +
              (log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) - shannonEntropy (swapDist Q')))) ∈ S :=
        ⟨swapDist Q', by simp [swapDist_swapDist]⟩
      exact le_trans (csInf_le hS_bdd hmem) (le_trans (min_le_right _ _) (min_le_left _ _))
    · dsimp only [T3]; rw [← hE3]
      refine le_csInf ⟨_, ⟨P, rfl⟩⟩ ?_
      rintro v ⟨Q, rfl⟩
      exact le_trans (csInf_le hS_bdd ⟨Q, rfl⟩) (le_trans (min_le_right _ _) (min_le_right _ _))
  · exact le_csInf hS_ne hS_lb

/-- Helper: `H_Q(X|Y) ≥ log₂|X|` forces `Q(x, y) = Q_Y(y) / |X|` for all `x, y`. -/
private lemma condEntropy_ge_log2_card_iff [Nonempty X] [Nonempty Y] (Q : ProbDist (X × Y))
    (hge : log2 (Fintype.card X : ℝ) ≤ condEntropy Q) :
    ∀ x y, Q.pmf (x, y) = Q.snd.pmf y / (Fintype.card X : ℝ) := by
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let R : ProbDist (X × Y) := (ProbDist.uniform : ProbDist X).prod Q.snd
  have hac : AbsCont Q R := by
    rintro ⟨x, y⟩ hR
    have hR' : (1 / (Fintype.card X : ℝ)) * Q.snd.pmf y = 0 := hR
    have hy0 : Q.snd.pmf y = 0 := (mul_eq_zero.mp hR').resolve_left (by positivity)
    have hle : Q.pmf (x, y) ≤ Q.snd.pmf y :=
      Finset.single_le_sum (fun a _ => Q.nonneg (a, y)) (Finset.mem_univ x)
    linarith [Q.nonneg (x, y)]
  have hkl_eq : klDivergence Q R = log2 (Fintype.card X : ℝ) - condEntropy Q := by
    unfold klDivergence condEntropy shannonEntropy R ProbDist.prod ProbDist.uniform
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    have hQ_snd : ∀ y : Y,
        negPLogP (Q.snd.pmf y) =
          ∑ x : X, if Q.pmf (x, y) ≤ 0 then 0 else -Q.pmf (x, y) * log2 (Q.snd.pmf y) := fun y => by
      by_cases hy : Q.snd.pmf y ≤ 0
      · have hy0 : Q.snd.pmf y = 0 := le_antisymm hy (Q.snd.nonneg y)
        have hall : ∀ x : X, Q.pmf (x, y) = 0 := fun x => by
          have hle : Q.pmf (x, y) ≤ Q.snd.pmf y :=
            Finset.single_le_sum (fun a _ => Q.nonneg (a, y)) (Finset.mem_univ x)
          linarith [Q.nonneg (x, y)]
        simp [negPLogP, hy0, hall]
      · push Not at hy
        simp only [negPLogP, not_le.mpr hy, ↓reduceIte]
        have : ∑ x : X, (if Q.pmf (x, y) ≤ 0 then 0 else -Q.pmf (x, y) * log2 (Q.snd.pmf y)) =
            ∑ x : X, -Q.pmf (x, y) * log2 (Q.snd.pmf y) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs with hx
          · have h0 : Q.pmf (x, y) = 0 := le_antisymm hx (Q.nonneg (x, y)); simp [h0]
          · rfl
        rw [this, ← Finset.sum_mul, Finset.sum_neg_distrib]; rfl
    have hconst : log2 (Fintype.card X : ℝ) =
        ∑ y : Y, ∑ x : X, Q.pmf (x, y) * log2 (Fintype.card X : ℝ) := by
      have h1 : ∑ y : Y, ∑ x : X, Q.pmf (x, y) * log2 (Fintype.card X : ℝ) =
          (∑ y : Y, ∑ x : X, Q.pmf (x, y)) * log2 (Fintype.card X : ℝ) := by
        simp_rw [← Finset.sum_mul]
      rw [h1, ← Fintype.sum_prod_type_right, Q.sum_one, one_mul]
    rw [hconst]
    simp_rw [hQ_snd]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hq : Q.pmf (x, y) ≤ 0
    · have h0 : Q.pmf (x, y) = 0 := le_antisymm hq (Q.nonneg (x, y))
      simp [negPLogP, h0]
    · push Not at hq
      have hy : 0 < Q.snd.pmf y := lt_of_lt_of_le hq
        (Finset.single_le_sum (fun a _ => Q.nonneg (a, y)) (Finset.mem_univ x))
      simp only [negPLogP, not_le.mpr hq, ↓reduceIte]
      rw [log2_div hq (mul_pos (by positivity) hy), log2_mul (by positivity) hy,
        log2_div one_pos hXpos]
      simp only [log2, Real.log_one, zero_div]
      ring
  have hkl0 : klDivergence Q R = 0 :=
    le_antisymm (by linarith) (klDivergence_nonneg Q R hac)
  have hQR : Q = R := (klDivergence_eq_zero_iff Q R hac).mp hkl0
  intro x y
  have h := congrArg (fun D : ProbDist (X × Y) => D.pmf (x, y)) hQR
  simpa [R, ProbDist.prod, ProbDist.uniform, div_eq_mul_inv, mul_comm] using h

/-- Helper: first term of `E_sp^SW` at the corner. -/
private lemma Esp_term1_eq [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) :
    sInf { v : ℝ | ∃ Q : ProbDist (X × Y),
      log2 (Fintype.card X : ℝ) ≤ condEntropy Q ∧ v = klDivergence Q P } =
    -log2 ((Fintype.card X : ℝ) *
      ∑ y : Y, (∏ x : X, P.pmf (x, y)) ^ ((1 : ℝ) / (Fintype.card X : ℝ))) := by
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set w : Y → ℝ := fun y => (Fintype.card X : ℝ) *
    (∏ x : X, P.pmf (x, y)) ^ ((1 : ℝ) / (Fintype.card X : ℝ))
  have hwpos : ∀ y : Y, 0 < w y := fun y =>
    mul_pos hXpos (Real.rpow_pos_of_pos (Finset.prod_pos fun x _ => hpos x y) _)
  set Z := ∑ y : Y, w y
  have hZpos : 0 < Z := Finset.sum_pos (fun y _ => hwpos y) Finset.univ_nonempty
  have hZeq : Z = (Fintype.card X : ℝ) *
      ∑ y : Y, (∏ x : X, P.pmf (x, y)) ^ ((1 : ℝ) / (Fintype.card X : ℝ)) := by
    unfold Z w; rw [← Finset.mul_sum]
  rw [← hZeq]
  have hkl_prod : ∀ qY : ProbDist Y,
      klDivergence ((ProbDist.uniform : ProbDist X).prod qY) P =
        ∑ y : Y, if qY.pmf y ≤ 0 then 0 else qY.pmf y * log2 (qY.pmf y / w y) := by
    intro qY
    unfold klDivergence ProbDist.prod ProbDist.uniform
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : qY.pmf y ≤ 0
    · have hy0 : qY.pmf y = 0 := le_antisymm hy (qY.nonneg y)
      simp [hy0]
    · push Not at hy
      simp only [not_le.mpr hy, ↓reduceIte]
      have hterm : ∀ x : X,
          (if (1 / (Fintype.card X : ℝ)) * qY.pmf y ≤ 0 then 0
           else (1 / (Fintype.card X : ℝ)) * qY.pmf y *
             log2 (((1 / (Fintype.card X : ℝ)) * qY.pmf y) / P.pmf (x, y))) =
          (qY.pmf y / (Fintype.card X : ℝ)) *
            (log2 (qY.pmf y) - log2 (Fintype.card X : ℝ) - log2 (P.pmf (x, y))) := fun x => by
        have hp : 0 < (1 / (Fintype.card X : ℝ)) * qY.pmf y := mul_pos (by positivity) hy
        simp only [not_le.mpr hp, ↓reduceIte]
        rw [log2_div hp (hpos x y), log2_mul (by positivity) hy, log2_div one_pos hXpos]
        simp only [log2, Real.log_one, zero_div]
        ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      have hlogw : log2 (w y) = log2 (Fintype.card X : ℝ) +
          (1 / (Fintype.card X : ℝ)) * ∑ x : X, log2 (P.pmf (x, y)) := by
        unfold w
        rw [log2_mul hXpos (Real.rpow_pos_of_pos (Finset.prod_pos fun x _ => hpos x y) _),
          log2_rpow (Finset.prod_pos fun x _ => hpos x y),
          log2_prod Finset.univ (fun x => P.pmf (x, y)) (fun x _ => hpos x y)]
      rw [log2_div hy (hwpos y), hlogw]
      field_simp [hXpos.ne']
      ring
  let qYstar : ProbDist Y :=
    { pmf := fun y => w y / Z
      nonneg := fun y => div_nonneg (hwpos y).le hZpos.le
      sum_one := by rw [← Finset.sum_div]; exact div_self hZpos.ne' }
  let Qstar : ProbDist (X × Y) := (ProbDist.uniform : ProbDist X).prod qYstar
  have hsh_unifX : shannonEntropy (ProbDist.uniform : ProbDist X) = log2 (Fintype.card X : ℝ) := by
    unfold shannonEntropy negPLogP ProbDist.uniform
    have h1 : ¬ ((1 : ℝ) / (Fintype.card X : ℝ) ≤ 0) := not_le.mpr (by positivity)
    simp only [h1, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [log2_div one_pos hXpos]; simp only [log2, Real.log_one, zero_div]
    field_simp [hXpos.ne']; ring
  have hQstar_ce : log2 (Fintype.card X : ℝ) ≤ condEntropy Qstar := by
    have hce : condEntropy Qstar = log2 (Fintype.card X : ℝ) := by
      unfold condEntropy Qstar
      have h1 : shannonEntropy ((ProbDist.uniform : ProbDist X).prod qYstar) =
          shannonEntropy (ProbDist.uniform : ProbDist X) + shannonEntropy qYstar :=
        shannonEntropy_prod ProbDist.uniform qYstar
      have h2 : ((ProbDist.uniform : ProbDist X).prod qYstar).snd = qYstar := by
        cases qYstar with | mk pmf nn s1 =>
        simp only [ProbDist.snd, ProbDist.prod, ProbDist.uniform]
        congr 1; funext y
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          mul_one_div_cancel hXpos.ne', one_mul]
      rw [h1, h2, hsh_unifX]
      ring
    linarith
  have hQstar_kl : klDivergence Qstar P = -log2 Z := by
    rw [hkl_prod qYstar]
    have hterm : ∀ y : Y,
        (if qYstar.pmf y ≤ 0 then 0 else qYstar.pmf y * log2 (qYstar.pmf y / w y)) =
        qYstar.pmf y * (-log2 Z) := fun y => by
      have hp : 0 < qYstar.pmf y := div_pos (hwpos y) hZpos
      simp only [not_le.mpr hp, ↓reduceIte]
      congr 1
      have h1 : qYstar.pmf y / w y = 1 / Z := by
        change (w y / Z) / w y = 1 / Z
        field_simp [(hwpos y).ne', hZpos.ne']
      rw [h1, log2_div one_pos hZpos]; simp [log2]
    simp_rw [hterm, ← Finset.sum_mul, qYstar.sum_one, one_mul]
  have hlb : ∀ Q : ProbDist (X × Y), log2 (Fintype.card X : ℝ) ≤ condEntropy Q →
      -log2 Z ≤ klDivergence Q P := by
    intro Q hge
    have hQeq : Q = (ProbDist.uniform : ProbDist X).prod Q.snd := by
      cases Q with | mk pmf nn s1 =>
      have hf := condEntropy_ge_log2_card_iff ⟨pmf, nn, s1⟩ hge
      congr 1; funext ⟨x, y⟩
      simpa [ProbDist.prod, ProbDist.uniform, div_eq_mul_inv, mul_comm] using hf x y
    rw [hQeq, hkl_prod Q.snd]
    exact gibbs_unnormalized Q.snd w hwpos
  apply le_antisymm
  · exact csInf_le ⟨-log2 Z, by rintro _ ⟨Q, hge, rfl⟩; exact hlb Q hge⟩
      ⟨Qstar, hQstar_ce, hQstar_kl.symm⟩
  · exact le_csInf ⟨_, ⟨Qstar, hQstar_ce, rfl⟩⟩ (by rintro _ ⟨Q, hge, rfl⟩; exact hlb Q hge)

/-- **Proposition 1 (Part 2, `E_sp^SW` at the corner):** Exact closed form for
    `swSpherePackingExp P (log2 |X|) (log2 |Y|)`. -/
theorem prop_classical_corner_Esp [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) :
    swSpherePackingExp P (log2 (Fintype.card X : ℝ)) (log2 (Fintype.card Y : ℝ)) =
      min (-log2 ((Fintype.card X : ℝ) *
            ∑ y : Y, (∏ x : X, P.pmf (x, y)) ^ ((1 : ℝ) / (Fintype.card X : ℝ))))
        (min (-log2 ((Fintype.card Y : ℝ) *
              ∑ x : X, (∏ y : Y, P.pmf (x, y)) ^ ((1 : ℝ) / (Fintype.card Y : ℝ))))
          (klDivergence (ProbDist.uniform : ProbDist (X × Y)) P)) := by
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold swSpherePackingExp
  rw [Esp_term1_eq P hpos]
  congr 1
  have hterm2 :
      sInf { v : ℝ | ∃ Q : ProbDist (X × Y),
        log2 (Fintype.card Y : ℝ) ≤ condEntropy (swapDist Q) ∧ v = klDivergence Q P } =
      -log2 ((Fintype.card Y : ℝ) *
        ∑ x : X, (∏ y : Y, P.pmf (x, y)) ^ ((1 : ℝ) / (Fintype.card Y : ℝ))) := by
    have hswap := Esp_term1_eq (swapDist P) (fun y x => hpos x y)
    have hset : { v : ℝ | ∃ Q : ProbDist (X × Y),
        log2 (Fintype.card Y : ℝ) ≤ condEntropy (swapDist Q) ∧ v = klDivergence Q P } =
        { v : ℝ | ∃ Q' : ProbDist (Y × X),
        log2 (Fintype.card Y : ℝ) ≤ condEntropy Q' ∧ v = klDivergence Q' (swapDist P) } := by
      ext v; constructor
      · rintro ⟨Q, hge, rfl⟩
        refine ⟨swapDist Q, hge, ?_⟩
        unfold klDivergence swapDist
        exact (Fintype.sum_equiv (Equiv.prodComm Y X) _ _ (fun ⟨_, _⟩ => rfl)).symm
      · rintro ⟨Q', hge, rfl⟩
        refine ⟨swapDist Q', by simpa [swapDist_swapDist] using hge, ?_⟩
        unfold klDivergence swapDist
        exact Fintype.sum_equiv (Equiv.prodComm Y X) _ _ (fun ⟨_, _⟩ => rfl)
    rw [hset, hswap]; rfl
  have hterm3 :
      sInf { v : ℝ | ∃ Q : ProbDist (X × Y),
        log2 (Fintype.card X : ℝ) + log2 (Fintype.card Y : ℝ) ≤ shannonEntropy Q ∧
        v = klDivergence Q P } =
      klDivergence (ProbDist.uniform : ProbDist (X × Y)) P := by
    have hsum_log : log2 (Fintype.card X : ℝ) + log2 (Fintype.card Y : ℝ) =
        log2 (Fintype.card (X × Y) : ℝ) := by
      rw [Fintype.card_prod, Nat.cast_mul, log2_mul hXpos hYpos]
    have huniq : ∀ Q : ProbDist (X × Y),
        log2 (Fintype.card (X × Y) : ℝ) ≤ shannonEntropy Q → Q = ProbDist.uniform := by
      intro Q hge
      have hkl : klDivergence Q (ProbDist.uniform : ProbDist (X × Y)) =
          log2 (Fintype.card (X × Y) : ℝ) - shannonEntropy Q := by
        unfold klDivergence shannonEntropy ProbDist.uniform
        have hc : (0 : ℝ) < (Fintype.card (X × Y) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hconst : log2 (Fintype.card (X × Y) : ℝ) =
            ∑ xy : X × Y, Q.pmf xy * log2 (Fintype.card (X × Y) : ℝ) := by
          rw [← Finset.sum_mul, Q.sum_one, one_mul]
        rw [hconst, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun xy _ => ?_
        by_cases hq : Q.pmf xy ≤ 0
        · have h0 : Q.pmf xy = 0 := le_antisymm hq (Q.nonneg xy); simp [negPLogP, h0]
        · push Not at hq
          simp only [negPLogP, not_le.mpr hq, ↓reduceIte]
          rw [log2_div hq (by positivity), log2_div one_pos hc]
          simp only [log2, Real.log_one, zero_div]; ring
      have hac : AbsCont Q ProbDist.uniform := fun a h => by
        exfalso; exact absurd h (by positivity : (1 : ℝ) / (Fintype.card (X × Y) : ℝ) ≠ 0)
      have h0 : klDivergence Q ProbDist.uniform = 0 :=
        le_antisymm (by linarith) (klDivergence_nonneg Q ProbDist.uniform hac)
      exact (klDivergence_eq_zero_iff Q ProbDist.uniform hac).mp h0
    have hset : { v : ℝ | ∃ Q : ProbDist (X × Y),
        log2 (Fintype.card X : ℝ) + log2 (Fintype.card Y : ℝ) ≤ shannonEntropy Q ∧
        v = klDivergence Q P } = {klDivergence (ProbDist.uniform : ProbDist (X × Y)) P} := by
      ext v; constructor
      · rintro ⟨Q, hge, rfl⟩
        rw [hsum_log] at hge
        rw [huniq Q hge]; rfl
      · rintro rfl
        refine ⟨ProbDist.uniform, ?_, rfl⟩
        have hc : (0 : ℝ) < (Fintype.card (X × Y) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hsu : shannonEntropy (ProbDist.uniform : ProbDist (X × Y)) =
            log2 (Fintype.card (X × Y) : ℝ) := by
          unfold shannonEntropy negPLogP ProbDist.uniform
          have h1 : ¬ ((1 : ℝ) / (Fintype.card (X × Y) : ℝ) ≤ 0) := not_le.mpr (by positivity)
          simp only [h1, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [log2_div one_pos hc]; simp only [log2, Real.log_one, zero_div]
          field_simp [hc.ne']; ring
        rw [hsum_log, hsu]
    rw [hset, csInf_singleton]
  rw [hterm2, hterm3]

/-! ### Lemma 3: Tilted Chebyshev lower bound for symmetric pairs -/

/-- Minimum transition probability `w_min = min_{x, y} W(y | x)`. -/
noncomputable def wMin [Nonempty X] [Nonempty Y] (W : DMC X Y) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun xy : X × Y => W.trans xy.1 xy.2)

lemma wMin_le [Nonempty X] [Nonempty Y] (W : DMC X Y) (x : X) (y : Y) :
    wMin W ≤ W.trans x y :=
  Finset.inf'_le (f := fun xy : X × Y => W.trans xy.1 xy.2) (Finset.mem_univ (x, y))

lemma wMin_pos [Nonempty X] [Nonempty Y] (W : DMC X Y) (hpos : ∀ x y, 0 < W.trans x y) :
    0 < wMin W := by
  unfold wMin; rw [Finset.lt_inf'_iff]; intro p _; exact hpos p.1 p.2

/-- Tilted product law `R(y^n) = ∏_i √(W(y_i|x_i) W(y_i|x'_i)) / BC_W(x_i, x'_i)`. -/
noncomputable def tiltedLaw (W : DMC X Y) {n : ℕ} (x x' : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∏ i : Fin n, Real.sqrt (W.trans (x i) (y i) * W.trans (x' i) (y i)) /
    bhattCoeff W (x i) (x' i)

/-- Per-coordinate log-likelihood ratio `Λ_i(y_i) = log₂(W(y_i|x_i) / W(y_i|x'_i))`. -/
noncomputable def llrCoord (W : DMC X Y) (a b : X) (y : Y) : ℝ :=
  log2 (W.trans a y / W.trans b y)

/-- Total log-likelihood ratio `Λ(y^n) = ∑_i Λ_i(y_i)`. -/
noncomputable def llr (W : DMC X Y) {n : ℕ} (x x' : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∑ i : Fin n, llrCoord W (x i) (x' i) (y i)

/-- Minimum average ML pairwise testing error `P_{e,ML}({x^n, x'^n})`. -/
noncomputable def mlPairError (W : DMC X Y) {n : ℕ} (x x' : Fin n → X) : ℝ :=
  (1 / 2 : ℝ) * ∑ y : Fin n → Y,
    min ((W.power n).trans x y) ((W.power n).trans x' y)

/-- **Lemma 3 (Tilted Chebyshev Lower Bound for Symmetric Pairs):**
    If `E_R[Λ(Y^n)] = 0`, then for every `n ≥ 1`,
    `P_{e,ML}({x^n, x'^n}) ≥ (1/2) (1 - v_W / n^(1/3)) 2^(-n^(2/3)/2) ∏_i BC_W(x_i, x'_i)`. -/
theorem lem_sym_test [Nonempty X] [Nonempty Y] (W : DMC X Y)
    (hpos : ∀ x y, 0 < W.trans x y) {n : ℕ} (hn : 1 ≤ n) (x x' : Fin n → X)
    (hmean : ∑ y : Fin n → Y, tiltedLaw W x x' y * llr W x x' y = 0) :
    let vW := (log2 (1 / wMin W)) ^ 2
    (1 / 2 : ℝ) * (1 - vW / (n : ℝ) ^ ((1 : ℝ) / 3)) *
      (2 : ℝ) ^ (-((n : ℝ) ^ ((2 : ℝ) / 3)) / 2) *
      (∏ i : Fin n, bhattCoeff W (x i) (x' i)) ≤
    mlPairError W x x' := by
  intro vW
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hwmin_pos : 0 < wMin W := wMin_pos W hpos
  have hwmin_le1 : wMin W ≤ 1 := by
    have h1 := wMin_le W (Classical.arbitrary X) (Classical.arbitrary Y)
    have h2 : W.trans (Classical.arbitrary X) (Classical.arbitrary Y) ≤ 1 := by
      rw [← W.sum_one (Classical.arbitrary X)]
      exact Finset.single_le_sum (fun y _ => W.nonneg _ y) (Finset.mem_univ _)
    linarith
  -- Per-coordinate tilted law `r_i(y_i)` sums to 1
  let r : Fin n → Y → ℝ := fun i yi =>
    Real.sqrt (W.trans (x i) yi * W.trans (x' i) yi) / bhattCoeff W (x i) (x' i)
  have hr_nonneg : ∀ i yi, 0 ≤ r i yi := fun i yi =>
    div_nonneg (Real.sqrt_nonneg _) (bhattCoeff_pos W hpos (x i) (x' i)).le
  have hr_sum : ∀ i, ∑ yi : Y, r i yi = 1 := fun i => by
    unfold r; rw [← Finset.sum_div]; exact div_self (bhattCoeff_pos W hpos (x i) (x' i)).ne'
  have hR_sum : ∑ y : Fin n → Y, tiltedLaw W x x' y = 1 := by
    have heq : ∑ y : Fin n → Y, tiltedLaw W x x' y = ∏ i : Fin n, ∑ yi : Y, r i yi := by
      exact (Fintype.prod_sum r).symm
    rw [heq]
    exact Finset.prod_eq_one fun i _ => hr_sum i
  have hR_nonneg : ∀ y : Fin n → Y, 0 ≤ tiltedLaw W x x' y := fun y =>
    Finset.prod_nonneg fun i _ => hr_nonneg i (y i)
  -- Coordinate means `μ_i = E_{r_i}[Λ_i]` satisfy `∑_i μ_i = 0`
  let mu : Fin n → ℝ := fun i => ∑ yi : Y, r i yi * llrCoord W (x i) (x' i) yi
  have hmean_split : ∑ y : Fin n → Y, tiltedLaw W x x' y * llr W x x' y = ∑ i : Fin n, mu i := by
    unfold llr tiltedLaw
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmarg : ∀ f : Y → ℝ,
        ∑ y : Fin n → Y, (∏ j : Fin n, r j (y j)) * f (y i) = ∑ yi : Y, r i yi * f yi := by
      intro f
      let g : Fin n → Y → ℝ := fun j yj => if j = i then r j yj * f yj else r j yj
      have hfactor' : ∀ y : Fin n → Y,
          (∏ j : Fin n, r j (y j)) * f (y i) = ∏ j : Fin n, g j (y j) := fun y => by
        rw [← Finset.mul_prod_erase Finset.univ (fun j => r j (y j)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j => g j (y j)) (Finset.mem_univ i)]
        simp only [g, ↓reduceIte]
        have hrest : ∏ j ∈ Finset.univ.erase i, (if j = i then r j (y j) * f (y j) else r j (y j)) =
            ∏ j ∈ Finset.univ.erase i, r j (y j) :=
          Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
        rw [hrest]; ring
      simp_rw [hfactor']
      rw [(Fintype.prod_sum g).symm,
          ← Finset.mul_prod_erase Finset.univ (fun j => ∑ yj : Y, g j yj) (Finset.mem_univ i)]
      simp only [g, ↓reduceIte]
      have hones : ∏ j ∈ Finset.univ.erase i,
          ∑ yj : Y, (if j = i then r j yj * f yj else r j yj) = 1 :=
        Finset.prod_eq_one fun j hj => by
          simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
          exact hr_sum j
      rw [hones, mul_one]
    exact hmarg (fun yi => llrCoord W (x i) (x' i) yi)
  have hsum_mu : ∑ i : Fin n, mu i = 0 := by linarith
  -- Bound `|Λ_i(y_i)| ≤ log₂(1 / wMin W)`
  have hllr_bound : ∀ i yi, |llrCoord W (x i) (x' i) yi| ≤ log2 (1 / wMin W) := by
    intro i yi
    have ha_le1 : W.trans (x i) yi ≤ 1 := by
      rw [← W.sum_one (x i)]
      exact Finset.single_le_sum (fun y _ => W.nonneg _ y) (Finset.mem_univ yi)
    have hb_le1 : W.trans (x' i) yi ≤ 1 := by
      rw [← W.sum_one (x' i)]
      exact Finset.single_le_sum (fun y _ => W.nonneg _ y) (Finset.mem_univ yi)
    have ha_ge : wMin W ≤ W.trans (x i) yi := wMin_le W (x i) yi
    have hb_ge : wMin W ≤ W.trans (x' i) yi := wMin_le W (x' i) yi
    have h1 : W.trans (x i) yi / W.trans (x' i) yi ≤ 1 / wMin W :=
      div_le_div₀ zero_le_one ha_le1 hwmin_pos hb_ge
    have h2 : wMin W ≤ W.trans (x i) yi / W.trans (x' i) yi := by
      rw [le_div_iff₀ (hpos (x' i) yi)]
      calc wMin W * W.trans (x' i) yi ≤ wMin W * 1 :=
            mul_le_mul_of_nonneg_left hb_le1 hwmin_pos.le
        _ = wMin W := mul_one _
        _ ≤ W.trans (x i) yi := ha_ge
    unfold llrCoord
    rw [abs_le]
    constructor
    · have := log2_le_log2 hwmin_pos h2
      have hinv : log2 (1 / wMin W) = -log2 (wMin W) := by
        rw [log2_div one_pos hwmin_pos]; simp [log2]
      linarith
    · exact log2_le_log2 (div_pos (hpos (x i) yi) (hpos (x' i) yi)) h1
  -- Variance of `Λ(Y^n) = ∑_i (Λ_i(Y_i) - μ_i)` under `R` is `≤ n * vW`
  have hvar : ∑ y : Fin n → Y, tiltedLaw W x x' y * (llr W x x' y) ^ 2 ≤ (n : ℝ) * vW := by
    have hcentered : ∀ y : Fin n → Y,
        llr W x x' y = ∑ i : Fin n, (llrCoord W (x i) (x' i) (y i) - mu i) := fun y => by
      unfold llr; rw [Finset.sum_sub_distrib, hsum_mu, sub_zero]
    simp_rw [hcentered, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcross : ∀ i : Fin n,
        ∑ y : Fin n → Y, ∑ j : Fin n,
          tiltedLaw W x x' y *
            ((llrCoord W (x i) (x' i) (y i) - mu i) * (llrCoord W (x j) (x' j) (y j) - mu j)) =
        ∑ yi : Y, r i yi * (llrCoord W (x i) (x' i) yi - mu i) ^ 2 := by
      intro i
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · -- Diagonal `j = i`
        let gd : Fin n → Y → ℝ := fun k yk =>
          if k = i then r k yk * (llrCoord W (x k) (x' k) yk - mu k) ^ 2 else r k yk
        have hdiag : ∀ y : Fin n → Y,
            tiltedLaw W x x' y *
              ((llrCoord W (x i) (x' i) (y i) - mu i) * (llrCoord W (x i) (x' i) (y i) - mu i)) =
            ∏ k : Fin n, gd k (y k) := fun y => by
          unfold tiltedLaw
          rw [← Finset.mul_prod_erase Finset.univ (fun k => r k (y k)) (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ (fun k => gd k (y k)) (Finset.mem_univ i)]
          simp only [gd, ↓reduceIte]
          have hrest : ∏ k ∈ Finset.univ.erase i,
              (if k = i then r k (y k) * (llrCoord W (x k) (x' k) (y k) - mu k) ^ 2 else r k (y k)) =
              ∏ k ∈ Finset.univ.erase i, r k (y k) :=
            Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
          rw [hrest]; ring
        simp_rw [hdiag]
        rw [(Fintype.prod_sum gd).symm,
            ← Finset.mul_prod_erase Finset.univ (fun k => ∑ yk : Y, gd k yk) (Finset.mem_univ i)]
        simp only [gd, ↓reduceIte]
        have hones : ∏ k ∈ Finset.univ.erase i,
            ∑ yk : Y, (if k = i then r k yk * (llrCoord W (x k) (x' k) yk - mu k) ^ 2 else r k yk) = 1 :=
          Finset.prod_eq_one fun k hk => by
            simp only [Finset.ne_of_mem_erase hk, ↓reduceIte]; exact hr_sum k
        rw [hones, mul_one]
      · -- Off-diagonal `j ≠ i`: factors into product of zero-mean terms
        intro j _ hji
        let go : Fin n → Y → ℝ := fun k yk =>
          if k = i then r k yk * (llrCoord W (x k) (x' k) yk - mu k)
          else if k = j then r k yk * (llrCoord W (x k) (x' k) yk - mu k)
          else r k yk
        have hoff : ∀ y : Fin n → Y,
            tiltedLaw W x x' y *
              ((llrCoord W (x i) (x' i) (y i) - mu i) * (llrCoord W (x j) (x' j) (y j) - mu j)) =
            ∏ k : Fin n, go k (y k) := fun y => by
          unfold tiltedLaw
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          rw [← Finset.mul_prod_erase Finset.univ (fun k => r k (y k)) (Finset.mem_univ i),
              ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => r k (y k)) hj_mem,
              ← Finset.mul_prod_erase Finset.univ (fun k => go k (y k)) (Finset.mem_univ i),
              ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => go k (y k)) hj_mem]
          simp only [go, ↓reduceIte, hji]
          have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
              (if k = i then r k (y k) * (llrCoord W (x k) (x' k) (y k) - mu k)
               else if k = j then r k (y k) * (llrCoord W (x k) (x' k) (y k) - mu k)
               else r k (y k)) =
              ∏ k ∈ (Finset.univ.erase i).erase j, r k (y k) :=
            Finset.prod_congr rfl fun k hk => by
              have hkj : k ≠ j := Finset.ne_of_mem_erase hk
              have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
              simp [hki, hkj]
          rw [hrest]; ring
        simp_rw [hoff]
        rw [(Fintype.prod_sum go).symm,
            ← Finset.mul_prod_erase Finset.univ (fun k => ∑ yk : Y, go k yk) (Finset.mem_univ i)]
        simp only [go, ↓reduceIte]
        have hzero : ∑ yi : Y, r i yi * (llrCoord W (x i) (x' i) yi - mu i) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hr_sum i, one_mul]
          exact sub_self (mu i)
        rw [hzero, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    -- Rewrite LHS using `hcross`
    have hlhs : ∑ i : Fin n, ∑ y : Fin n → Y,
        ∑ j : Fin n, tiltedLaw W x x' y *
          ((llrCoord W (x i) (x' i) (y i) - mu i) * (llrCoord W (x j) (x' j) (y j) - mu j)) =
        ∑ i : Fin n, ∑ yi : Y, r i yi * (llrCoord W (x i) (x' i) yi - mu i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => hcross i
    -- Match the sum order
    have hreorder :
        ∑ y : Fin n → Y, ∑ i : Fin n, ∑ j : Fin n,
          tiltedLaw W x x' y *
            ((llrCoord W (x i) (x' i) (y i) - mu i) * (llrCoord W (x j) (x' j) (y j) - mu j)) =
        ∑ i : Fin n, ∑ yi : Y, r i yi * (llrCoord W (x i) (x' i) yi - mu i) ^ 2 := by
      rw [Finset.sum_comm]; exact hlhs
    -- Wait: after `Finset.sum_comm` above, the goal already has `∑ i, ∑ y, ...`!
    -- Let's bound each coordinate variance `≤ vW`.
    have hcoord : ∀ i : Fin n,
        ∑ yi : Y, r i yi * (llrCoord W (x i) (x' i) yi - mu i) ^ 2 ≤ vW := fun i => by
      have hexp : ∑ yi : Y, r i yi * (llrCoord W (x i) (x' i) yi - mu i) ^ 2 =
          (∑ yi : Y, r i yi * (llrCoord W (x i) (x' i) yi) ^ 2) - (mu i) ^ 2 := by
        have : ∀ yi : Y, r i yi * (llrCoord W (x i) (x' i) yi - mu i) ^ 2 =
            r i yi * (llrCoord W (x i) (x' i) yi) ^ 2 -
              2 * mu i * (r i yi * llrCoord W (x i) (x' i) yi) + r i yi * (mu i) ^ 2 := fun yi => by ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, hr_sum i, one_mul]
        ring
      rw [hexp]
      have hsq : ∑ yi : Y, r i yi * (llrCoord W (x i) (x' i) yi) ^ 2 ≤ vW := by
        calc ∑ yi : Y, r i yi * (llrCoord W (x i) (x' i) yi) ^ 2
            ≤ ∑ yi : Y, r i yi * vW := by
              refine Finset.sum_le_sum fun yi _ => mul_le_mul_of_nonneg_left ?_ (hr_nonneg i yi)
              have hb := hllr_bound i yi
              have hnonneg : 0 ≤ log2 (1 / wMin W) := by
                have hge1 : 1 ≤ 1 / wMin W := (one_le_div hwmin_pos).mpr hwmin_le1
                have := log2_le_log2 one_pos hge1
                have h0 : log2 1 = 0 := by simp [log2]
                linarith
              dsimp only [vW]
              exact sq_le_sq.mpr (by rw [abs_of_nonneg hnonneg]; exact hb)
          _ = vW := by rw [← Finset.sum_mul, hr_sum i, one_mul]
      nlinarith [sq_nonneg (mu i)]
    calc ∑ i : Fin n, ∑ y : Fin n → Y, ∑ j : Fin n,
          tiltedLaw W x x' y *
            ((llrCoord W (x i) (x' i) (y i) - mu i) * (llrCoord W (x j) (x' j) (y j) - mu j))
        = ∑ i : Fin n, ∑ yi : Y, r i yi * (llrCoord W (x i) (x' i) yi - mu i) ^ 2 := hlhs
      _ ≤ ∑ _i : Fin n, vW := Finset.sum_le_sum fun i _ => hcoord i
      _ = (n : ℝ) * vW := by simp
  -- Chebyshev on `A = {y : |Λ(y)| ≤ n^(2/3)}`
  set t := (n : ℝ) ^ ((2 : ℝ) / 3)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hn_pos _
  set A : Finset (Fin n → Y) := Finset.univ.filter (fun y => |llr W x x' y| ≤ t)
  have hcheb : 1 - vW / (n : ℝ) ^ ((1 : ℝ) / 3) ≤ ∑ y ∈ A, tiltedLaw W x x' y := by
    have hcompl : ∑ y ∈ Finset.univ.filter (fun y => ¬ |llr W x x' y| ≤ t), tiltedLaw W x x' y ≤
        vW / (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 : t ^ 2 * ∑ y ∈ Finset.univ.filter (fun y => ¬ |llr W x x' y| ≤ t), tiltedLaw W x x' y ≤
          ∑ y : Fin n → Y, tiltedLaw W x x' y * (llr W x x' y) ^ 2 := by
        rw [Finset.mul_sum]
        calc ∑ y ∈ Finset.univ.filter (fun y => ¬ |llr W x x' y| ≤ t), t ^ 2 * tiltedLaw W x x' y
            ≤ ∑ y ∈ Finset.univ.filter (fun y => ¬ |llr W x x' y| ≤ t),
                tiltedLaw W x x' y * (llr W x x' y) ^ 2 := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hgt : t < |llr W x x' y| := not_le.mp (Finset.mem_filter.mp hy).2
              have hsq : t ^ 2 ≤ (llr W x x' y) ^ 2 := by
                nlinarith [sq_abs (llr W x x' y)]
              nlinarith [hR_nonneg y]
          _ ≤ ∑ y : Fin n → Y, tiltedLaw W x x' y * (llr W x x' y) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun y => mul_nonneg (hR_nonneg y) (sq_nonneg _)
      have ht2 : t ^ 2 = (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
        unfold t
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        have h43 : ((2 : ℝ) / 3) * (2 : ℕ) = (1 : ℝ) + (1 : ℝ) / 3 := by norm_num
        rw [h43, Real.rpow_add hn_pos, Real.rpow_one]
      have hn13 : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
      have h2 := le_trans h1 hvar
      rw [ht2] at h2
      rw [le_div_iff₀ hn13]
      nlinarith
    have hpart : (∑ y ∈ A, tiltedLaw W x x' y) +
        (∑ y ∈ Finset.univ.filter (fun y => ¬ |llr W x x' y| ≤ t), tiltedLaw W x x' y) = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, hR_sum]
    linarith
  -- Pointwise lower bound on `A`: `min(W^n(y|x), W^n(y|x')) ≥ 2^(-t/2) * R(y) * ∏ BC`
  have hpt : ∀ y ∈ A,
      (2 : ℝ) ^ (-t / 2) * tiltedLaw W x x' y * (∏ i : Fin n, bhattCoeff W (x i) (x' i)) ≤
      min ((W.power n).trans x y) ((W.power n).trans x' y) := by
    intro y hy
    have habs : |llr W x x' y| ≤ t := (Finset.mem_filter.mp hy).2
    set p1 := (W.power n).trans x y
    set p2 := (W.power n).trans x' y
    have hp1 : 0 < p1 := Finset.prod_pos (s := Finset.univ) fun i _ => hpos (x i) (y i)
    have hp2 : 0 < p2 := Finset.prod_pos (s := Finset.univ) fun i _ => hpos (x' i) (y i)
    have hprod_eq : tiltedLaw W x x' y * (∏ i : Fin n, bhattCoeff W (x i) (x' i)) =
        Real.sqrt (p1 * p2) := by
      unfold tiltedLaw
      rw [← Finset.prod_mul_distrib]
      have hcancel : ∀ i : Fin n,
          Real.sqrt (W.trans (x i) (y i) * W.trans (x' i) (y i)) / bhattCoeff W (x i) (x' i) *
            bhattCoeff W (x i) (x' i) =
          Real.sqrt (W.trans (x i) (y i) * W.trans (x' i) (y i)) := fun i =>
        div_mul_cancel₀ _ (bhattCoeff_pos W hpos (x i) (x' i)).ne'
      simp_rw [hcancel]
      have hsq_prod : (∏ i : Fin n, Real.sqrt (W.trans (x i) (y i) * W.trans (x' i) (y i))) ^ 2 =
          p1 * p2 := by
        rw [← Finset.prod_pow]
        simp_rw [Real.sq_sqrt (mul_nonneg (W.nonneg _ _) (W.nonneg _ _)), Finset.prod_mul_distrib]
        rfl
      have hnn : 0 ≤ ∏ i : Fin n, Real.sqrt (W.trans (x i) (y i) * W.trans (x' i) (y i)) :=
        Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
      rw [← hsq_prod, Real.sqrt_sq hnn]
    have hllr_eq : llr W x x' y = log2 (p1 / p2) := by
      unfold llr llrCoord
      have hdiv_prod : p1 / p2 = ∏ i : Fin n, (W.trans (x i) (y i) / W.trans (x' i) (y i)) :=
        (Finset.prod_div_distrib (s := Finset.univ) (f := fun i => W.trans (x i) (y i))
          (g := fun i => W.trans (x' i) (y i))).symm
      rw [hdiv_prod, log2_prod Finset.univ _ (fun i _ => div_pos (hpos _ _) (hpos _ _))]
    have hmin_eq : min p1 p2 = Real.sqrt (p1 * p2) * (2 : ℝ) ^ (-|llr W x x' y| / 2) := by
      rw [hllr_eq]
      by_cases hle : p1 ≤ p2
      · rw [min_eq_left hle]
        have hrat : p1 / p2 ≤ 1 := (div_le_one hp2).mpr hle
        have hlog_le : log2 (p1 / p2) ≤ 0 := by
          have := log2_le_log2 (div_pos hp1 hp2) hrat; simpa [log2] using this
        have hpow : (2 : ℝ) ^ (-|log2 (p1 / p2)| / 2) = Real.sqrt (p1 / p2) := by
          rw [abs_of_nonpos hlog_le, neg_neg, show log2 (p1 / p2) / 2 = log2 (p1 / p2) * (1 / 2) by ring,
            Real.rpow_mul (by norm_num), two_rpow_log2 (div_pos hp1 hp2), ← Real.sqrt_eq_rpow]
        rw [hpow, Real.sqrt_div hp1.le, Real.sqrt_mul hp1.le]
        have hrp2 : Real.sqrt p2 ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
        field_simp [hrp2]
        exact (Real.sq_sqrt hp1.le).symm
      · push Not at hle
        rw [min_eq_right hle.le]
        have hrat : 1 ≤ p1 / p2 := (one_le_div hp2).mpr hle.le
        have hlog_ge : 0 ≤ log2 (p1 / p2) := by
          have := log2_le_log2 one_pos hrat; simpa [log2] using this
        have hneg : -log2 (p1 / p2) = log2 (p2 / p1) := by
          rw [log2_div hp1 hp2, log2_div hp2 hp1]; ring
        have hpow : (2 : ℝ) ^ (-|log2 (p1 / p2)| / 2) = Real.sqrt (p2 / p1) := by
          rw [abs_of_nonneg hlog_ge, hneg, show log2 (p2 / p1) / 2 = log2 (p2 / p1) * (1 / 2) by ring,
            Real.rpow_mul (by norm_num), two_rpow_log2 (div_pos hp2 hp1), ← Real.sqrt_eq_rpow]
        rw [hpow, Real.sqrt_div hp2.le, Real.sqrt_mul hp1.le]
        have hrp1 : Real.sqrt p1 ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
        field_simp [hrp1]
        exact (Real.sq_sqrt hp2.le).symm
    rw [hmin_eq, mul_assoc, hprod_eq, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  -- Sum over `A` and conclude
  unfold mlPairError
  have hbc_nn : 0 ≤ ∏ i : Fin n, bhattCoeff W (x i) (x' i) :=
    Finset.prod_nonneg fun i _ => (bhattCoeff_pos W hpos (x i) (x' i)).le
  calc (1 / 2 : ℝ) * (1 - vW / (n : ℝ) ^ ((1 : ℝ) / 3)) * (2 : ℝ) ^ (-t / 2) *
        (∏ i : Fin n, bhattCoeff W (x i) (x' i))
      ≤ (1 / 2 : ℝ) * (∑ y ∈ A, tiltedLaw W x x' y) * (2 : ℝ) ^ (-t / 2) *
        (∏ i : Fin n, bhattCoeff W (x i) (x' i)) := by
        have hfac : 0 ≤ (2 : ℝ) ^ (-t / 2) * (∏ i : Fin n, bhattCoeff W (x i) (x' i)) := by
          positivity
        nlinarith
    _ = (1 / 2 : ℝ) * ∑ y ∈ A,
        (2 : ℝ) ^ (-t / 2) * tiltedLaw W x x' y * (∏ i : Fin n, bhattCoeff W (x i) (x' i)) := by
        have h1 : (1 / 2 : ℝ) * (∑ y ∈ A, tiltedLaw W x x' y) * (2 : ℝ) ^ (-t / 2) *
            (∏ i : Fin n, bhattCoeff W (x i) (x' i)) =
            (1 / 2 : ℝ) * ((∑ y ∈ A, tiltedLaw W x x' y) *
              ((2 : ℝ) ^ (-t / 2) * (∏ i : Fin n, bhattCoeff W (x i) (x' i)))) := by ring
        rw [h1, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun y _ => by ring
    _ ≤ (1 / 2 : ℝ) * ∑ y ∈ A, min ((W.power n).trans x y) ((W.power n).trans x' y) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑ y : Fin n → Y, min ((W.power n).trans x y) ((W.power n).trans x' y) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun y =>
            le_min ((W.power n).nonneg x y) ((W.power n).nonneg x' y)) (by norm_num)

end InfoTheory.PaperProofs.SlepianWolfHighRateCorner

