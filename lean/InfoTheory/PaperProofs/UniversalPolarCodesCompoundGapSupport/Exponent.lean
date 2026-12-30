import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.Weyl
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.NumberTheory.Real.Irrational

/-!
# Theorem 3: the optimal kernel-size exponent is one

`gap` is the optimal compound gap `C - sup_G R_G(F)` over all invertible
kernels of size `ℓ`. For every finite family `F ⊂ BMS(C)` containing
`S = BSC(h₂⁻¹(1-C))` and `E = BEC(1-C)` (in particular for `F = {S, E}`):

* `gap ≥ c_C/ℓ` (standard ties), `gap = Θ(1/ℓ)` whenever a radix with summable
  small denominators exists, hence for rational `C` and for almost every `C`;
* `log (1/gap) / log ℓ → 1` for every `C ∈ (0,1)`.
-/

open scoped BigOperators
open Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace Exponent

open InfoTheory.Solutions.PolarCodeScalingExponent InfoTheory.Bridge
open InfoTheory.Problems.PolarCodeScalingExponent
open Toeplitz UniversalConverse Weyl

/-! ### The optimal compound gap -/

/-- A choice of SC decoders for every kernel. -/
abbrev KernelDecoders := (ℓ : ℕ) → (Fin ℓ → Fin ℓ → ZMod 2) → DecoderFamily ℓ

/-- Arbitrary SC tie-breaking. -/
def AnyTies (D : KernelDecoders) : Prop :=
  ∀ (ℓ : ℕ) (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) W m A, IsSCDecision hℓ G W (D ℓ G W m A)

/-- Standard SC tie-breaking. -/
def StandardTies (D : KernelDecoders) : Prop :=
  ∀ (ℓ : ℕ) (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) W m A, IsStandardSC hℓ G W (D ℓ G W m A)

theorem StandardTies.any {D : KernelDecoders} (h : StandardTies D) : AnyTies D :=
  fun ℓ hℓ G W m A => (h ℓ hℓ G W m A).1

/-- `g_ℓ(C; F) = C - sup_{G ∈ GL_ℓ} R_G(F)`. -/
noncomputable def gap (D : KernelDecoders) (C : ℝ) (F : Finset FiniteBMS) (ℓ : ℕ) : ℝ :=
  if hℓ : 0 < ℓ then
    C - ⨆ G : {G : Fin ℓ → Fin ℓ → ZMod 2 // IsInvertibleKernel ℓ G},
      compoundRate ℓ ↑F (scError hℓ G.1 (D ℓ G.1))
  else 0

theorem invertible_nonempty (ℓ : ℕ) :
    Nonempty {G : Fin ℓ → Fin ℓ → ZMod 2 // IsInvertibleKernel ℓ G} :=
  ⟨⟨fun i j => if i = j then 1 else 0, fun i j => if i = j then 1 else 0, fun i j => by simp⟩⟩

theorem rate_bdd (D : KernelDecoders) (F : Finset FiniteBMS) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    BddAbove (Set.range fun G : {G : Fin ℓ → Fin ℓ → ZMod 2 // IsInvertibleKernel ℓ G} =>
      compoundRate ℓ ↑F (scError hℓ G.1 (D ℓ G.1))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨G, rfl⟩
  exact compoundRate_le (fun W m => (seqBlockError_empty hℓ G.1 W _).le)
    fun R _ hR => compoundAchievable_le_one hR

theorem gap_le_of_kernel (D : KernelDecoders) (C : ℝ) (F : Finset FiniteBMS) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {G : Fin ℓ → Fin ℓ → ZMod 2} (hG : IsInvertibleKernel ℓ G) :
    gap D C F ℓ ≤ C - compoundRate ℓ ↑F (scError hℓ G (D ℓ G)) := by
  rw [gap, dif_pos hℓ]
  exact sub_le_sub_left (le_ciSup (rate_bdd D F hℓ) ⟨G, hG⟩) C

theorem gap_le_capacity (D : KernelDecoders) (C : ℝ) (F : Finset FiniteBMS) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    gap D C F ℓ ≤ C := by
  obtain ⟨G, hG⟩ := invertible_nonempty ℓ
  have h := gap_le_of_kernel D C F hℓ hG
  have h0 : 0 ≤ compoundRate ℓ ↑F (scError hℓ G (D ℓ G)) :=
    le_compoundRate le_rfl (compoundAchievable_zero fun W m => (seqBlockError_empty hℓ G W _).le)
  linarith

/-! ### The capacity parametrization -/

/-- `p = h₂⁻¹(1 - C)`. -/
noncomputable def pOf (C : ℝ) : ℝ := invBinaryEntropy (1 - C)

variable {C : ℝ}

theorem h2_pOf (h0 : 0 < C) (h1 : C < 1) : binaryEntropy (pOf C) = 1 - C :=
  binaryEntropy_invBinaryEntropy (by linarith) (by linarith)

theorem pOf_pos (h0 : 0 < C) (h1 : C < 1) : 0 < pOf C := by
  refine lt_of_le_of_ne (invBinaryEntropy_mem_Icc (by linarith) (by linarith)).1 fun h => ?_
  have h2 := h2_pOf h0 h1
  rw [← h, binaryEntropy_zero'] at h2
  linarith

theorem pOf_lt (h0 : 0 < C) (h1 : C < 1) : pOf C < 1 / 2 := by
  refine lt_of_le_of_ne (invBinaryEntropy_mem_Icc (by linarith) (by linarith)).2 fun h => ?_
  have h2 := h2_pOf h0 h1
  rw [h, binaryEntropy_half'] at h2
  linarith

/-- `S = BSC(h₂⁻¹(1-C))`. -/
noncomputable def SC (h0 : 0 < C) (h1 : C < 1) : FiniteBMS := chS (pOf C) (pOf_pos h0 h1) (pOf_lt h0 h1)

/-- `E = BEC(1-C)`. -/
noncomputable def EC (h0 : 0 < C) (h1 : C < 1) : FiniteBMS := chE (pOf C) (pOf_pos h0 h1) (pOf_lt h0 h1)

/-- A finite family in `BMS(C)` that contains `S` and `E`. -/
structure Family (h0 : 0 < C) (h1 : C < 1) (F : Finset FiniteBMS) : Prop where
  memS : SC h0 h1 ∈ F
  memE : EC h0 h1 ∈ F
  cap : ∀ W ∈ F, W.entropy = 1 - C

open Classical in
/-- The pair `{S, E}` itself. -/
theorem pair_family (h0 : 0 < C) (h1 : C < 1) : Family h0 h1 {SC h0 h1, EC h0 h1} where
  memS := by simp
  memE := by simp
  cap := by
    intro W hW
    rcases Finset.mem_insert.1 hW with rfl | hW
    · exact (chS_entropy _ _).trans (h2_pOf h0 h1)
    · rw [Finset.mem_singleton.1 hW]; exact (chE_entropy _ _).trans (h2_pOf h0 h1)

/-- **Lower bound.** `c_C/ℓ ≤ g_ℓ` for every `ℓ ≥ 2`. -/
theorem gap_ge (hES : EfronStein) (h0 : 0 < C) (h1 : C < 1) {F : Finset FiniteBMS}
    (hF : Family h0 h1 F) {D : KernelDecoders} (hD : StandardTies D) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    cC (pOf C) / ℓ ≤ gap D C F ℓ := by
  have hℓ0 : 0 < ℓ := by omega
  rw [gap, dif_pos hℓ0]
  haveI := invertible_nonempty ℓ
  have h : ∀ G : {G : Fin ℓ → Fin ℓ → ZMod 2 // IsInvertibleKernel ℓ G},
      compoundRate ℓ ↑F (scError hℓ0 G.1 (D ℓ G.1)) ≤ C - cC (pOf C) / ℓ := by
    intro G
    have a := (universal_converse hES (pOf_pos h0 h1) (pOf_lt h0 h1) hℓ G.1 G.2 (D ℓ G.1)
      fun W m A => hD ℓ hℓ0 G.1 W m A).2
    rw [h2_pOf h0 h1] at a
    have b : compoundRate ℓ ↑F (scError hℓ0 G.1 (D ℓ G.1)) ≤
        compoundRate ℓ {SC h0 h1, EC h0 h1} (scError hℓ0 G.1 (D ℓ G.1)) := by
      refine compoundRate_anti ?_ fun W m => (seqBlockError_empty hℓ0 G.1 W _).le
      rintro W (rfl | rfl)
      · exact hF.memS
      · exact hF.memE
    change _ ≤ _ - compoundRate ℓ {SC h0 h1, EC h0 h1} (scError hℓ0 G.1 (D ℓ G.1)) at a
    linarith
  linarith [ciSup_le h]

/-- **Upper bound at a finite depth**, from Theorem 2. -/
theorem gap_le (hKSU : KSUTheorem9) (h0 : 0 < C) (h1 : C < 1) {F : Finset FiniteBMS}
    (hF : Family h0 h1 F) {D : KernelDecoders} (hD : AnyTies D) {ℓ b J : ℕ} (hb : 2 ≤ b)
    (hℓ : b + 2 ≤ ℓ) (hz : ∀ j, 1 ≤ j → j ≤ J → 0 < dnorm ((b : ℝ) ^ j * (1 - C))) :
    gap D C F ℓ ≤ ((b : ℝ) ^ J)⁻¹ + 56 * F.card * b / ℓ * (1 + radixSum b (1 - C) J) := by
  have hℓ0 : 0 < ℓ := by omega
  obtain ⟨G, hpol, hG⟩ := toeplitz_achievability hKSU (H := 1 - C) (by linarith) (by linarith) hb hℓ hz
  have h := (hG (D ℓ G) fun W m A => hD ℓ hℓ0 G W m A).2 F ⟨_, hF.memS⟩ hF.cap
  rw [sub_sub_cancel] at h
  exact (gap_le_of_kernel D C F hℓ0 hpol.1).trans h

/-! ### Part 2: `Θ(1/ℓ)` from one good radix -/

/-- `b` is a good radix for `H`: `‖b^j H‖ > 0` for `j ≥ 1` and
`Σ_{j≥1} b^{1-j}/‖b^j H‖ < ∞`. -/
def GoodRadix (b : ℕ) (H : ℝ) : Prop :=
  2 ≤ b ∧ (∀ j, 1 ≤ j → 0 < dnorm ((b : ℝ) ^ j * H)) ∧
    Summable fun j : ℕ => ((b : ℝ) ^ j)⁻¹ / dnorm ((b : ℝ) ^ (j + 1) * H)

/-- `g_ℓ = Θ(1/ℓ)`, with explicit constants valid from `ℓ = 2`. -/
def ThetaInv (g : ℕ → ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ ℓ : ℕ, 2 ≤ ℓ → c₁ / ℓ ≤ g ℓ ∧ g ℓ ≤ c₂ / ℓ

theorem gap_le_of_goodRadix (hKSU : KSUTheorem9) (h0 : 0 < C) (h1 : C < 1) {F : Finset FiniteBMS}
    (hF : Family h0 h1 F) {D : KernelDecoders} (hD : AnyTies D) {b : ℕ} (hb : GoodRadix b (1 - C)) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ ℓ : ℕ, 2 ≤ ℓ → gap D C F ℓ ≤ c₂ / ℓ := by
  obtain ⟨hb2, hpos, hsum⟩ := hb
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  set S := ∑' j : ℕ, ((b : ℝ) ^ j)⁻¹ / dnorm ((b : ℝ) ^ (j + 1) * (1 - C)) with hS
  have hnn : ∀ j : ℕ, 0 ≤ ((b : ℝ) ^ j)⁻¹ / dnorm ((b : ℝ) ^ (j + 1) * (1 - C)) := fun j =>
    div_nonneg (by positivity) (dnorm_nonneg _)
  have hS0 : 0 ≤ S := tsum_nonneg hnn
  have hrS : ∀ J, radixSum b (1 - C) J ≤ S := fun J => hsum.sum_le_tsum _ fun j _ => hnn j
  refine ⟨56 * F.card * b * (1 + S) + (b + 2), by positivity, fun ℓ hℓ => ?_⟩
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  rw [add_div]
  rcases le_or_gt (b + 2) ℓ with h | h
  · have hJ : ∀ J : ℕ, gap D C F ℓ ≤ ((b : ℝ) ^ J)⁻¹ + 56 * F.card * b * (1 + S) / ℓ := by
      intro J
      refine (gap_le hKSU h0 h1 hF hD hb2 h (J := J) fun j hj _ => hpos j hj).trans ?_
      refine add_le_add le_rfl ?_
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hℓR.le
      exact mul_le_mul_of_nonneg_left (by linarith [hrS J]) (by positivity)
    have hlim : Tendsto (fun J : ℕ => ((b : ℝ) ^ J)⁻¹ + 56 * F.card * b * (1 + S) / ℓ) atTop
        (𝓝 (0 + 56 * F.card * b * (1 + S) / ℓ)) := by
      refine Tendsto.add_const _ ?_
      exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by linarith))
    have := ge_of_tendsto' hlim hJ
    rw [zero_add] at this
    linarith [div_nonneg (by positivity : (0 : ℝ) ≤ b + 2) hℓR.le]
  · have h2 := gap_le_capacity D C F (by omega : 0 < ℓ)
    have h3 : (1 : ℝ) ≤ (b + 2) / ℓ := by
      rw [le_div_iff₀ hℓR, one_mul]; exact_mod_cast h.le
    have h4 : 0 ≤ 56 * (F.card : ℝ) * b * (1 + S) / ℓ := by positivity
    linarith

/-- **Theorem 3(2), criterion.** -/
theorem theta_of_goodRadix (hKSU : KSUTheorem9) (hES : EfronStein) (h0 : 0 < C) (h1 : C < 1)
    {F : Finset FiniteBMS} (hF : Family h0 h1 F) {D : KernelDecoders} (hD : StandardTies D) {b : ℕ}
    (hb : GoodRadix b (1 - C)) : ThetaInv (gap D C F) := by
  obtain ⟨c₂, -, h⟩ := gap_le_of_goodRadix hKSU h0 h1 hF hD.any hb
  exact ⟨cC (pOf C), c₂, cC_pos (pOf_pos h0 h1) (pOf_lt h0 h1),
    fun ℓ hℓ => ⟨gap_ge hES h0 h1 hF hD hℓ, h ℓ hℓ⟩⟩

theorem dnorm_add_int (y : ℝ) (n : ℤ) : dnorm (y + n) = dnorm y := by
  rw [dnorm_eq, dnorm_eq, Int.fract_add_intCast]

theorem dnorm_pos_of_not_int {y : ℝ} (h : ∀ n : ℤ, y ≠ n) : 0 < dnorm y := by
  refine lt_of_le_of_ne (dnorm_nonneg _) fun h2 => h (round y) ?_
  have := abs_eq_zero.1 h2.symm
  linarith

/-- Rational entropies have a good radix: `b = q₀ + 1` for denominator `q₀`. -/
theorem goodRadix_rational {H : ℝ} (h0 : 0 < H) (h1 : H < 1) (hq : ∃ a : ℚ, H = a) :
    ∃ b, GoodRadix b H := by
  obtain ⟨a, rfl⟩ := hq
  have hden : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_nz
  have hconst : ∀ j : ℕ, dnorm (((a.den + 1 : ℕ) : ℝ) ^ j * (a : ℝ)) = dnorm (a : ℝ) := by
    intro j
    obtain ⟨t, ht⟩ : ∃ t : ℤ, ((a.den + 1 : ℕ) : ℤ) ^ j = 1 + a.den * t := by
      have : (a.den : ℤ) ∣ ((a.den + 1 : ℕ) : ℤ) ^ j - 1 := by
        have h := sub_dvd_pow_sub_pow ((a.den + 1 : ℕ) : ℤ) 1 j
        rw [one_pow] at h
        simpa using h
      obtain ⟨t, ht⟩ := this
      exact ⟨t, by linarith⟩
    have htR : (((a.den + 1 : ℕ) : ℝ)) ^ j = 1 + a.den * t := by exact_mod_cast ht
    have ha : (a.den : ℝ) * (a : ℝ) = a.num := by
      have := Rat.den_mul_eq_num a
      exact_mod_cast this
    have : ((a.den + 1 : ℕ) : ℝ) ^ j * (a : ℝ) = (a : ℝ) + ((t * a.num : ℤ) : ℝ) := by
      rw [htR]; push_cast; rw [← ha]; ring
    rw [this, dnorm_add_int]
  have hpos : 0 < dnorm (a : ℝ) := dnorm_pos_of_not_int fun n hn => by
    rw [hn] at h0 h1
    have a1 : (0 : ℤ) < n := by exact_mod_cast h0
    have a2 : n < (1 : ℤ) := by exact_mod_cast h1
    omega
  have hden1 : 1 ≤ a.den := a.pos
  refine ⟨a.den + 1, by omega, fun j _ => by rw [hconst]; exact hpos, ?_⟩
  simp_rw [hconst]
  refine Summable.div_const ?_ _
  have hr : ‖(((a.den + 1 : ℕ) : ℝ))⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    refine inv_lt_one_of_one_lt₀ ?_
    exact_mod_cast (by omega : 1 < a.den + 1)
  simpa only [inv_pow] using summable_geometric_of_norm_lt_one hr

/-! ### Almost every capacity -/

/-- `{C ∈ (0,1) : ‖2^j (1-C)‖ < δ}` has measure at most `4 δ`. -/
theorem volume_small_le (j : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume {C : ℝ | C ∈ Set.Ioo (0 : ℝ) 1 ∧ dnorm ((2 : ℝ) ^ j * (1 - C)) < δ} ≤
      ENNReal.ofReal (4 * δ) := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hsub : {C : ℝ | C ∈ Set.Ioo (0 : ℝ) 1 ∧ dnorm ((2 : ℝ) ^ j * (1 - C)) < δ} ⊆
      ⋃ k ∈ Finset.range (2 ^ j + 1), Metric.ball (1 - (k : ℝ) / 2 ^ j) (δ / 2 ^ j) := by
    rintro C ⟨⟨hC0, hC1⟩, hC⟩
    set y := (2 : ℝ) ^ j * (1 - C) with hy
    have hy0 : 0 < y := mul_pos h2 (by linarith)
    have hy1 : y < 2 ^ j := by rw [hy]; nlinarith
    have hr0 : 0 ≤ round y := by
      rw [round_eq]; exact Int.floor_nonneg.2 (by linarith)
    have hr1 : round y ≤ 2 ^ j := by
      rw [round_eq]
      have : ⌊y + 1 / 2⌋ < (2 : ℤ) ^ j + 1 := Int.floor_lt.2 (by push_cast; linarith)
      omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hr0
    have hkR : ((round y : ℤ) : ℝ) = k := by rw [hk]; simp
    simp only [Set.mem_iUnion]
    refine ⟨k, Finset.mem_range.2 ?_, ?_⟩
    · have : (k : ℤ) ≤ 2 ^ j := by rw [← hk]; exact hr1
      have : k ≤ 2 ^ j := by exact_mod_cast this
      omega
    · rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ h2]
      have h3 : dnorm y = |y - k| := by rw [dnorm, hkR]
      rw [h3] at hC
      calc |C - (1 - (k : ℝ) / 2 ^ j)| * 2 ^ j = |(C - (1 - (k : ℝ) / 2 ^ j)) * 2 ^ j| := by
            rw [abs_mul, abs_of_pos h2]
        _ = |y - k| := by
            rw [← abs_neg]; congr 1; rw [hy]; field_simp; ring
        _ < δ := hC
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [Real.volume_ball]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  have h3 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h4 : ((2 : ℝ) ^ j + 1) * (2 * (δ / 2 ^ j)) = 2 * δ + 2 * δ / 2 ^ j := by field_simp
  have h5 : 2 * δ / 2 ^ j ≤ 2 * δ := div_le_self (by linarith) h3
  rw [h4]; linarith

/-- For almost every `C ∈ (0,1)`, `2` is a good radix for `1 - C`. -/
theorem ae_goodRadix_two :
    ∀ᵐ C : ℝ, C ∈ Set.Ioo (0 : ℝ) 1 → GoodRadix 2 (1 - C) := by
  have hBC : ∀ᵐ C : ℝ, ∀ᶠ j : ℕ in atTop,
      C ∉ {C : ℝ | C ∈ Set.Ioo (0 : ℝ) 1 ∧ dnorm ((2 : ℝ) ^ j * (1 - C)) < (3 / 4) ^ j} := by
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_
      (ENNReal.tsum_le_tsum fun j => volume_small_le j (by positivity : (0 : ℝ) ≤ (3 / 4) ^ j)))
    have hs : Summable fun j : ℕ => 4 * (3 / 4 : ℝ) ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have hirr : ∀ᵐ C : ℝ, C ∉ Set.range ((↑) : ℚ → ℝ) :=
    (Set.countable_range _).ae_notMem _
  filter_upwards [hBC, hirr] with C h1 h2 hC
  have hpos : ∀ j : ℕ, 0 < dnorm ((2 : ℝ) ^ j * (1 - C)) := by
    intro j
    refine dnorm_pos_of_not_int fun n hn => h2 ⟨1 - (n : ℚ) / 2 ^ j, ?_⟩
    have h3 : (2 : ℝ) ^ j ≠ 0 := by positivity
    push_cast
    rw [← hn]; field_simp; ring
  refine ⟨le_rfl, fun j _ => by simpa using hpos j, ?_⟩
  have hs : Summable fun j : ℕ => 4 / 3 * (2 / 3 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine hs.of_norm_bounded_eventually_nat ?_
  have h1' := (tendsto_add_atTop_nat 1).eventually h1
  filter_upwards [h1'] with j hj
  have h4 : (3 / 4 : ℝ) ^ (j + 1) ≤ dnorm ((2 : ℝ) ^ (j + 1) * (1 - C)) := by
    by_contra hc
    exact hj ⟨hC, not_le.1 hc⟩
  push_cast
  rw [Real.norm_of_nonneg (div_nonneg (by positivity) (dnorm_nonneg _))]
  calc ((2 : ℝ) ^ j)⁻¹ / dnorm ((2 : ℝ) ^ (j + 1) * (1 - C)) ≤ ((2 : ℝ) ^ j)⁻¹ / (3 / 4) ^ (j + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h4
    _ = 4 / 3 * (2 / 3) ^ j := by
        rw [pow_succ, div_pow, div_pow]
        have : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
        rw [this]; field_simp

/-! ### Part 1: the exponent -/

/-- **Irrational entropies.** `g_ℓ ≤ 1009 |F| ℓ^{-1+η}` for all large `ℓ`. -/
theorem gap_le_rpow (hKSU : KSUTheorem9) (hW : WeylPolynomial) (h0 : 0 < C) (h1 : C < 1)
    (hirr : Irrational (1 - C)) {F : Finset FiniteBMS} (hF : Family h0 h1 F) {D : KernelDecoders}
    (hD : AnyTies D) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ ℓ : ℕ in atTop, gap D C F ℓ ≤ 1009 * F.card * (ℓ : ℝ) ^ (-1 + η) := by
  obtain ⟨J, hJ⟩ := exists_nat_ge (1 / η)
  have hJη : 1 ≤ η * J := by rw [div_le_iff₀ hη0] at hJ; linarith
  obtain ⟨B₀, hB₀⟩ := exists_radix hW hirr J
  have hcard : (1 : ℝ) ≤ F.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hF.memS⟩
  have hη_top : Tendsto (fun ℓ : ℕ => (ℓ : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη0).comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun ℓ : ℕ => (ℓ : ℝ) ^ (1 - η)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hη_top.eventually_ge_atTop ((B₀ : ℝ) + 2), hsmall.eventually_ge_atTop 4,
    eventually_ge_atTop 4] with ℓ hℓ1 hℓ2 hℓ3
  have hℓR : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  set y := (ℓ : ℝ) ^ η with hy
  have hB₀' : (0 : ℝ) ≤ B₀ := Nat.cast_nonneg _
  have hBge : B₀ ≤ ⌊y⌋₊ := Nat.le_floor (by linarith)
  obtain ⟨b, hb1, hb2, hb3⟩ := hB₀ _ hBge
  have hyb : y ≤ b := by
    have h2 : (⌊y⌋₊ : ℝ) + 1 ≤ b := by exact_mod_cast hb1
    linarith [Nat.lt_floor_add_one y]
  have hby : (b : ℝ) ≤ 2 * y := by
    have h2 : (b : ℝ) ≤ 2 * (⌊y⌋₊ : ℝ) := by exact_mod_cast hb2
    linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ y)]
  have hb2R : (2 : ℝ) ≤ b := by linarith
  have hb2' : 2 ≤ b := by exact_mod_cast hb2R
  have hyℓ : y * 4 ≤ ℓ := by
    have : y * (ℓ : ℝ) ^ (1 - η) = ℓ := by
      rw [hy, ← Real.rpow_add hℓ0]; norm_num
    calc y * 4 ≤ y * (ℓ : ℝ) ^ (1 - η) := mul_le_mul_of_nonneg_left hℓ2 (by linarith)
      _ = ℓ := this
  have hbℓ : b + 2 ≤ ℓ := by
    have : (b : ℝ) + 2 ≤ ℓ := by linarith
    exact_mod_cast this
  have hg := gap_le hKSU h0 h1 hF hD hb2' hbℓ (J := J) fun j hj1 hj2 =>
    lt_of_lt_of_le (by norm_num) (hb3 j hj1 hj2)
  -- `b^{-J} ≤ 1/ℓ`
  have hpow : ((b : ℝ) ^ J)⁻¹ ≤ (ℓ : ℝ)⁻¹ := by
    refine inv_anti₀ hℓ0 ?_
    calc (ℓ : ℝ) = (ℓ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (ℓ : ℝ) ^ (η * J) := Real.rpow_le_rpow_of_exponent_le (by linarith) hJη
      _ = y ^ J := by rw [Real.rpow_mul hℓ0.le, Real.rpow_natCast]
      _ ≤ (b : ℝ) ^ J := pow_le_pow_left₀ (by linarith) hyb J
  have hsum : radixSum b (1 - C) J ≤ 8 := by
    unfold radixSum
    calc _ ≤ ∑ j ∈ Finset.range J, ((b : ℝ) ^ j)⁻¹ * 4 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h3 := hb3 (j + 1) (by omega) (Finset.mem_range.1 hj)
          rw [div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc _ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
            _ = 4 := by norm_num
      _ ≤ 8 := by rw [← Finset.sum_mul]; linarith [inv_pow_sum_le hb2' J]
  have hexp : (ℓ : ℝ) ^ (-1 + η) = y / ℓ := by
    rw [Real.rpow_add hℓ0, Real.rpow_neg_one, hy]; ring
  have hy1 : 1 ≤ y := by linarith
  rw [hexp]
  have h4 : 56 * (F.card : ℝ) * b / ℓ * (1 + radixSum b (1 - C) J) ≤ 1008 * F.card * (y / ℓ) := by
    have h5 : 56 * (F.card : ℝ) * b * (1 + radixSum b (1 - C) J) ≤ 1008 * F.card * y := by
      calc 56 * (F.card : ℝ) * b * (1 + radixSum b (1 - C) J) ≤ 56 * F.card * (2 * y) * 9 := by
            refine mul_le_mul ?_ (by linarith) (by linarith [radixSum_nonneg b (1 - C) J])
              (by positivity)
            exact mul_le_mul_of_nonneg_left hby (by positivity)
        _ = _ := by ring
    rw [div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h5 hℓ0.le
  have h6 : (ℓ : ℝ)⁻¹ ≤ F.card * (y / ℓ) := by
    rw [← mul_div_assoc, inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ hℓ0.le
    nlinarith
  linarith

/-- For every capacity and `η ∈ (0,1)`, `g_ℓ = O(ℓ^{-1+η})`. -/
theorem gap_isBigO (hKSU : KSUTheorem9) (hW : WeylPolynomial) (h0 : 0 < C) (h1 : C < 1)
    {F : Finset FiniteBMS} (hF : Family h0 h1 F) {D : KernelDecoders} (hD : AnyTies D)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ ℓ : ℕ in atTop, gap D C F ℓ ≤ K * (ℓ : ℝ) ^ (-1 + η) := by
  have hcard : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hF.memS⟩
  by_cases hirr : Irrational (1 - C)
  · exact ⟨1009 * F.card, by positivity, gap_le_rpow hKSU hW h0 h1 hirr hF hD hη0 hη1⟩
  · obtain ⟨a, ha⟩ := not_not.1 hirr
    obtain ⟨b, hb⟩ := goodRadix_rational (H := 1 - C) (by linarith) (by linarith) ⟨a, ha.symm⟩
    obtain ⟨c₂, hc, h⟩ := gap_le_of_goodRadix hKSU h0 h1 hF hD hb
    refine ⟨c₂, hc, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
    have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
    refine (h ℓ hℓ).trans ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hℓR (by linarith)) hc.le

/-- **Theorem 3(1).** `lim_ℓ log(1/g_ℓ(C)) / log ℓ = 1` for every `C ∈ (0,1)`,
for the pair `{S, E}` and for every finite family containing it. -/
theorem exponent_one (hKSU : KSUTheorem9) (hES : EfronStein) (hW : WeylPolynomial) (h0 : 0 < C)
    (h1 : C < 1) {F : Finset FiniteBMS} (hF : Family h0 h1 F) {D : KernelDecoders}
    (hD : StandardTies D) :
    Tendsto (fun ℓ : ℕ => Real.log (1 / gap D C F ℓ) / Real.log ℓ) atTop (𝓝 1) := by
  have hc := cC_pos (pOf_pos h0 h1) (pOf_lt h0 h1)
  set c := cC (pOf C)
  have hlog : Tendsto (fun ℓ : ℕ => Real.log ℓ) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv : ∀ a : ℝ, Tendsto (fun ℓ : ℕ => a / Real.log ℓ) atTop (𝓝 0) := fun a =>
    hlog.const_div_atTop a
  rw [Metric.tendsto_atTop']
  intro ε hε
  set η := min (ε / 2) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨K, hK, hup⟩ := gap_isBigO hKSU hW h0 h1 hF hD.any hη0 hη1
  have e1 := (hdiv (Real.log K)).eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
  have e2 := (hdiv (Real.log c)).eventually (lt_mem_nhds (by linarith : -ε < (0 : ℝ)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hup.and (e1.and (e2.and (eventually_ge_atTop 2))))
  refine ⟨N, fun ℓ hℓ => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hN ℓ hℓ.le
  have hℓR : (1 : ℝ) < ℓ := by exact_mod_cast (by omega : 1 < ℓ)
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hl : 0 < Real.log ℓ := Real.log_pos hℓR
  have hlow := gap_ge hES h0 h1 hF hD a4
  have hg : 0 < gap D C F ℓ := lt_of_lt_of_le (div_pos hc hℓ0) hlow
  have b1 : Real.log (gap D C F ℓ) ≤ Real.log K + (-1 + η) * Real.log ℓ := by
    have := Real.log_le_log hg a1
    rwa [Real.log_mul hK.ne' (by positivity), Real.log_rpow hℓ0] at this
  have b2 : Real.log c - Real.log ℓ ≤ Real.log (gap D C F ℓ) := by
    have := Real.log_le_log (div_pos hc hℓ0) hlow
    rwa [Real.log_div hc.ne' hℓ0.ne'] at this
  have hηε : η ≤ ε / 2 := min_le_left _ _
  rw [Real.dist_eq, one_div, Real.log_inv, abs_lt]
  rw [div_lt_iff₀ hl] at a2
  rw [lt_div_iff₀ hl] at a3
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hl]
    nlinarith [mul_le_mul_of_nonneg_right hηε hl.le]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hl]
    nlinarith

/-- **Theorem 3(2), rational capacities.** -/
theorem theta_rational (hKSU : KSUTheorem9) (hES : EfronStein) (h0 : 0 < C) (h1 : C < 1)
    (hC : ∃ a : ℚ, C = a) {F : Finset FiniteBMS} (hF : Family h0 h1 F) {D : KernelDecoders}
    (hD : StandardTies D) : ThetaInv (gap D C F) := by
  obtain ⟨a, ha⟩ := hC
  obtain ⟨b, hb⟩ := goodRadix_rational (H := 1 - C) (by linarith) (by linarith)
    ⟨1 - a, by rw [ha]; push_cast; ring⟩
  exact theta_of_goodRadix hKSU hES h0 h1 hF hD hb

/-- **Theorem 3(2), Lebesgue-almost every capacity.** -/
theorem theta_ae (hKSU : KSUTheorem9) (hES : EfronStein) {D : KernelDecoders}
    (hD : StandardTies D) :
    ∀ᵐ C : ℝ, ∀ (h0 : 0 < C) (h1 : C < 1) (F : Finset FiniteBMS), Family h0 h1 F →
      ThetaInv (gap D C F) := by
  filter_upwards [ae_goodRadix_two] with C h h0 h1 F hF
  exact theta_of_goodRadix hKSU hES h0 h1 hF hD (h ⟨h0, h1⟩)

end Exponent
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
