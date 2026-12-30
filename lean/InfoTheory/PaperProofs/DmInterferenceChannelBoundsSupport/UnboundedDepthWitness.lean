import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.UnboundedDepthConverse
import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.SuperpositionAchievability
import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.AlphabetEmbedding
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Hull

/-!
# Theorem 1, Part 2 (Degree-`n` Witness) and Corollary 1 (`cor:no-uniform-depth`)

Constructs the degree-`n` parity-like witness `(R₁, R₂) ∈ H_n(W^{(K)})` for every
`2 ≤ n ≤ K` satisfying `R₁ > 0`, `R₂ > 0`, `C - R₁ - R₂ > 0`, and
  `R₁ > (n / 4) (1 - 1 / (10 K)) (C - R₁ - R₂)`,
together with the sequential successive-cancellation condition `I(U; Y^n) < I(U; Z^n)`.
Combining with Part 1 (`thm_unbounded_depth_converse`) establishes Corollary 1:
  `H_n(W^{(K)}) ⊄ closure (convexHull ℝ (⋃ k ∈ Icc 1 (n - 1), H_k(W^{(K)})))`.
-/

open Set InfoTheory InfoTheory.Bridge InfoTheory.Problems.DmInterferenceChannelCapacity
open InfoTheory.Solutions.DmInterferenceChannelCapacitySupport
open scoped BigOperators

namespace InfoTheory.PaperProofs.DmInterferenceChannelBounds

private theorem probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

private theorem map_fst_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β × γ) :
    (P.map f).fst = P.map (fun a => (f a).1) := by
  classical
  apply probDist_ext; intro b
  simp only [ProbDist.fst, ProbDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : (f a).1 = b
  · rw [if_pos h]
    rw [Finset.sum_eq_single (f a).2]
    · simp [Prod.ext_iff, h]
    · intro c _ hc; rw [if_neg (fun heq => hc (Prod.mk.inj heq).2.symm)]
    · intro hc; exact (hc (Finset.mem_univ _)).elim
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun c _ => if_neg (fun heq => h (Prod.mk.inj heq).1)

private theorem map_snd_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β × γ) :
    (P.map f).snd = P.map (fun a => (f a).2) := by
  classical
  apply probDist_ext; intro c
  simp only [ProbDist.snd, ProbDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : (f a).2 = c
  · rw [if_pos h]
    rw [Finset.sum_eq_single (f a).1]
    · simp [Prod.ext_iff, h]
    · intro b _ hb; rw [if_neg (fun heq => hb (Prod.mk.inj heq).1.symm)]
    · intro hb; exact (hb (Finset.mem_univ _)).elim
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun b _ => if_neg (fun heq => h (Prod.mk.inj heq).2)

private theorem condMutualInfo_map_subsingleton {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Subsingleton γ] (Q : ProbDist (α × β)) (c : γ) :
    condMutualInfo (Q.map (fun p => (p.1, p.2, c))) = mutualInfo Q := by
  unfold condMutualInfo mutualInfo
  dsimp only
  have hH0 : shannonEntropy ((Q.map (fun p => (p.1, p.2, c))).map (fun t => t.2.2)) = 0 := by
    unfold shannonEntropy
    rw [Finset.sum_eq_single c]
    · have h1 : ((Q.map (fun p => (p.1, p.2, c))).map (fun t => t.2.2)).pmf c = 1 := by
        have hsum := ((Q.map (fun p => (p.1, p.2, c))).map (fun t => t.2.2)).sum_one
        rwa [Finset.sum_eq_single c (fun x _ hx => (hx (Subsingleton.elim x c)).elim)
          (fun h => (h (Finset.mem_univ c)).elim)] at hsum
      rw [h1]; unfold negPLogP log2; simp [Real.log_one]
    · intro x _ hx; exact (hx (Subsingleton.elim x c)).elim
    · intro h; exact (h (Finset.mem_univ c)).elim
  have hQ_id : Q.map id = Q := probDist_ext fun x => by
    simp only [ProbDist.map, id_eq]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact (h (Finset.mem_univ x)).elim
  have h1 : (Q.map (fun p => (p.1, p.2, c))).map (fun t => (t.1, t.2.2)) =
      Q.fst.map (fun a => (a, c)) := by
    rw [map_comp_eq]
    have hQ : Q.fst = Q.map Prod.fst := by
      have := map_fst_eq Q id
      rwa [hQ_id] at this
    rw [hQ, map_comp_eq]; rfl
  have h2 : (Q.map (fun p => (p.1, p.2, c))).map (fun t => (t.2.1, t.2.2)) =
      Q.snd.map (fun b => (b, c)) := by
    rw [map_comp_eq]
    have hQ : Q.snd = Q.map Prod.snd := by
      have := map_snd_eq Q id
      rwa [hQ_id] at this
    rw [hQ, map_comp_eq]; rfl
  rw [hH0, h1, h2,
    shannonEntropy_map_injective _ (fun a₁ a₂ h => (Prod.mk.inj h).1),
    shannonEntropy_map_injective _ (fun b₁ b₂ h => (Prod.mk.inj h).1),
    shannonEntropy_map_injective _ (fun p₁ p₂ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)]
  ring

private theorem mutualInfo_pair_eq_add_condMutualInfo {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (Q : ProbDist (α × β × γ)) :
    mutualInfo (Q.map (fun z => ((z.1, z.2.2), z.2.1))) =
    mutualInfo (Q.map (fun z => (z.2.2, z.2.1))) + condMutualInfo Q := by
  unfold mutualInfo condMutualInfo
  dsimp only
  rw [map_fst_eq, map_snd_eq, map_fst_eq, map_snd_eq]
  have hswap1 : Q.map (fun z => (z.2.2, z.2.1)) =
      (Q.map (fun z => (z.2.1, z.2.2))).map Prod.swap := by
    rw [map_comp_eq]; rfl
  have hH_sw1 : shannonEntropy (Q.map (fun z => (z.2.2, z.2.1))) =
      shannonEntropy (Q.map (fun z => (z.2.1, z.2.2))) := by
    rw [hswap1]
    exact shannonEntropy_map_injective _ Prod.swap_injective
  have hH_sw2 : shannonEntropy (Q.map (fun z => ((z.1, z.2.2), z.2.1))) = shannonEntropy Q :=
    shannonEntropy_map_injective _ (fun p₁ p₂ h => by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩
      exact Prod.ext h1a (Prod.ext h2 h1b))
  rw [hH_sw1, hH_sw2]
  ring

/-! ### 1. Complex embedding of `E = {1, -1, i, -i}` and product-moment identities -/

/-- Embedding `E ↪ ℂ` via `(false, true) ↦ 1`, `(false, false) ↦ -1`,
    `(true, true) ↦ i`, `(true, false) ↦ -i`. -/
def toComplexE : AxisSym → ℂ
  | (false, true) => 1
  | (false, false) => -1
  | (true, true) => Complex.I
  | (true, false) => -Complex.I

theorem toComplexE_re (s : AxisSym) : (toComplexE s).re = (vecE s).1 := by
  rcases s with ⟨a, b⟩; cases a <;> cases b <;> simp [toComplexE, vecE]

theorem toComplexE_im (s : AxisSym) : (toComplexE s).im = (vecE s).2 := by
  rcases s with ⟨a, b⟩; cases a <;> cases b <;> simp [toComplexE, vecE]

theorem sum_toComplexE : ∑ s : AxisSym, toComplexE s = 0 := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool, toComplexE]

theorem norm_toComplexE (s : AxisSym) : ‖toComplexE s‖ = 1 := by
  rcases s with ⟨a, b⟩; cases a <;> cases b <;> simp [toComplexE]

theorem toComplexE_mul_rot (φ : ℝ) (s : AxisSym) :
    let v := rot2 φ (vecE s)
    (⟨v.1, v.2⟩ : ℂ) = Complex.exp ((φ : ℂ) * Complex.I) * toComplexE s := by
  apply Complex.ext
  · simp [rot2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, toComplexE_re, toComplexE_im]; ring
  · simp [rot2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, toComplexE_re, toComplexE_im]; ring

/-- Single-site expectation `E_{s ~ u}[s * (1 + h · s)] = (1/2) (h₁ + i h₂)`. -/
theorem avg_toComplexE_one_add_dot (h : ℝ × ℝ) :
    (∑ s : AxisSym, ((1 / 4 : ℝ) : ℂ) * toComplexE s * ((1 + dot2 h (vecE s) : ℝ) : ℂ)) =
      (1 / 2 : ℂ) * (⟨h.1, h.2⟩ : ℂ) := by
  apply Complex.ext
  · simp [Fintype.sum_prod_type, Fintype.sum_bool, toComplexE, vecE, dot2]; ring
  · simp [Fintype.sum_prod_type, Fintype.sum_bool, toComplexE, vecE, dot2]; ring

/-- Multi-site expectation over `u^{⊗ n}` of `Re(∏ s_i) * ∏ (1 + h_i · s_i)`. -/
theorem avg_re_prod_mul_one_add_dot {n : ℕ} (h : Fin n → ℝ × ℝ) :
    (∑ s : Fin n → AxisSym, (1 / 4 : ℝ) ^ n * (∏ i : Fin n, toComplexE (s i)).re *
      ∏ i : Fin n, (1 + dot2 (h i) (vecE (s i)))) =
    ((1 / 2 : ℂ) ^ n * ∏ i : Fin n, (⟨(h i).1, (h i).2⟩ : ℂ)).re := by
  have hC :
      (∑ s : Fin n → AxisSym,
        ∏ i : Fin n, (((1 / 4 : ℝ) : ℂ) * toComplexE (s i) * ((1 + dot2 (h i) (vecE (s i)) : ℝ) : ℂ))) =
      (1 / 2 : ℂ) ^ n * ∏ i : Fin n, (⟨(h i).1, (h i).2⟩ : ℂ) := by
    rw [← Fintype.prod_sum (f := fun i a =>
      (((1 / 4 : ℝ) : ℂ) * toComplexE a * ((1 + dot2 (h i) (vecE a) : ℝ) : ℂ)))]
    simp_rw [avg_toComplexE_one_add_dot, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hre := congr_arg Complex.re hC
  rw [← hre, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hprod : (∏ i : Fin n, (((1 / 4 : ℝ) : ℂ) * toComplexE (s i) *
        ((1 + dot2 (h i) (vecE (s i)) : ℝ) : ℂ))) =
      (((1 / 4 : ℝ) ^ n * ∏ i : Fin n, (1 + dot2 (h i) (vecE (s i))) : ℝ) : ℂ) *
        (∏ i : Fin n, toComplexE (s i)) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  rw [hprod, Complex.re_ofReal_mul]
  ring

/-- Second moments of `Re(∏ y_i)` and `Im(∏ y_i)` under `u^{⊗ n}` for `n ≥ 1`. -/
theorem avg_prod_re_im_moments {n : ℕ} (hn : 1 ≤ n) :
    (∑ y : Fin n → AxisSym, (1 / 4 : ℝ) ^ n * (∏ i : Fin n, toComplexE (y i)).re ^ 2 = 1 / 2) ∧
    (∑ y : Fin n → AxisSym, (1 / 4 : ℝ) ^ n * (∏ i : Fin n, toComplexE (y i)).im ^ 2 = 1 / 2) ∧
    (∑ y : Fin n → AxisSym, (1 / 4 : ℝ) ^ n *
      ((∏ i : Fin n, toComplexE (y i)).re * (∏ i : Fin n, toComplexE (y i)).im) = 0) := by
  -- Use z^2 average: ∑ y, (1/4)^n * (∏ y_i)^2 = (∑ s, (1/4) * s^2)^n = 0^n = 0!
  -- And |∏ y_i|^2 = 1, so Re^2 + Im^2 = 1, Re^2 - Im^2 = Re(z^2) averages to 0, 2 Re Im = Im(z^2) averages to 0!
  have hsq_single : ∑ s : AxisSym, ((1 / 4 : ℝ) : ℂ) * toComplexE s ^ 2 = 0 := by
    simp [Fintype.sum_prod_type, Fintype.sum_bool, toComplexE]
  have hsq_all : ∑ y : Fin n → AxisSym, (((1 / 4 : ℝ) ^ n : ℝ) : ℂ) * (∏ i : Fin n, toComplexE (y i)) ^ 2 = 0 := by
    have h1 : ∀ y : Fin n → AxisSym,
        (((1 / 4 : ℝ) ^ n : ℝ) : ℂ) * (∏ i : Fin n, toComplexE (y i)) ^ 2 =
        ∏ i : Fin n, (((1 / 4 : ℝ) : ℂ) * toComplexE (y i) ^ 2) := fun y => by
      simp only [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      push_cast; rfl
    simp_rw [h1]
    rw [← Fintype.prod_sum (f := fun _ a => ((1 / 4 : ℝ) : ℂ) * toComplexE a ^ 2)]
    simp_rw [hsq_single]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_pow (by omega)]
  have hre_sq : ∑ y : Fin n → AxisSym, (1 / 4 : ℝ) ^ n *
      ((∏ i : Fin n, toComplexE (y i)).re ^ 2 - (∏ i : Fin n, toComplexE (y i)).im ^ 2) = 0 := by
    have h := congr_arg Complex.re hsq_all
    rw [Complex.re_sum, Complex.zero_re] at h
    rw [← h]
    refine Finset.sum_congr rfl fun y _ => ?_
    conv_rhs => rw [Complex.re_ofReal_mul, sq, Complex.mul_re]
    ring
  have him_sq : ∑ y : Fin n → AxisSym, (1 / 4 : ℝ) ^ n *
      (2 * ((∏ i : Fin n, toComplexE (y i)).re * (∏ i : Fin n, toComplexE (y i)).im)) = 0 := by
    have h := congr_arg Complex.im hsq_all
    rw [Complex.im_sum, Complex.zero_im] at h
    rw [← h]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.im_ofReal_mul, sq, Complex.mul_im]
    ring
  have hnorm_sum : ∑ y : Fin n → AxisSym, (1 / 4 : ℝ) ^ n *
      ((∏ i : Fin n, toComplexE (y i)).re ^ 2 + (∏ i : Fin n, toComplexE (y i)).im ^ 2) = 1 := by
    have hnorm1 : ∀ y : Fin n → AxisSym,
        (∏ i : Fin n, toComplexE (y i)).re ^ 2 + (∏ i : Fin n, toComplexE (y i)).im ^ 2 = 1 := fun y => by
      have h1 : ‖∏ i : Fin n, toComplexE (y i)‖ = 1 := by
        rw [norm_prod]; exact Finset.prod_eq_one fun i _ => norm_toComplexE (y i)
      have h2 := Complex.sq_norm (∏ i : Fin n, toComplexE (y i))
      rw [h1, one_pow, Complex.normSq_apply] at h2
      linarith
    simp_rw [hnorm1, mul_one]
    have hcard : Fintype.card (Fin n → AxisSym) = 4 ^ n := by
      rw [Fintype.card_fun, Fintype.card_fin]
      have : Fintype.card AxisSym = 4 := by decide
      rw [this]
    simp [Finset.sum_const, Finset.card_univ, hcard]
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hre_sq
  simp_rw [mul_add, Finset.sum_add_distrib] at hnorm_sum
  have h3 : ∑ y : Fin n → AxisSym, (1 / 4 : ℝ) ^ n *
      ((∏ i : Fin n, toComplexE (y i)).re * (∏ i : Fin n, toComplexE (y i)).im) = 0 := by
    have h2 : 2 * ∑ y : Fin n → AxisSym, (1 / 4 : ℝ) ^ n *
        ((∏ i : Fin n, toComplexE (y i)).re * (∏ i : Fin n, toComplexE (y i)).im) = 0 := by
      rw [Finset.mul_sum, ← him_sq]
      refine Finset.sum_congr rfl fun y _ => by ring
    linarith
  exact ⟨by linarith, by linarith, h3⟩

/-! ### 2. Convexity of `g(x) - x²/2` on `(-1, 1)` -/

theorem symmetricLogTerm_midpoint_gap {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    (x - y) ^ 2 / 8 ≤
      (symmetricLogTerm x + symmetricLogTerm y) / 2 - symmetricLogTerm ((x + y) / 2) := by
  -- Show f(t) = symmetricLogTerm t - t²/2 is convex on (-1, 1) since f''(t) = 1/(1-t²) - 1 ≥ 0.
  let f : ℝ → ℝ := fun t => symmetricLogTerm t - t ^ 2 / 2
  let f' : ℝ → ℝ := fun t => (Real.log (1 + t) - Real.log (1 - t)) / 2 - t
  have hf_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    have ha : 1 + t ≠ 0 := by linarith [ht.1]
    have hb : 1 - t ≠ 0 := by linarith [ht.2]
    have hp : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have hm : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := (hasDerivAt_id t).const_sub 1
    have hg : HasDerivAt symmetricLogTerm ((Real.log (1 + t) - Real.log (1 - t)) / 2) t := by
      convert ((hp.mul (hp.log ha)).add (hm.mul (hm.log hb))).div_const 2 using 1
      · funext u; simp [symmetricLogTerm, Pi.add_apply, Pi.mul_apply, div_eq_mul_inv]
      · field_simp [ha, hb]; ring
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
      convert ((hasDerivAt_id t).pow 2).div_const 2 using 1
      · funext u; rfl
      · simp
    exact hg.sub hsq
  have hf'_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f' (1 / (1 - t ^ 2) - 1) t := by
    intro t ht
    have ha : 1 + t ≠ 0 := by linarith [ht.1]
    have hb : 1 - t ≠ 0 := by linarith [ht.2]
    have hp : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have hm : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := (hasDerivAt_id t).const_sub 1
    have hsq : 1 - t ^ 2 ≠ 0 := by
      rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring]; exact mul_ne_zero ha hb
    have hlog : HasDerivAt (fun u : ℝ => (Real.log (1 + u) - Real.log (1 - u)) / 2) (1 / (1 - t ^ 2)) t := by
      convert ((hp.log ha).sub (hm.log hb)).div_const 2 using 1
      field_simp [ha, hb, hsq]; ring
    exact hlog.sub (hasDerivAt_id t)
  have hf'_mono : MonotoneOn f' (Ioo (-1 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo (-1) 1)
      (fun t ht => (hf'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hf'_deriv t ht').deriv]
        have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
        rw [sub_nonneg, le_div_iff₀ hpos]
        nlinarith [sq_nonneg t])
  -- From hf'_mono, prove f ((x + y)/2) ≤ (f x + f y)/2 directly via monotonicity of t ↦ f t - f' m * t.
  have hf_mid : f ((x + y) / 2) ≤ (f x + f y) / 2 := by
    let m := (x + y) / 2
    have hxI : x ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hx
    have hyI : y ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hy
    have hmI : m ∈ Ioo (-1 : ℝ) 1 := ⟨by dsimp [m]; linarith [hxI.1, hyI.1], by dsimp [m]; linarith [hxI.2, hyI.2]⟩
    have htang (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) : f m + f' m * (u - m) ≤ f u := by
      let g : ℝ → ℝ := fun t => f t - f' m * t
      have hg_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (f' t - f' m) t := fun t ht =>
        (hf_deriv t ht).sub ((hasDerivAt_id t).const_mul (f' m) |> fun h => by simpa using h)
      rcases le_total m u with hmu | hum
      · have hsub : Icc m u ⊆ Ioo (-1 : ℝ) 1 := fun t ht =>
          ⟨lt_of_lt_of_le hmI.1 ht.1, lt_of_le_of_lt ht.2 hu.2⟩
        have hmono : MonotoneOn g (Icc m u) :=
          monotoneOn_of_deriv_nonneg (convex_Icc m u)
            (fun t ht => (hg_deriv t (hsub ht)).continuousAt.continuousWithinAt)
            (fun t ht => (hg_deriv t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [(hg_deriv t (hsub (interior_subset ht))).deriv]
              have := hf'_mono hmI (hsub (interior_subset ht)) (interior_subset ht).1
              linarith)
        have := hmono ⟨le_rfl, hmu⟩ ⟨hmu, le_rfl⟩ hmu
        dsimp only [g] at this; linarith
      · have hsub : Icc u m ⊆ Ioo (-1 : ℝ) 1 := fun t ht =>
          ⟨lt_of_lt_of_le hu.1 ht.1, lt_of_le_of_lt ht.2 hmI.2⟩
        have hanti : AntitoneOn g (Icc u m) :=
          antitoneOn_of_deriv_nonpos (convex_Icc u m)
            (fun t ht => (hg_deriv t (hsub ht)).continuousAt.continuousWithinAt)
            (fun t ht => (hg_deriv t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [(hg_deriv t (hsub (interior_subset ht))).deriv]
              have := hf'_mono (hsub (interior_subset ht)) hmI (interior_subset ht).2
              linarith)
        have := hanti ⟨le_rfl, hum⟩ ⟨hum, le_rfl⟩ hum
        dsimp only [g] at this; linarith
    have hx_t := htang x hxI
    have hy_t := htang y hyI
    dsimp only [m] at hx_t hy_t ⊢
    linarith
  dsimp only [f] at hf_mid
  linarith [show (x - y) ^ 2 / 8 = (x ^ 2 / 2 + y ^ 2 / 2) / 2 - ((x + y) / 2) ^ 2 / 2 by ring]

/-! ### 3. The degree-`n` parity-like witness distribution `P_σ` -/

/-- Sign `+1` for `true`, `-1` for `false`. -/
def signBool (σ : Bool) : ℝ := if σ then 1 else -1

/-- Degree-`n` parity-like prior `P_σ(s^n) = 4^{-n} (1 + (σ/2) Re ∏ s_i)`. -/
noncomputable def witnessP {n : ℕ} (hn : 1 ≤ n) (σ : Bool) : ProbDist (Fin n → AxisSym) where
  pmf := fun s => (1 / 4 : ℝ) ^ n * (1 + (signBool σ / 2) * (∏ i : Fin n, toComplexE (s i)).re)
  nonneg := fun s => by
    have hnorm : ‖∏ i : Fin n, toComplexE (s i)‖ = 1 := by
      rw [norm_prod]; exact Finset.prod_eq_one fun i _ => norm_toComplexE (s i)
    have hre : |(∏ i : Fin n, toComplexE (s i)).re| ≤ 1 := by
      calc |(∏ i : Fin n, toComplexE (s i)).re| ≤ ‖∏ i : Fin n, toComplexE (s i)‖ := Complex.abs_re_le_norm _
        _ = 1 := hnorm
    have hsign : |signBool σ| = 1 := by cases σ <;> norm_num [signBool]
    have hterm : |(signBool σ / 2) * (∏ i : Fin n, toComplexE (s i)).re| ≤ 1 / 2 := by
      rw [abs_mul, abs_div, hsign, abs_of_pos two_pos]
      linarith
    have h1 : 0 ≤ 1 + (signBool σ / 2) * (∏ i : Fin n, toComplexE (s i)).re := by
      linarith [(abs_le.mp hterm).1]
    exact mul_nonneg (by positivity) h1
  sum_one := by
    have hsum_re : ∑ s : Fin n → AxisSym, (∏ i : Fin n, toComplexE (s i)).re = 0 := by
      have hC : ∑ s : Fin n → AxisSym, ∏ i : Fin n, toComplexE (s i) = 0 := by
        rw [← Fintype.prod_sum]
        simp_rw [sum_toComplexE]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_pow (by omega)]
      have := congr_arg Complex.re hC
      rwa [Complex.re_sum, Complex.zero_re] at this
    simp_rw [mul_add, Finset.sum_add_distrib, mul_one, ← mul_assoc, ← Finset.mul_sum, hsum_re, mul_zero, add_zero]
    have hcard : Fintype.card (Fin n → AxisSym) = 4 ^ n := by
      rw [Fintype.card_fun, Fintype.card_fin]
      have : Fintype.card AxisSym = 4 := by decide
      rw [this]
    simp [Finset.sum_const, Finset.card_univ, hcard]

/-- Output perturbation `Δ_B(z^n)` for `B^{⊗ n}` under `P_σ`. -/
noncomputable def deltaB (K n : ℕ) (z : Fin n → Option AxisSym) : ℝ :=
  if h : ∀ i : Fin n, (z i).isSome then
    ((paramD K) ^ n / 2) * (∏ i : Fin n, toComplexE ((z i).get (h i))).re
  else 0

/-- Output perturbation `Δ_{t^n}(y^n)` for `A_{b^n}` (`b : Bool`) under `P_σ`. -/
noncomputable def deltaA (K n : ℕ) (b : Bool) (y : Fin n → AxisSym) : ℝ :=
  (1 / 2 ^ (n + 1)) * (paramD K * paramRho K) ^ n *
    (Complex.exp (-((rotAngle K b * (n : ℝ) : ℝ) : ℂ) * Complex.I) *
      ∏ i : Fin n, toComplexE (y i)).re

theorem pushBPow_witnessP_pmf {K n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (σ : Bool)
    (z : Fin n → Option AxisSym) :
    (pushBPow K hK n (witnessP hn σ)).pmf z =
      (refVPow n).pmf z * (1 + signBool σ * deltaB K n z) := by
  simp only [pushBPow, DMC.joint, ProbDist.snd, channelBPow, refVPow]
  have hB_factor (s : Fin n → AxisSym) :
      ∏ i : Fin n, (channelB K hK (s i)).pmf (z i) =
      (∏ i : Fin n, refV.pmf (z i)) *
        ∏ i : Fin n, (1 + dot2 (match z i with | none => (0, 0) | some w => (2 * paramD K * (vecE w).1, 2 * paramD K * (vecE w).2)) (vecE (s i))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hz : z i with
    | none => simp [channelB_pmf_none, refV_pmf_none, dot2]
    | some w => simp [channelB_pmf_some, refV_pmf_some, dot2]; ring
  simp_rw [hB_factor]
  have hfactor :
      (∑ s : Fin n → AxisSym, (witnessP hn σ).pmf s *
        ((∏ i, refV.pmf (z i)) *
          ∏ i, (1 + dot2 (match z i with | none => (0, 0) | some w => (2 * paramD K * (vecE w).1, 2 * paramD K * (vecE w).2)) (vecE (s i))))) =
      (∏ i, refV.pmf (z i)) *
        (∑ s : Fin n → AxisSym, (witnessP hn σ).pmf s *
          ∏ i, (1 + dot2 (match z i with | none => (0, 0) | some w => (2 * paramD K * (vecE w).1, 2 * paramD K * (vecE w).2)) (vecE (s i)))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  rw [hfactor]
  congr 1
  -- Split witnessP = (1/4)^n + (signBool σ / 2) * (1/4)^n * Re(∏ s_i).
  let hvec : Fin n → ℝ × ℝ := fun i =>
    match z i with | none => (0, 0) | some w => (2 * paramD K * (vecE w).1, 2 * paramD K * (vecE w).2)
  have h1 : ∑ s : Fin n → AxisSym, (1 / 4 : ℝ) ^ n * ∏ i : Fin n, (1 + dot2 (hvec i) (vecE (s i))) = 1 := by
    have hprod : ∀ s : Fin n → AxisSym,
        (1 / 4 : ℝ) ^ n * ∏ i : Fin n, (1 + dot2 (hvec i) (vecE (s i))) =
        ∏ i : Fin n, ((1 / 4 : ℝ) * (1 + dot2 (hvec i) (vecE (s i)))) := fun s => by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (f := fun i a => (1 / 4 : ℝ) * (1 + dot2 (hvec i) (vecE a)))]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [Fintype.sum_prod_type, Fintype.sum_bool, vecE, dot2]; ring
  have h2 := avg_re_prod_mul_one_add_dot hvec
  have hsplit :
      (∑ s : Fin n → AxisSym, (witnessP hn σ).pmf s * ∏ i : Fin n, (1 + dot2 (hvec i) (vecE (s i)))) =
      (∑ s : Fin n → AxisSym, (1 / 4 : ℝ) ^ n * ∏ i : Fin n, (1 + dot2 (hvec i) (vecE (s i)))) +
      (signBool σ / 2) * (∑ s : Fin n → AxisSym, (1 / 4 : ℝ) ^ n *
        (∏ i : Fin n, toComplexE (s i)).re * ∏ i : Fin n, (1 + dot2 (hvec i) (vecE (s i)))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => by dsimp [witnessP]; ring
  change (∑ s : Fin n → AxisSym, (witnessP hn σ).pmf s * ∏ i : Fin n, (1 + dot2 (hvec i) (vecE (s i)))) = _
  rw [hsplit, h1, h2]
  congr 1
  unfold deltaB
  by_cases hall : ∀ i : Fin n, (z i).isSome
  · rw [dite_eq_left hall]
    have hprodC : (1 / 2 : ℂ) ^ n * ∏ i : Fin n, (⟨(hvec i).1, (hvec i).2⟩ : ℂ) =
        (((paramD K) ^ n : ℝ) : ℂ) * ∏ i : Fin n, toComplexE ((z i).get (hall i)) := by
      have hterm (i : Fin n) : (⟨(hvec i).1, (hvec i).2⟩ : ℂ) =
          ((2 * paramD K : ℝ) : ℂ) * toComplexE ((z i).get (hall i)) := by
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hall i)
        simp only [hvec, hw, Option.get_some]
        apply Complex.ext <;> simp [toComplexE_re, toComplexE_im]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← mul_assoc, ← mul_pow]
      congr 1
      have : (1 / 2 : ℂ) * ((2 * paramD K : ℝ) : ℂ) = ((paramD K : ℝ) : ℂ) := by
        push_cast; ring
      rw [this]; push_cast; rfl
    rw [hprodC, Complex.re_ofReal_mul]
    ring
  · rw [dite_eq_right hall, mul_zero]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hzero : ∏ i : Fin n, (⟨(hvec i).1, (hvec i).2⟩ : ℂ) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      cases hz : z i₀ with
      | none => simp [hvec, hz]; exact Complex.ext rfl rfl
      | some w => simp [hz] at hi₀
    rw [hzero, mul_zero, Complex.zero_re, mul_zero]

theorem pushAPow_witnessP_pmf {K n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) (b σ : Bool)
    (y : Fin n → AxisSym) :
    (pushAPow K hK n (fun _ => b) (witnessP hn σ)).pmf y =
      (unifEPow n).pmf y * (1 + signBool σ * deltaA K n b y) := by
  simp only [pushAPow, DMC.joint, ProbDist.snd, channelAPow, unifEPow]
  let hvec : Fin n → ℝ × ℝ := fun i =>
    let r := rot2 (-rotAngle K b) (vecE (y i))
    (paramD K * paramRho K * r.1, paramD K * paramRho K * r.2)
  have hA_factor (s : Fin n → AxisSym) :
      ∏ i : Fin n, (channelA K hK b (s i)).pmf (y i) =
      (∏ i : Fin n, unifE.pmf (y i)) *
        ∏ i : Fin n, (1 + dot2 (hvec i) (vecE (s i))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [channelA_pmf, unifE_pmf, dot2_rot2_adj]
    simp only [hvec, dot2]; ring
  simp_rw [hA_factor]
  have hfactor :
      (∑ s : Fin n → AxisSym, (witnessP hn σ).pmf s *
        ((∏ i, unifE.pmf (y i)) * ∏ i, (1 + dot2 (hvec i) (vecE (s i))))) =
      (∏ i, unifE.pmf (y i)) *
        (∑ s : Fin n → AxisSym, (witnessP hn σ).pmf s * ∏ i, (1 + dot2 (hvec i) (vecE (s i)))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  rw [hfactor]
  congr 1
  have h1 : ∑ s : Fin n → AxisSym, (1 / 4 : ℝ) ^ n * ∏ i : Fin n, (1 + dot2 (hvec i) (vecE (s i))) = 1 := by
    have hprod : ∀ s : Fin n → AxisSym,
        (1 / 4 : ℝ) ^ n * ∏ i : Fin n, (1 + dot2 (hvec i) (vecE (s i))) =
        ∏ i : Fin n, ((1 / 4 : ℝ) * (1 + dot2 (hvec i) (vecE (s i)))) := fun s => by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (f := fun i a => (1 / 4 : ℝ) * (1 + dot2 (hvec i) (vecE a)))]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [Fintype.sum_prod_type, Fintype.sum_bool, vecE, dot2]; ring
  have h2 := avg_re_prod_mul_one_add_dot hvec
  have hsplit :
      (∑ s : Fin n → AxisSym, (witnessP hn σ).pmf s * ∏ i : Fin n, (1 + dot2 (hvec i) (vecE (s i)))) =
      (∑ s : Fin n → AxisSym, (1 / 4 : ℝ) ^ n * ∏ i : Fin n, (1 + dot2 (hvec i) (vecE (s i)))) +
      (signBool σ / 2) * (∑ s : Fin n → AxisSym, (1 / 4 : ℝ) ^ n *
        (∏ i : Fin n, toComplexE (s i)).re * ∏ i : Fin n, (1 + dot2 (hvec i) (vecE (s i)))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => by dsimp [witnessP]; ring
  rw [hsplit, h1, h2]
  congr 1
  unfold deltaA
  have hprodC : (1 / 2 : ℂ) ^ n * ∏ i : Fin n, (⟨(hvec i).1, (hvec i).2⟩ : ℂ) =
      (((1 / 2 : ℝ) ^ n * (paramD K * paramRho K) ^ n : ℝ) : ℂ) *
        (Complex.exp (-((rotAngle K b * (n : ℝ) : ℝ) : ℂ) * Complex.I) *
          ∏ i : Fin n, toComplexE (y i)) := by
    have hterm (i : Fin n) : (⟨(hvec i).1, (hvec i).2⟩ : ℂ) =
        ((paramD K * paramRho K : ℝ) : ℂ) *
          (Complex.exp ((-rotAngle K b : ℂ) * Complex.I) * toComplexE (y i)) := by
      have hrot := toComplexE_mul_rot (-rotAngle K b) (y i)
      dsimp only at hrot
      have hcast : (((-rotAngle K b : ℝ) : ℂ)) = (-rotAngle K b : ℂ) := by push_cast; rfl
      rw [hcast] at hrot
      rw [← hrot]
      apply Complex.ext <;> simp [hvec]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hexp : (Complex.exp ((-rotAngle K b : ℂ) * Complex.I)) ^ n =
        Complex.exp (-((rotAngle K b * (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hexp]
    push_cast; ring
  rw [hprodC, Complex.re_ofReal_mul]
  rw [one_div_pow, pow_succ]
  field_simp

/-! ### 4. Second moments and bounds for `Δ_B` and `Δ_{t^n}` -/

theorem deltaB_abs_le {K n : ℕ} (hK : 2 ≤ K) (z : Fin n → Option AxisSym) :
    |deltaB K n z| ≤ (paramD K) ^ n / 2 := by
  unfold deltaB
  split_ifs with h
  · have hnorm : ‖∏ i : Fin n, toComplexE ((z i).get (h i))‖ = 1 := by
      rw [norm_prod]; exact Finset.prod_eq_one fun i _ => norm_toComplexE _
    have hre : |(∏ i : Fin n, toComplexE ((z i).get (h i))).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans hnorm.le
    rw [abs_mul, abs_of_pos (div_pos (pow_pos (paramD_pos hK) n) two_pos)]
    nlinarith [pow_pos (paramD_pos hK) n]
  · rw [abs_zero]; exact div_nonneg (pow_nonneg (paramD_pos hK).le n) (by norm_num)

theorem deltaA_abs_le {K n : ℕ} (hK : 2 ≤ K) (b : Bool) (y : Fin n → AxisSym) :
    |deltaA K n b y| ≤ (paramD K * paramRho K) ^ n / 2 := by
  unfold deltaA
  have hnorm1 : ‖Complex.exp (-((rotAngle K b * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    have : -((rotAngle K b * (n : ℝ) : ℝ) : ℂ) * Complex.I =
        ((-(rotAngle K b * (n : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hnorm2 : ‖∏ i : Fin n, toComplexE (y i)‖ = 1 := by
    rw [norm_prod]; exact Finset.prod_eq_one fun i _ => norm_toComplexE _
  have hre : |(Complex.exp (-((rotAngle K b * (n : ℝ) : ℝ) : ℂ) * Complex.I) *
      ∏ i : Fin n, toComplexE (y i)).re| ≤ 1 := by
    calc _ ≤ ‖Complex.exp (-((rotAngle K b * (n : ℝ) : ℝ) : ℂ) * Complex.I) *
            ∏ i : Fin n, toComplexE (y i)‖ := Complex.abs_re_le_norm _
      _ = 1 := by rw [norm_mul, hnorm1, hnorm2, mul_one]
  have hpos : 0 < (1 / 2 ^ (n + 1) : ℝ) * (paramD K * paramRho K) ^ n :=
    mul_pos (by positivity) (pow_pos (mul_pos (paramD_pos hK) (paramRho_pos hK)) n)
  rw [abs_mul, abs_of_pos hpos]
  have h2pow : (1 / 2 ^ (n + 1) : ℝ) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le two_pos
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) := by
      exact pow_le_pow_right₀ (by norm_num) (Nat.succ_pos n)
    simpa using this
  have hmul : (1 / 2 ^ (n + 1) : ℝ) * (paramD K * paramRho K) ^ n ≤
      (paramD K * paramRho K) ^ n / 2 := by
    nlinarith [pow_pos (mul_pos (paramD_pos hK) (paramRho_pos hK)) n]
  nlinarith

theorem deltaB_sq_avg {K n : ℕ} (hn : 1 ≤ n) :
    ∑ z : Fin n → Option AxisSym, (refVPow n).pmf z * (deltaB K n z) ^ 2 =
      (paramD K) ^ (2 * n) / (8 * 4 ^ n) := by
  -- Only z with ∀ i, (z i).isSome contribute; bijection with Fin n → AxisSym.
  have hsum :
      ∑ z : Fin n → Option AxisSym, (refVPow n).pmf z * (deltaB K n z) ^ 2 =
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → Option AxisSym => ∀ i, (z i).isSome),
        (refVPow n).pmf z * (deltaB K n z) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro z _ hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp [deltaB, hz]
  rw [hsum]
  have hbij :
      (∑ z ∈ Finset.univ.filter (fun z : Fin n → Option AxisSym => ∀ i, (z i).isSome),
        (refVPow n).pmf z * (deltaB K n z) ^ 2) =
      ∑ y : Fin n → AxisSym, (1 / 16 : ℝ) ^ n *
        (((paramD K) ^ n / 2) * (∏ i : Fin n, toComplexE (y i)).re) ^ 2 := by
    refine Finset.sum_bij (fun z hz => fun i => (z i).get ((Finset.mem_filter.mp hz).2 i))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro z₁ hz₁ z₂ hz₂ heq
      funext i
      have h1 := (Finset.mem_filter.mp hz₁).2 i
      have h2 := (Finset.mem_filter.mp hz₂).2 i
      have hi := congr_fun heq i
      cases h1' : z₁ i with
      | none => simp [h1'] at h1
      | some w₁ =>
        cases h2' : z₂ i with
        | none => simp [h2'] at h2
        | some w₂ => simp [h1', h2'] at hi; rw [hi]
    · intro y _
      refine ⟨fun i => some (y i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩
    · intro z hz
      have hall := (Finset.mem_filter.mp hz).2
      have href : (refVPow n).pmf z = (1 / 16 : ℝ) ^ n := by
        simp only [refVPow]
        have hsite (i : Fin n) : refV.pmf (z i) = 1 / 16 := by
          cases h : z i with
          | none => have := hall i; simp [h] at this
          | some w => exact refV_pmf_some w
        simp_rw [hsite, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [href]
      simp [deltaB, hall]
  rw [hbij]
  have hmom := (avg_prod_re_im_moments hn).1
  have h16 : (1 / 16 : ℝ) ^ n = (1 / 4 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  calc ∑ y : Fin n → AxisSym, (1 / 16 : ℝ) ^ n *
          (((paramD K) ^ n / 2) * (∏ i : Fin n, toComplexE (y i)).re) ^ 2
      = ((1 / 4 : ℝ) ^ n * ((paramD K) ^ n / 2) ^ 2) *
          ∑ y : Fin n → AxisSym, (1 / 4 : ℝ) ^ n * (∏ i : Fin n, toComplexE (y i)).re ^ 2 := by
        rw [Finset.mul_sum, h16]
        refine Finset.sum_congr rfl fun y _ => by ring
    _ = ((1 / 4 : ℝ) ^ n * ((paramD K) ^ n / 2) ^ 2) * (1 / 2) := by rw [hmom]
    _ = (paramD K) ^ (2 * n) / (8 * 4 ^ n) := by
        have hd : ((paramD K) ^ n) ^ 2 = (paramD K) ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]
        rw [one_div_pow, div_pow, hd]
        field_simp; ring

private theorem two_pow_succ_sq (n : ℕ) : ((2 : ℝ) ^ (n + 1)) ^ 2 = 4 * 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    calc ((2 : ℝ) ^ (m + 2)) ^ 2 = ((2 : ℝ) ^ (m + 1) * 2) ^ 2 := by rw [pow_succ (2 : ℝ) (m + 1)]
      _ = ((2 : ℝ) ^ (m + 1)) ^ 2 * 4 := by ring
      _ = (4 * 4 ^ m) * 4 := by rw [ih]
      _ = 4 * 4 ^ (m + 1) := by rw [pow_succ]; ring

theorem deltaA_sq_avg {K n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    ∑ y : Fin n → AxisSym, (unifEPow n).pmf y * (deltaA K n b y) ^ 2 =
      (paramD K) ^ (2 * n) / (8 * 4 ^ n) * (paramRho K) ^ (2 * n) := by
  have hunif : ∀ y : Fin n → AxisSym, (unifEPow n).pmf y = (1 / 4 : ℝ) ^ n := fun y => by
    simp [unifEPow, unifE_pmf]
  simp_rw [hunif]
  let φ := rotAngle K b * (n : ℝ)
  have hre_exp (y : Fin n → AxisSym) :
      (Complex.exp (-(φ : ℂ) * Complex.I) * ∏ i : Fin n, toComplexE (y i)).re =
        Real.cos φ * (∏ i : Fin n, toComplexE (y i)).re +
        Real.sin φ * (∏ i : Fin n, toComplexE (y i)).im := by
    have : -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I]
    simp [Complex.mul_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  have ⟨h1, h2, h3⟩ := avg_prod_re_im_moments hn
  have hinner :
      ∑ y : Fin n → AxisSym, (1 / 4 : ℝ) ^ n *
        (Complex.exp (-(φ : ℂ) * Complex.I) * ∏ i : Fin n, toComplexE (y i)).re ^ 2 = 1 / 2 := by
    simp_rw [hre_exp]
    have hexp : ∀ y : Fin n → AxisSym,
        (1 / 4 : ℝ) ^ n * (Real.cos φ * (∏ i, toComplexE (y i)).re +
          Real.sin φ * (∏ i, toComplexE (y i)).im) ^ 2 =
        Real.cos φ ^ 2 * ((1 / 4 : ℝ) ^ n * (∏ i, toComplexE (y i)).re ^ 2) +
        Real.sin φ ^ 2 * ((1 / 4 : ℝ) ^ n * (∏ i, toComplexE (y i)).im ^ 2) +
        (2 * Real.cos φ * Real.sin φ) *
          ((1 / 4 : ℝ) ^ n * ((∏ i, toComplexE (y i)).re * (∏ i, toComplexE (y i)).im)) := fun y => by ring
    trans ∑ y : Fin n → AxisSym,
        (Real.cos φ ^ 2 * ((1 / 4 : ℝ) ^ n * (∏ i, toComplexE (y i)).re ^ 2) +
         Real.sin φ ^ 2 * ((1 / 4 : ℝ) ^ n * (∏ i, toComplexE (y i)).im ^ 2) +
         (2 * Real.cos φ * Real.sin φ) *
           ((1 / 4 : ℝ) ^ n * ((∏ i, toComplexE (y i)).re * (∏ i, toComplexE (y i)).im)))
    · exact Finset.sum_congr rfl fun y _ => hexp y
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, h1, ← Finset.mul_sum, h2, ← Finset.mul_sum, h3]
      have hsc := Real.sin_sq_add_cos_sq φ
      linarith
  calc ∑ y : Fin n → AxisSym, (1 / 4 : ℝ) ^ n * (deltaA K n b y) ^ 2
      = ((1 / 2 ^ (n + 1) : ℝ) * (paramD K * paramRho K) ^ n) ^ 2 *
          ∑ y : Fin n → AxisSym, (1 / 4 : ℝ) ^ n *
            (Complex.exp (-(φ : ℂ) * Complex.I) * ∏ i : Fin n, toComplexE (y i)).re ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by unfold deltaA; ring
    _ = ((1 / 2 ^ (n + 1) : ℝ) * (paramD K * paramRho K) ^ n) ^ 2 * (1 / 2) := by rw [hinner]
    _ = (paramD K) ^ (2 * n) / (8 * 4 ^ n) * (paramRho K) ^ (2 * n) := by
        have hd : ((paramD K) ^ n) ^ 2 = (paramD K) ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]
        have hr : ((paramRho K) ^ n) ^ 2 = (paramRho K) ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]
        rw [mul_pow, one_div_pow, two_pow_succ_sq n, mul_pow, mul_pow, hd, hr]; field_simp; ring

theorem deltaA_diff_sq_avg {K n : ℕ} (hn : 1 ≤ n) :
    ∑ y : Fin n → AxisSym, (unifEPow n).pmf y * (deltaA K n false y - deltaA K n true y) ^ 2 =
      4 * ((paramD K) ^ (2 * n) / (8 * 4 ^ n)) * (paramRho K) ^ (2 * n) *
        Real.sin ((n : ℝ) * paramD K / 2) ^ 2 := by
  have hunif : ∀ y : Fin n → AxisSym, (unifEPow n).pmf y = (1 / 4 : ℝ) ^ n := fun y => by
    simp [unifEPow, unifE_pmf]
  simp_rw [hunif]
  let φ := (n : ℝ) * paramD K
  have hdiff_re (y : Fin n → AxisSym) :
      (Complex.exp (-((rotAngle K false * (n : ℝ) : ℝ) : ℂ) * Complex.I) * ∏ i, toComplexE (y i)).re -
      (Complex.exp (-((rotAngle K true * (n : ℝ) : ℝ) : ℂ) * Complex.I) * ∏ i, toComplexE (y i)).re =
      (1 - Real.cos φ) * (∏ i, toComplexE (y i)).re - Real.sin φ * (∏ i, toComplexE (y i)).im := by
    have h0 : rotAngle K false = 0 := rfl
    have h1 : rotAngle K true = paramD K := rfl
    rw [h0, h1]
    have hφ : paramD K * (n : ℝ) = φ := mul_comm _ _
    rw [hφ, zero_mul]
    have hexp : -((φ : ℝ) : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hexp0 : (-((0 : ℝ) : ℂ) * Complex.I) = 0 := by simp
    rw [hexp0, Complex.exp_zero, one_mul, hexp, Complex.exp_mul_I]
    simp [Complex.mul_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    ring
  have ⟨h1, h2, h3⟩ := avg_prod_re_im_moments hn
  have hinner :
      ∑ y : Fin n → AxisSym, (1 / 4 : ℝ) ^ n *
        ((1 - Real.cos φ) * (∏ i, toComplexE (y i)).re - Real.sin φ * (∏ i, toComplexE (y i)).im) ^ 2 =
      2 * Real.sin (φ / 2) ^ 2 := by
    have hexp : ∀ y : Fin n → AxisSym,
        (1 / 4 : ℝ) ^ n * ((1 - Real.cos φ) * (∏ i, toComplexE (y i)).re -
          Real.sin φ * (∏ i, toComplexE (y i)).im) ^ 2 =
        (1 - Real.cos φ) ^ 2 * ((1 / 4 : ℝ) ^ n * (∏ i, toComplexE (y i)).re ^ 2) +
        Real.sin φ ^ 2 * ((1 / 4 : ℝ) ^ n * (∏ i, toComplexE (y i)).im ^ 2) -
        (2 * (1 - Real.cos φ) * Real.sin φ) *
          ((1 / 4 : ℝ) ^ n * ((∏ i, toComplexE (y i)).re * (∏ i, toComplexE (y i)).im)) := fun y => by ring
    trans ∑ y : Fin n → AxisSym,
        ((1 - Real.cos φ) ^ 2 * ((1 / 4 : ℝ) ^ n * (∏ i, toComplexE (y i)).re ^ 2) +
         Real.sin φ ^ 2 * ((1 / 4 : ℝ) ^ n * (∏ i, toComplexE (y i)).im ^ 2) -
         (2 * (1 - Real.cos φ) * Real.sin φ) *
           ((1 / 4 : ℝ) ^ n * ((∏ i, toComplexE (y i)).re * (∏ i, toComplexE (y i)).im)))
    · exact Finset.sum_congr rfl fun y _ => hexp y
    · rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, h1, ← Finset.mul_sum, h2, ← Finset.mul_sum, h3]
      have hsc := Real.sin_sq_add_cos_sq φ
      have hcos : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
        have := Real.cos_two_mul' (φ / 2)
        have hsc2 := Real.sin_sq_add_cos_sq (φ / 2)
        have h2 : 2 * (φ / 2) = φ := by ring
        rw [h2] at this; linarith
      nlinarith
  calc ∑ y : Fin n → AxisSym, (1 / 4 : ℝ) ^ n * (deltaA K n false y - deltaA K n true y) ^ 2
      = ((1 / 2 ^ (n + 1) : ℝ) * (paramD K * paramRho K) ^ n) ^ 2 *
          ∑ y : Fin n → AxisSym, (1 / 4 : ℝ) ^ n *
            ((1 - Real.cos φ) * (∏ i, toComplexE (y i)).re -
              Real.sin φ * (∏ i, toComplexE (y i)).im) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        unfold deltaA
        rw [← mul_sub, hdiff_re y]; ring
    _ = ((1 / 2 ^ (n + 1) : ℝ) * (paramD K * paramRho K) ^ n) ^ 2 * (2 * Real.sin (φ / 2) ^ 2) := by
        rw [hinner]
    _ = 4 * ((paramD K) ^ (2 * n) / (8 * 4 ^ n)) * (paramRho K) ^ (2 * n) *
          Real.sin ((n : ℝ) * paramD K / 2) ^ 2 := by
        have hd : ((paramD K) ^ n) ^ 2 = (paramD K) ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]
        have hr : ((paramRho K) ^ n) ^ 2 = (paramRho K) ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]
        rw [mul_pow, one_div_pow, two_pow_succ_sq n, mul_pow, mul_pow, hd, hr]; field_simp; ring

/-! ### 5. Exact witness rates, Theorem 1 Part 2, and Corollary 1 -/

/-- Pairing `σ = +1, -1` turns the average KL divergence of `(1 ± Δ)` into `E[g(Δ)]`. -/
theorem avg_kl_of_sym_density {α : Type*} [Fintype α]
    (ref Pplus Pminus : ProbDist α) (Δ : α → ℝ)
    (href : ∀ a, 0 < ref.pmf a) (hΔ : ∀ a, |Δ a| < 1)
    (hplus : ∀ a, Pplus.pmf a = ref.pmf a * (1 + Δ a))
    (hminus : ∀ a, Pminus.pmf a = ref.pmf a * (1 - Δ a)) :
    ((klDivergence Pplus ref + klDivergence Pminus ref) / 2) * Real.log 2 =
      ∑ a : α, ref.pmf a * symmetricLogTerm (Δ a) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold klDivergence symmetricLogTerm
  rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1p : 0 < 1 + Δ a := by linarith [(abs_lt.mp (hΔ a)).1]
  have h1m : 0 < 1 - Δ a := by linarith [(abs_lt.mp (hΔ a)).2]
  have hp_pos : 0 < Pplus.pmf a := by rw [hplus]; exact mul_pos (href a) h1p
  have hm_pos : 0 < Pminus.pmf a := by rw [hminus]; exact mul_pos (href a) h1m
  rw [ite_eq_right (not_le.mpr hp_pos), ite_eq_right (not_le.mpr hm_pos),
      hplus a, hminus a, mul_div_cancel_left₀ _ (href a).ne', mul_div_cancel_left₀ _ (href a).ne']
  unfold log2
  field_simp [hlog2_pos.ne']

private theorem condMutualInfo_map_cond_equiv {α β δ₁ δ₂ : Type*}
    [Fintype α] [Fintype β] [Fintype δ₁] [Fintype δ₂]
    (e : δ₁ ≃ δ₂) (P : ProbDist (α × β × δ₁)) :
    condMutualInfo (P.map (fun t => (t.1, t.2.1, e t.2.2))) = condMutualInfo P := by
  unfold condMutualInfo
  dsimp only
  have h1 : (P.map (fun t => (t.1, t.2.1, e t.2.2))).map (fun t => (t.1, t.2.2)) =
      (P.map (fun t => (t.1, t.2.2))).map (fun p => (p.1, e p.2)) := by
    simp only [map_comp_eq, Function.comp_def]
  have h2 : (P.map (fun t => (t.1, t.2.1, e t.2.2))).map (fun t => (t.2.1, t.2.2)) =
      (P.map (fun t => (t.2.1, t.2.2))).map (fun p => (p.1, e p.2)) := by
    simp only [map_comp_eq, Function.comp_def]
  have h3 : (P.map (fun t => (t.1, t.2.1, e t.2.2))).map (fun t => t.2.2) =
      (P.map (fun t => t.2.2)).map e := by
    simp only [map_comp_eq, Function.comp_def]
  have he1 : Function.Injective (fun p : α × δ₁ => (p.1, e p.2)) := by
    rintro ⟨a₁, d₁⟩ ⟨a₂, d₂⟩ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 h.2
  have he2 : Function.Injective (fun p : β × δ₁ => (p.1, e p.2)) := by
    rintro ⟨b₁, d₁⟩ ⟨b₂, d₂⟩ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 h.2
  have he3 : Function.Injective (fun t : α × β × δ₁ => (t.1, t.2.1, e t.2.2)) := by
    rintro ⟨a₁, b₁, d₁⟩ ⟨a₂, b₂, d₂⟩ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  rw [h1, h2, h3,
      shannonEntropy_map_injective (P.map (fun t => (t.1, t.2.2))) he1,
      shannonEntropy_map_injective (P.map (fun t => (t.2.1, t.2.2))) he2,
      shannonEntropy_map_injective P he3,
      shannonEntropy_map_injective (P.map (fun t => t.2.2)) e.injective]

private theorem witness_slope_lt {K n : ℕ} (hK : 2 ≤ K) (hn2 : 2 ≤ n) (hnK : n ≤ K)
    {a1 b : ℝ}
    (ha1_lb : (paramD K ^ (2 * n) / (8 * 4 ^ n)) / 2 * paramRho K ^ (2 * n) *
        Real.sin ((n : ℝ) * paramD K / 2) ^ 2 ≤ a1 * Real.log 2)
    (hloss_ub : ((n : ℝ) * capBits K - a1 - b) * Real.log 2 ≤
        (paramD K ^ (2 * n) / (8 * 4 ^ n)) / 2 * (1 - paramRho K ^ (2 * n) + paramD K ^ (2 * n))) :
    ((n : ℝ) / 4) * (1 - 1 / (10 * (K : ℝ))) * ((n : ℝ) * capBits K - a1 - b) < a1 := by
  have hn1 : 1 ≤ n := by omega
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let d := paramD K
  let ρ := paramRho K
  let w := d ^ (2 * n) / (8 * 4 ^ n)
  let φ := (n : ℝ) * d / 2
  have hd_pos : 0 < d := paramD_pos hK
  have hd_le : d ≤ 1 / 400 := paramD_le hK
  have hρ_sq : ρ ^ 2 = 1 - d ^ 2 := paramRho_sq hK
  have hw_pos : 0 < w := by positivity
  have hφ_pos : 0 < φ := by positivity
  have hφ_le : φ ≤ 1 / 400 := by
    have hnK' : (n : ℝ) ≤ K := by exact_mod_cast hnK
    have hKd : (K : ℝ) * d = 1 / (100 * (K : ℝ)) := by
      dsimp [d, paramD]; field_simp [(by linarith : (K : ℝ) ≠ 0)]
    have h1 : (n : ℝ) * d ≤ (K : ℝ) * d := mul_le_mul_of_nonneg_right hnK' hd_pos.le
    have h2 : 1 / (100 * (K : ℝ)) ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [φ]; linarith
  have hρ2n_ge : 1 - (n : ℝ) * d ^ 2 ≤ ρ ^ (2 * n) := by
    have h1 : ρ ^ (2 * n) = (1 - d ^ 2) ^ n := by rw [pow_mul, hρ_sq]
    rw [h1]
    have h2 := one_add_mul_le_pow (a := -(d ^ 2)) (by linarith [paramD_sq_le_half hK]) n
    have h3 : (1 + -(d ^ 2)) ^ n = (1 - d ^ 2) ^ n := by ring
    linarith
  have hd2n_le : d ^ (2 * n) ≤ (n : ℝ) * d ^ 2 * d ^ 2 := by
    have h1 : d ^ (2 * n) ≤ d ^ 4 := pow_le_pow_of_le_one hd_pos.le (by linarith) (by omega)
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith [pow_pos hd_pos 4]
  have hloss_simple : ((n : ℝ) * capBits K - a1 - b) * Real.log 2 ≤
      (w / 2) * ((n : ℝ) * d ^ 2 * (1 + d ^ 2)) := by
    refine hloss_ub.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hsin_lb : φ ^ 2 * (1 - φ ^ 2 / 3) ≤ Real.sin φ ^ 2 := by
    have h1 : φ - φ ^ 3 / 6 < Real.sin φ := Real.sin_gt_sub_cube hφ_pos
    have hφ2_le : φ ^ 2 ≤ 1 := by nlinarith only [hφ_pos, hφ_le]
    have h2 : 0 ≤ φ - φ ^ 3 / 6 := by nlinarith only [hφ_pos, hφ2_le]
    have hsq : (φ - φ ^ 3 / 6) ^ 2 ≤ Real.sin φ ^ 2 := by nlinarith only [h1, h2]
    nlinarith only [hsq, pow_nonneg hφ_pos.le 6]
  have ha1_simple :
      (w / 2) * (1 - (n : ℝ) * d ^ 2) * (((n : ℝ) ^ 2 * d ^ 2 / 4) * (1 - (n : ℝ) ^ 2 * d ^ 2 / 12)) ≤
        a1 * Real.log 2 := by
    refine le_trans ?_ ha1_lb
    have hφ2 : φ ^ 2 = (n : ℝ) ^ 2 * d ^ 2 / 4 := by dsimp [φ]; ring
    have hφ2_3 : φ ^ 2 / 3 = (n : ℝ) ^ 2 * d ^ 2 / 12 := by rw [hφ2]; ring
    rw [← hφ2, ← hφ2_3]
    have h1 : 0 ≤ 1 - (n : ℝ) * d ^ 2 := by
      have hnK' : (n : ℝ) ≤ K := by exact_mod_cast hnK
      have : (n : ℝ) * d ^ 2 ≤ (K : ℝ) * d * d := by nlinarith only [hnK', hd_pos]
      have hKd : (K : ℝ) * d ≤ 1 / 200 := by
        have : (K : ℝ) * d = 1 / (100 * (K : ℝ)) := by dsimp [d, paramD]; field_simp [(by linarith : (K : ℝ) ≠ 0)]
        rw [this]; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hK'])
      nlinarith only [this, hKd, hd_le, hd_pos]
    have hφ2_le : φ ^ 2 ≤ 1 := by nlinarith only [hφ_pos, hφ_le]
    have h2 : 0 ≤ φ ^ 2 * (1 - φ ^ 2 / 3) := by nlinarith only [sq_nonneg φ, hφ2_le]
    have hρ_pos : 0 < ρ := paramRho_pos hK
    calc (w / 2) * (1 - (n : ℝ) * d ^ 2) * (φ ^ 2 * (1 - φ ^ 2 / 3))
        ≤ (w / 2) * ρ ^ (2 * n) * (φ ^ 2 * (1 - φ ^ 2 / 3)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ2n_ge (by positivity)) h2
      _ ≤ (w / 2) * ρ ^ (2 * n) * Real.sin φ ^ 2 :=
          mul_le_mul_of_nonneg_left hsin_lb (by positivity)
  have hcoeff : (1 - 1 / (10 * (K : ℝ))) * (1 + d ^ 2) <
      (1 - (n : ℝ) * d ^ 2) * (1 - (n : ℝ) ^ 2 * d ^ 2 / 12) := by
    have hnK' : (n : ℝ) ≤ K := by exact_mod_cast hnK
    have hnd2 : (n : ℝ) * d ^ 2 ≤ 1 / (10000 * (K : ℝ) ^ 3) := by
      have h1 : (n : ℝ) * d ^ 2 ≤ (K : ℝ) * d ^ 2 := mul_le_mul_of_nonneg_right hnK' (sq_nonneg d)
      have h2 : (K : ℝ) * d ^ 2 = 1 / (10000 * (K : ℝ) ^ 3) := by
        dsimp [d, paramD]; field_simp [(by linarith : (K : ℝ) ≠ 0)]; ring
      linarith only [h1, h2]
    have hn2d2 : (n : ℝ) ^ 2 * d ^ 2 ≤ 1 / (10000 * (K : ℝ) ^ 2) := by
      have h1 : (n : ℝ) ^ 2 * d ^ 2 ≤ (K : ℝ) ^ 2 * d ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hnK', hn_pos]) (sq_nonneg d)
      have h2 : (K : ℝ) ^ 2 * d ^ 2 = 1 / (10000 * (K : ℝ) ^ 2) := by
        dsimp [d, paramD]; field_simp [(by linarith : (K : ℝ) ≠ 0)]; ring
      linarith only [h1, h2]
    have hd2_ub : d ^ 2 ≤ 1 / (10000 * (K : ℝ) ^ 4) := by
      have : d ^ 2 = 1 / (10000 * (K : ℝ) ^ 4) := by
        dsimp [d, paramD]; field_simp [(by linarith : (K : ℝ) ≠ 0)]; ring
      linarith only [this]
    have hsmall : (n : ℝ) * d ^ 2 + (n : ℝ) ^ 2 * d ^ 2 / 12 + d ^ 2 < 1 / (10 * (K : ℝ)) := by
      have hK1 : (1 : ℝ) ≤ K := by linarith only [hK']
      have hK_le_K2 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith only [hK1]
      have hK_le_K3 : (K : ℝ) ≤ (K : ℝ) ^ 3 := by nlinarith only [hK1, hK_le_K2]
      have hK_le_K4 : (K : ℝ) ≤ (K : ℝ) ^ 4 := by nlinarith only [hK1, hK_le_K3]
      have h1 : 1 / (10000 * (K : ℝ) ^ 3) ≤ 1 / (10000 * (K : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith only [hK_le_K3])
      have h2 : 1 / (10000 * (K : ℝ) ^ 2) ≤ 1 / (10000 * (K : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith only [hK_le_K2])
      have h3 : 1 / (10000 * (K : ℝ) ^ 4) ≤ 1 / (10000 * (K : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith only [hK_le_K4])
      have h4 : (3 : ℝ) / (10000 * (K : ℝ)) < 1 / (10 * (K : ℝ)) := by
        have hinvK : 0 < 1 / (K : ℝ) := by positivity
        nlinarith only [hinvK,
          show (3 : ℝ) / (10000 * (K : ℝ)) = (3 / 10000) * (1 / (K : ℝ)) by ring,
          show (1 : ℝ) / (10 * (K : ℝ)) = (1 / 10) * (1 / (K : ℝ)) by ring]
      have hnn : 0 ≤ (n : ℝ) ^ 2 * d ^ 2 := by positivity
      linarith only [hnd2, hn2d2, hd2_ub, h1, h2, h3, h4, hnn,
        show 1 / (10000 * (K : ℝ)) + 1 / (10000 * (K : ℝ)) + 1 / (10000 * (K : ℝ)) =
          3 / (10000 * (K : ℝ)) by ring]
    have hprod_ge : 1 - (n : ℝ) * d ^ 2 - (n : ℝ) ^ 2 * d ^ 2 / 12 ≤
        (1 - (n : ℝ) * d ^ 2) * (1 - (n : ℝ) ^ 2 * d ^ 2 / 12) := by
      have hnn : 0 ≤ ((n : ℝ) * d ^ 2) * ((n : ℝ) ^ 2 * d ^ 2 / 12) := by positivity
      linarith only [hnn, show (1 - (n : ℝ) * d ^ 2) * (1 - (n : ℝ) ^ 2 * d ^ 2 / 12) =
        1 - (n : ℝ) * d ^ 2 - (n : ℝ) ^ 2 * d ^ 2 / 12 + ((n : ℝ) * d ^ 2) * ((n : ℝ) ^ 2 * d ^ 2 / 12) by ring]
    have hnn2 : 0 ≤ (1 / (10 * (K : ℝ))) * d ^ 2 := by positivity
    linarith only [hsmall, hprod_ge, hnn2,
      show (1 - 1 / (10 * (K : ℝ))) * (1 + d ^ 2) = 1 + d ^ 2 - 1 / (10 * (K : ℝ)) - (1 / (10 * (K : ℝ))) * d ^ 2 by ring]
  have hmul_lt : ((n : ℝ) / 4) * (1 - 1 / (10 * (K : ℝ))) *
      (((n : ℝ) * capBits K - a1 - b) * Real.log 2) < a1 * Real.log 2 := by
    calc ((n : ℝ) / 4) * (1 - 1 / (10 * (K : ℝ))) * (((n : ℝ) * capBits K - a1 - b) * Real.log 2)
        ≤ ((n : ℝ) / 4) * (1 - 1 / (10 * (K : ℝ))) * ((w / 2) * ((n : ℝ) * d ^ 2 * (1 + d ^ 2))) := by
          apply mul_le_mul_of_nonneg_left hloss_simple
          have : 1 / (10 * (K : ℝ)) ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          nlinarith
      _ = ((w / 2) * ((n : ℝ) ^ 2 * d ^ 2 / 4)) * ((1 - 1 / (10 * (K : ℝ))) * (1 + d ^ 2)) := by ring
      _ < ((w / 2) * ((n : ℝ) ^ 2 * d ^ 2 / 4)) *
            ((1 - (n : ℝ) * d ^ 2) * (1 - (n : ℝ) ^ 2 * d ^ 2 / 12)) :=
          mul_lt_mul_of_pos_left hcoeff (by positivity)
      _ = (w / 2) * (1 - (n : ℝ) * d ^ 2) *
            (((n : ℝ) ^ 2 * d ^ 2 / 4) * (1 - (n : ℝ) ^ 2 * d ^ 2 / 12)) := by ring
      _ ≤ a1 * Real.log 2 := ha1_simple
  nlinarith

/-- Uniform input saturates the user-2 divergence bound at every positive blocklength. -/
theorem uniform_mi_B {K n : ℕ} (hK : 2 ≤ K) (hn1 : 1 ≤ n) :
    mutualInfo ((channelBPow K hK n).joint (unifEPow n)) = (n : ℝ) * capBits K := by
  have hmix_S (s : Fin n → AxisSym) :
      (1 / 2 : ℝ) * (witnessP hn1 false).pmf s + (1 / 2 : ℝ) * (witnessP hn1 true).pmf s =
        (unifEPow n).pmf s := by
    simp [witnessP, signBool, unifEPow, unifE_pmf]; ring
  have hpushB_unif : pushBPow K hK n (unifEPow n) = refVPow n := by
    apply probDist_ext; intro z
    have h1' : (pushBPow K hK n (unifEPow n)).pmf z =
        (1 / 2 : ℝ) * (pushBPow K hK n (witnessP hn1 false)).pmf z +
        (1 / 2 : ℝ) * (pushBPow K hK n (witnessP hn1 true)).pmf z := by
      simp only [pushBPow, DMC.joint, ProbDist.snd, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by rw [← hmix_S s]; ring
    rw [h1', pushBPow_witnessP_pmf, pushBPow_witnessP_pmf]
    simp [signBool]; ring
  rw [mi_B_eq hK n, hpushB_unif]
  have hkl0 : klDivergence (refVPow n) (refVPow n) = 0 := by
    unfold klDivergence
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [ite_eq_right (not_le.mpr (refVPow_pos n z)), div_self (refVPow_pos n z).ne']
    simp [log2]
  rw [hkl0, sub_zero]

/-- The optimal user-2 mutual information in bits is attained, including at n = 1. -/
theorem channelB_optimum {K n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n) :
    IsGreatest (Set.range fun P => mutualInfo ((channelBPow K hK n).joint P))
      ((n : ℝ) * capBits K) := by
  refine ⟨⟨unifEPow n, uniform_mi_B hK hn⟩, ?_⟩
  rintro _ ⟨P, rfl⟩
  exact (mi_B_eq hK n P).le.trans (sub_le_self _
    (klDivergence_nonneg (pushBPow K hK n P) (refVPow n)
      fun z hz => ((refVPow_pos n z).ne' hz).elim))

set_option maxHeartbeats 1600000 in
/-- **Theorem 1, Part 2 (`thm:unbounded-depth` (2))**:
    For every `K ≥ 2` and `2 ≤ n ≤ K`, there exists `(R₁, R₂) ∈ H_n(W^{(K)})` with
    `R₁ > 0`, `R₂ > 0`, `C - R₁ - R₂ > 0`, and
      `R₁ > (n / 4) (1 - 1 / (10 K)) (C - R₁ - R₂)`.
    Moreover, the underlying superposition law satisfies `I(U; Y^n) < I(U; Z^n)`
    (enabling plain sequential successive-cancellation decoding at both receivers). -/
theorem thm_unbounded_depth_witness {K n : ℕ} (hK : 2 ≤ K) (hn2 : 2 ≤ n) (hnK : n ≤ K) :
    ∃ R : ℝ × ℝ,
      R ∈ hanKobayashiKLetterRegion n (rotatingZChannel K hK) ∧
      R ∈ icCapacityRegion (rotatingZChannel K hK) ∧
      0 < R.1 ∧ 0 < R.2 ∧ 0 < capBits K - R.1 - R.2 ∧
      ((n : ℝ) / 4) * (1 - 1 / (10 * (K : ℝ))) * (capBits K - R.1 - R.2) < R.1 := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let d := paramD K
  let ρ := paramRho K
  let W := rotatingZChannel K hK
  have hd_pos : 0 < d := paramD_pos hK
  have hd_le : d ≤ 1 / 400 := paramD_le hK
  have hρ_pos : 0 < ρ := paramRho_pos hK
  have hρ_le : ρ ≤ 1 := paramRho_le_one hK
  have hρ_sq : ρ ^ 2 = 1 - d ^ 2 := paramRho_sq hK
  -- Build the HK input distributions: kQ = 1, kU₁ = 1, kU₂ = 2 (0 ↦ false, 1 ↦ true).
  let PT_unif : ProbDist (Fin n → Bool) :=
    { pmf := fun t => if t = (fun _ => false) ∨ t = (fun _ => true) then 1 / 2 else 0
      nonneg := fun _ => by split_ifs <;> norm_num
      sum_one := by
        have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := by
          intro h; have := congr_fun h ⟨0, by omega⟩; simp at this
        have hpair : (∑ t : Fin n → Bool, if t = (fun _ => false) ∨ t = (fun _ => true) then (1 / 2 : ℝ) else 0) =
            (1 / 2 : ℝ) + (1 / 2 : ℝ) := by
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun t : Fin n → Bool => t = (fun _ => false) ∨ t = (fun _ => true)) =
              {(fun _ => false), (fun _ => true)} := by ext t; simp
          rw [hfilt, Finset.sum_pair hne]
        linarith }
  let Pq : ProbDist (Fin 1) := ProbDist.uniform
  let P₁ : Fin 1 → ProbDist (Fin 1 × (Fin n → Bool)) := fun _ =>
    { pmf := fun ut => PT_unif.pmf ut.2
      nonneg := fun ut => PT_unif.nonneg ut.2
      sum_one := by rw [Fintype.sum_prod_type]; simp [PT_unif.sum_one] }
  let u2Bool (u : Fin 2) : Bool := u == 1
  let P₂ : Fin 1 → ProbDist (Fin 2 × (Fin n → AxisSym)) := fun _ =>
    { pmf := fun us => (1 / 2 : ℝ) * (witnessP hn1 (u2Bool us.1)).pmf us.2
      nonneg := fun us => mul_nonneg (by norm_num) ((witnessP hn1 _).nonneg us.2)
      sum_one := by
        rw [Fintype.sum_prod_type]
        have hsum (u : Fin 2) : ∑ s : Fin n → AxisSym, (1 / 2 : ℝ) * (witnessP hn1 (u2Bool u)).pmf s = 1 / 2 := by
          rw [← Finset.mul_sum, (witnessP hn1 (u2Bool u)).sum_one, mul_one]
        simp_rw [hsum]
        simp }
  let J : ProbDist (Fin 1 × (Fin 1 × (Fin n → Bool)) × (Fin 2 × (Fin n → AxisSym)) ×
      ((Fin n → AxisSym) × (Fin n → Option AxisSym))) :=
    { pmf := fun t => Pq.pmf t.1 * (P₁ t.1).pmf t.2.1 * (P₂ t.1).pmf t.2.2.1 *
        (icPower W n).trans (t.2.1.2, t.2.2.1.2) t.2.2.2
      nonneg := fun t => mul_nonneg (mul_nonneg (mul_nonneg (Pq.nonneg t.1)
        ((P₁ t.1).nonneg t.2.1)) ((P₂ t.1).nonneg t.2.2.1)) ((icPower W n).nonneg _ _)
      sum_one := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        have hW : ∀ x₁ x₂, ∑ y₁ : Fin n → AxisSym, ∑ y₂ : Fin n → Option AxisSym,
            (icPower W n).trans (x₁, x₂) (y₁, y₂) = 1 :=
          fun x₁ x₂ => by rw [← Fintype.sum_prod_type]; exact (icPower W n).sum_one (x₁, x₂)
        simp_rw [← Finset.mul_sum, hW, mul_one]
        have h2 : ∀ q, ∑ u₂ : Fin 2, ∑ x₂ : Fin n → AxisSym, (P₂ q).pmf (u₂, x₂) = 1 :=
          fun q => by rw [← Fintype.sum_prod_type]; exact (P₂ q).sum_one
        simp_rw [← Finset.mul_sum, h2, mul_one]
        have h1 : ∀ q, ∑ u₁ : Fin 1, ∑ x₁ : Fin n → Bool, (P₁ q).pmf (u₁, x₁) = 1 :=
          fun q => by rw [← Fintype.sum_prod_type]; exact (P₁ q).sum_one
        simp_rw [← Finset.mul_sum, h1, mul_one, Pq.sum_one] }
  let a1 := condMutualInfo (J.map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.2.1.1, t.1))))
  let a2 := condMutualInfo (J.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.1))))
  let b1 := condMutualInfo (J.map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, t.1)))
  let b2 := condMutualInfo (J.map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, t.1)))
  let c1 := condMutualInfo (J.map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.1.1, t.2.2.1.1, t.1))))
  let c2 := condMutualInfo (J.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.2.2.1.1, t.1))))
  let d1 := condMutualInfo (J.map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, (t.2.1.1, t.1))))
  let d2 := condMutualInfo (J.map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, (t.2.2.1.1, t.1))))
  -- Define a := a1 and b := b1 + c2 - a1.
  let a := a1
  let b := b1 + c2 - a1
  -- Key symmetry equalities among the 8 CMI terms (since Q, U₁ are Fin 1 = constant!):
  have hc1_eq : c1 = a1 := by
    let e : (Fin 2 × Fin 1) ≃ (Fin 1 × Fin 2 × Fin 1) :=
      { toFun := fun p => (0, p.1, p.2), invFun := fun q => (q.2.1, q.2.2)
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨u, _, _⟩ => by fin_cases u; rfl }
    have hmap : J.map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.1.1, t.2.2.1.1, t.1))) =
        (J.map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.2.1.1, t.1)))).map (fun p => (p.1, p.2.1, e p.2.2)) := by
      simp only [map_comp_eq, Function.comp_def]
      congr 1; funext t; simp [e]; exact Subsingleton.elim _ _
    dsimp only [c1, a1]; rw [hmap]; exact condMutualInfo_map_cond_equiv e _
  have hd1_eq : d1 = b1 := by
    let e : Fin 1 ≃ (Fin 1 × Fin 1) :=
      { toFun := fun q => (0, q), invFun := fun p => p.2
        left_inv := fun _ => rfl, right_inv := fun ⟨u, _⟩ => by fin_cases u; rfl }
    have hmap : J.map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, (t.2.1.1, t.1))) =
        (J.map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, t.1))).map (fun p => (p.1, p.2.1, e p.2.2)) := by
      simp only [map_comp_eq, Function.comp_def]
      congr 1; funext t; simp [e]; exact Subsingleton.elim _ _
    dsimp only [d1, b1]; rw [hmap]; exact condMutualInfo_map_cond_equiv e _
  have hb2_eq : b2 = a2 := by
    -- Both are I(S^n; Z^n) since U₁ and Q are Fin 1.
    unfold b2 a2 condMutualInfo
    dsimp only
    have h1 : (J.map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, t.1))).map (fun t => (t.1, t.2.2)) =
        ((J.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.1)))).map (fun t => (t.1, t.2.2))).map
          (fun p => ((p.1, p.2.1), p.2.2)) := by simp only [map_comp_eq, Function.comp_def]
    have h2 : (J.map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, t.1))).map (fun t => (t.2.1, t.2.2)) =
        ((J.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.1)))).map (fun t => (t.2.1, t.2.2))).map
          (fun p => (p.1, p.2.2)) := by simp only [map_comp_eq, Function.comp_def]
    have h3 : (J.map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, t.1))) =
        (J.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.1)))).map
          (fun p => ((p.1, p.2.2.1), p.2.1, p.2.2.2)) := by simp only [map_comp_eq, Function.comp_def]
    have h4 : (J.map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, t.1))).map (fun t => t.2.2) =
        ((J.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.1)))).map (fun t => t.2.2)).map
          (fun p => p.2) := by simp only [map_comp_eq, Function.comp_def]
    rw [h1, h2, h4, h3]
    have hi1 : Function.Injective (fun p : (Fin n → AxisSym) × Fin 1 × Fin 1 => ((p.1, p.2.1), p.2.2)) := by
      rintro ⟨a, u, q⟩ ⟨a', u', q'⟩ h; simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
    have hi2 : Function.Injective (fun p : (Fin n → Option AxisSym) × Fin 1 × Fin 1 => (p.1, p.2.2)) := by
      rintro ⟨z, u, q⟩ ⟨z', u', q'⟩ h; simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact Prod.ext rfl (Prod.ext (Subsingleton.elim u u') rfl)
    have hi3 : Function.Injective (fun p : (Fin n → AxisSym) × (Fin n → Option AxisSym) × Fin 1 × Fin 1 =>
        ((p.1, p.2.2.1), p.2.1, p.2.2.2)) := by
      rintro ⟨s, z, u, q⟩ ⟨s', z', u', q'⟩ h; simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; rfl
    have hi4 : Function.Injective (fun p : Fin 1 × Fin 1 => p.2) := by
      rintro ⟨u, q⟩ ⟨u', q'⟩ h; exact Prod.ext (Subsingleton.elim u u') h
    rw [shannonEntropy_map_injective _ hi1, shannonEntropy_map_injective _ hi2,
        shannonEntropy_map_injective _ hi3, shannonEntropy_map_injective _ hi4]
  have hd2_eq : d2 = c2 := by
    unfold d2 c2 condMutualInfo
    dsimp only
    have h1 : (J.map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, (t.2.2.1.1, t.1)))).map (fun t => (t.1, t.2.2)) =
        ((J.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.2.2.1.1, t.1)))).map (fun t => (t.1, t.2.2))).map
          (fun p => ((p.1, p.2.1), p.2.2.1, p.2.2.2)) := by simp only [map_comp_eq, Function.comp_def]
    have h2 : (J.map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, (t.2.2.1.1, t.1)))).map (fun t => (t.2.1, t.2.2)) =
        ((J.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.2.2.1.1, t.1)))).map (fun t => (t.2.1, t.2.2))).map
          (fun p => (p.1, p.2.2.1, p.2.2.2)) := by simp only [map_comp_eq, Function.comp_def]
    have h3 : (J.map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, (t.2.2.1.1, t.1)))) =
        (J.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.2.2.1.1, t.1)))).map
          (fun p => ((p.1, p.2.2.1), p.2.1, p.2.2.2.1, p.2.2.2.2)) := by simp only [map_comp_eq, Function.comp_def]
    have h4 : (J.map (fun t => ((t.2.2.1.2, t.2.1.1), t.2.2.2.2, (t.2.2.1.1, t.1)))).map (fun t => t.2.2) =
        ((J.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.2.2.1.1, t.1)))).map (fun t => t.2.2)).map
          (fun p => (p.2.1, p.2.2)) := by simp only [map_comp_eq, Function.comp_def]
    rw [h1, h2, h4, h3]
    have hi1 : Function.Injective (fun p : (Fin n → AxisSym) × Fin 1 × Fin 2 × Fin 1 =>
        ((p.1, p.2.1), p.2.2.1, p.2.2.2)) := by
      rintro ⟨a, u, v, q⟩ ⟨a', u', v', q'⟩ h; simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; rfl
    have hi2 : Function.Injective (fun p : (Fin n → Option AxisSym) × Fin 1 × Fin 2 × Fin 1 =>
        (p.1, p.2.2.1, p.2.2.2)) := by
      rintro ⟨z, u, v, q⟩ ⟨z', u', v', q'⟩ h; simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; exact Prod.ext rfl (Prod.ext (Subsingleton.elim u u') rfl)
    have hi3 : Function.Injective (fun p : (Fin n → AxisSym) × (Fin n → Option AxisSym) × Fin 1 × Fin 2 × Fin 1 =>
        ((p.1, p.2.2.1), p.2.1, p.2.2.2.1, p.2.2.2.2)) := by
      rintro ⟨s, z, u, v, q⟩ ⟨s', z', u', v', q'⟩ h; simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩; rfl
    have hi4 : Function.Injective (fun p : Fin 1 × Fin 2 × Fin 1 => (p.2.1, p.2.2)) := by
      rintro ⟨u, v, q⟩ ⟨u', v', q'⟩ h; simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact Prod.ext (Subsingleton.elim u u') rfl
    rw [shannonEntropy_map_injective _ hi1, shannonEntropy_map_injective _ hi2,
        shannonEntropy_map_injective _ hi3, shannonEntropy_map_injective _ hi4]
  -- Now evaluate a2, c2, b1, and a1 in closed form!
  have hW_factor (t : Fin n → Bool) (s y : Fin n → AxisSym) (z : Fin n → Option AxisSym) :
      (icPower W n).trans (t, s) (y, z) =
        (channelAPow K hK n t).trans s y * (channelBPow K hK n).trans s z := by
    simp only [icPower, W, rotatingZChannel, channelAPow, channelBPow, Finset.prod_mul_distrib]
  -- Unconditional marginal of S^n is unifEPow n, so a2 = n * capBits K!
  have hmix_S (s : Fin n → AxisSym) :
      (1 / 2 : ℝ) * (witnessP hn1 false).pmf s + (1 / 2 : ℝ) * (witnessP hn1 true).pmf s =
        (unifEPow n).pmf s := by
    simp [witnessP, signBool, unifEPow, unifE_pmf]; ring
  have hpushA_unif (t : Fin n → Bool) : pushAPow K hK n t (unifEPow n) = unifEPow n := by
    apply probDist_ext; intro y
    change ∑ s : Fin n → AxisSym, (unifEPow n).pmf s * (channelAPow K hK n t).trans s y = (unifEPow n).pmf y
    simp only [unifEPow, channelAPow, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (f := fun i a => unifE.pmf a * (channelA K hK (t i) a).pmf (y i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp_rw [unifE_pmf, channelA_pmf, dot2_rot2_adj]
    simp [Fintype.sum_prod_type, Fintype.sum_bool, vecE, dot2]; ring
  have ha2_eq : a2 = (n : ℝ) * capBits K := by
    -- Show J.map (s, z, (u1, q)) has conditional law (channelBPow.joint unifEPow) on the unique (0, 0).
    let P_a2 := J.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.1)))
    have hpmf (s : Fin n → AxisSym) (z : Fin n → Option AxisSym) (c : Fin 1 × Fin 1) :
        P_a2.pmf (s, z, c) = ((channelBPow K hK n).joint (unifEPow n)).pmf (s, z) := by
      fin_cases c
      simp only [P_a2, ProbDist.map, J]
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_one]
      have hstep :
          (∑ x₁ : Fin n → Bool, ∑ u₂ : Fin 2, ∑ x₂ : Fin n → AxisSym,
            ∑ y₁ : Fin n → AxisSym, ∑ y₂ : Fin n → Option AxisSym,
              if (x₂, y₂, (0 : Fin 1), (0 : Fin 1)) = (s, z, (0 : Fin 1), (0 : Fin 1)) then
                Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, x₂) *
                  (icPower W n).trans (x₁, x₂) (y₁, y₂)
              else 0) =
          ∑ x₁ : Fin n → Bool, ∑ u₂ : Fin 2, ∑ y₁ : Fin n → AxisSym,
            Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, s) *
              (icPower W n).trans (x₁, s) (y₁, z) := by
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
        rw [Finset.sum_eq_single s]
        · refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.sum_eq_single z]
          · simp
          · intro y₂ _ hy₂; simp [Prod.ext_iff, hy₂]
          · simp
        · intro x₂ _ hx₂
          exact Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => by simp [Prod.ext_iff, hx₂]
        · simp
      trans ∑ x₁ : Fin n → Bool, ∑ u₂ : Fin 2, ∑ y₁ : Fin n → AxisSym,
            Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, s) *
              (icPower W n).trans (x₁, s) (y₁, z)
      · exact hstep
      simp_rw [hW_factor]
      have hsumy (x₁ : Fin n → Bool) (u₂ : Fin 2) :
          (∑ y₁ : Fin n → AxisSym,
            Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, s) *
              ((channelAPow K hK n x₁).trans s y₁ * (channelBPow K hK n).trans s z)) =
          (Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, s) * (channelBPow K hK n).trans s z) := by
        have hre (y₁ : Fin n → AxisSym) :
            Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, s) *
              ((channelAPow K hK n x₁).trans s y₁ * (channelBPow K hK n).trans s z) =
            (Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, s) * (channelBPow K hK n).trans s z) *
              (channelAPow K hK n x₁).trans s y₁ := by ring
        simp_rw [hre, ← Finset.mul_sum, (channelAPow K hK n x₁).sum_one, mul_one]
      simp_rw [hsumy]
      have hsumu2 (x₁ : Fin n → Bool) :
          (∑ u₂ : Fin 2, Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, s) *
            (channelBPow K hK n).trans s z) =
          PT_unif.pmf x₁ * ((unifEPow n).pmf s * (channelBPow K hK n).trans s z) := by
        rw [Fin.sum_univ_two]
        have hpq : Pq.pmf 0 = 1 := by simp [Pq, ProbDist.uniform]
        dsimp only [P₁, P₂]
        have hu0 : u2Bool 0 = false := rfl
        have hu1 : u2Bool 1 = true := rfl
        rw [hpq, hu0, hu1, ← hmix_S s]
        ring
      simp_rw [hsumu2, ← Finset.sum_mul, PT_unif.sum_one, one_mul]
      rfl
    dsimp only [a2]
    rw [condMutualInfo_eq_sum_cond P_a2 (fun _ => (channelBPow K hK n).joint (unifEPow n))]
    · have hsum1 : ∑ c : Fin 1 × Fin 1, (P_a2.map (fun t => t.2.2)).pmf c = 1 := (P_a2.map _).sum_one
      rw [← Finset.sum_mul, hsum1, one_mul, uniform_mi_B hK hn1]
    · intro c hc s z
      have hc1 : (P_a2.map (fun t => t.2.2)).pmf c = 1 := by
        have hsum1 := (P_a2.map (fun t => t.2.2)).sum_one
        rw [Fintype.sum_prod_type] at hsum1
        simp only [Fin.sum_univ_one] at hsum1
        fin_cases c; exact hsum1
      rw [hc1, div_one, hpmf]
  -- Evaluate c2 = n * capBits K - (1/2) * (D_B(P_false) + D_B(P_true)).
  have hc2_eq : c2 = (n : ℝ) * capBits K -
      (klDivergence (pushBPow K hK n (witnessP hn1 false)) (refVPow n) +
       klDivergence (pushBPow K hK n (witnessP hn1 true)) (refVPow n)) / 2 := by
    let P_c2 := J.map (fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.2.2.1.1, t.1)))
    have hpmf (s : Fin n → AxisSym) (z : Fin n → Option AxisSym) (c : Fin 1 × Fin 2 × Fin 1) :
        P_c2.pmf (s, z, c) =
          (1 / 2 : ℝ) * ((channelBPow K hK n).joint (witnessP hn1 (u2Bool c.2.1))).pmf (s, z) := by
      rcases c with ⟨u₁, u₂, q⟩
      fin_cases u₁; fin_cases q
      simp only [P_c2, ProbDist.map, J]
      rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_one]
      have hstep :
          (∑ x₁ : Fin n → Bool, ∑ u₂' : Fin 2, ∑ x₂ : Fin n → AxisSym,
            ∑ y₁ : Fin n → AxisSym, ∑ y₂ : Fin n → Option AxisSym,
              if (x₂, y₂, (0 : Fin 1), u₂', (0 : Fin 1)) = (s, z, (0 : Fin 1), u₂, (0 : Fin 1)) then
                Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂', x₂) *
                  (icPower W n).trans (x₁, x₂) (y₁, y₂)
              else 0) =
          ∑ x₁ : Fin n → Bool, ∑ y₁ : Fin n → AxisSym,
            Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, s) *
              (icPower W n).trans (x₁, s) (y₁, z) := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_eq_single u₂]
        · rw [Finset.sum_eq_single s]
          · refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.sum_eq_single z]
            · simp
            · intro y₂ _ hy₂; simp [Prod.ext_iff, hy₂]
            · simp
          · intro x₂ _ hx₂
            exact Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => by simp [Prod.ext_iff, hx₂]
          · simp
        · intro u₂' _ hu₂'
          exact Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun y₁ _ =>
            Finset.sum_eq_zero fun y₂ _ => by simp [Prod.ext_iff, hu₂']
        · simp
      trans ∑ x₁ : Fin n → Bool, ∑ y₁ : Fin n → AxisSym,
            Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, s) *
              (icPower W n).trans (x₁, s) (y₁, z)
      · exact hstep
      simp_rw [hW_factor]
      have hsumy (x₁ : Fin n → Bool) :
          (∑ y₁ : Fin n → AxisSym,
            Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, s) *
              ((channelAPow K hK n x₁).trans s y₁ * (channelBPow K hK n).trans s z)) =
          Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, s) * (channelBPow K hK n).trans s z := by
        have hre (y₁ : Fin n → AxisSym) :
            Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, s) *
              ((channelAPow K hK n x₁).trans s y₁ * (channelBPow K hK n).trans s z) =
            (Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, s) * (channelBPow K hK n).trans s z) *
              (channelAPow K hK n x₁).trans s y₁ := by ring
        simp_rw [hre, ← Finset.mul_sum, (channelAPow K hK n x₁).sum_one, mul_one]
      simp_rw [hsumy]
      have hpq : Pq.pmf 0 = 1 := by simp [Pq, ProbDist.uniform]
      dsimp only [P₁, P₂, DMC.joint]
      simp_rw [hpq, one_mul]
      have hfactor :
          (∑ x₁ : Fin n → Bool, PT_unif.pmf x₁ * ((1 / 2 : ℝ) * (witnessP hn1 (u2Bool u₂)).pmf s) *
            (channelBPow K hK n).trans s z) =
          (∑ x₁ : Fin n → Bool, PT_unif.pmf x₁) *
            ((1 / 2 : ℝ) * ((witnessP hn1 (u2Bool u₂)).pmf s * (channelBPow K hK n).trans s z)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => by ring
      rw [hfactor, PT_unif.sum_one, one_mul]
    have hmarg (c : Fin 1 × Fin 2 × Fin 1) : (P_c2.map (fun t => t.2.2)).pmf c = 1 / 2 := by
      have h1 : (P_c2.map (fun t => t.2.2)).pmf c = ∑ s, ∑ z, P_c2.pmf (s, z, c) := by
        simp only [ProbDist.map]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hc'; simp [hc']
        · simp
      rw [h1]
      simp_rw [hpmf, ← Finset.mul_sum]
      rw [← Fintype.sum_prod_type, ((channelBPow K hK n).joint _).sum_one, mul_one]
    dsimp only [c2]
    rw [condMutualInfo_eq_sum_cond P_c2 (fun c => (channelBPow K hK n).joint (witnessP hn1 (u2Bool c.2.1)))]
    · simp_rw [hmarg, mi_B_eq hK n]
      rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [Fin.sum_univ_one]
      have hu0 : u2Bool 0 = false := rfl
      have hu1 : u2Bool 1 = true := rfl
      rw [hu0, hu1]
      ring
    · intro c _ s z
      rw [hmarg c, hpmf]
      field_simp
  -- Evaluate b1 = (1/4) * ∑_{u₂, b} D_{b^n}(P_{u₂}) (since unconditional Y^n ~ unifEPow n!).
  have hb1_eq : b1 =
      ((klDivergence (pushAPow K hK n (fun _ => false) (witnessP hn1 false)) (unifEPow n) +
        klDivergence (pushAPow K hK n (fun _ => false) (witnessP hn1 true)) (unifEPow n)) / 2 +
       (klDivergence (pushAPow K hK n (fun _ => true) (witnessP hn1 false)) (unifEPow n) +
        klDivergence (pushAPow K hK n (fun _ => true) (witnessP hn1 true)) (unifEPow n)) / 2) / 2 := by
    let P_b1 := J.map (fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, t.1))
    dsimp only [b1]
    rw [condMutualInfo_eq_sub_condEntropy]
    -- First term: H(Y^n | Q) = H(unifEPow n) = n * log₂ 4!
    have hY_marg : (P_b1.map (fun t => (t.2.1, t.2.2))).fst = unifEPow n := by
      apply probDist_ext; intro y
      have h1' : ((P_b1.map (fun t => (t.2.1, t.2.2))).fst).pmf y =
          ∑ t : Fin n → Bool, PT_unif.pmf t * (pushAPow K hK n t (unifEPow n)).pmf y := by
        simp only [ProbDist.fst, P_b1]
        rw [map_comp_eq]
        simp only [Function.comp_def, ProbDist.map, J]
        rw [Fin.sum_univ_one, Fintype.sum_prod_type, Fin.sum_univ_one,
            Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Fin.sum_univ_one]
        have hstep :
            (∑ x₁ : Fin n → Bool, ∑ u₂ : Fin 2, ∑ x₂ : Fin n → AxisSym,
              ∑ y₁ : Fin n → AxisSym, ∑ y₂ : Fin n → Option AxisSym,
                if (y₁, (0 : Fin 1)) = (y, (0 : Fin 1)) then
                  Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, x₂) *
                    (icPower W n).trans (x₁, x₂) (y₁, y₂)
                else 0) =
            ∑ x₁ : Fin n → Bool, ∑ u₂ : Fin 2, ∑ x₂ : Fin n → AxisSym, ∑ y₂ : Fin n → Option AxisSym,
              Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, x₂) *
                (icPower W n).trans (x₁, x₂) (y, y₂) := by
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun u₂ _ =>
            Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_eq_single y]
          · refine Finset.sum_congr rfl fun y₂ _ => by simp
          · intro y₁ _ hy₁; exact Finset.sum_eq_zero fun y₂ _ => by simp [Prod.ext_iff, hy₁]
          · simp
        rw [hstep]
        simp_rw [hW_factor]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        have hsumz (u₂ : Fin 2) (x₂ : Fin n → AxisSym) :
            (∑ y₂ : Fin n → Option AxisSym,
              Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, x₂) *
                ((channelAPow K hK n x₁).trans x₂ y * (channelBPow K hK n).trans x₂ y₂)) =
            Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂, x₂) * (channelAPow K hK n x₁).trans x₂ y := by
          simp_rw [← mul_assoc]
          rw [← Finset.mul_sum, (channelBPow K hK n).sum_one, mul_one]
        simp_rw [hsumz]
        rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
        have hpq : Pq.pmf 0 = 1 := by simp [Pq, ProbDist.uniform]
        dsimp only [P₁, P₂, pushAPow, DMC.joint, ProbDist.snd]
        have hu0 : u2Bool 0 = false := rfl
        have hu1 : u2Bool 1 = true := rfl
        rw [hpq, hu0, hu1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [← hmix_S x₂]; ring
      rw [h1']
      simp_rw [hpushA_unif, ← Finset.sum_mul, PT_unif.sum_one, one_mul]
    have hH1 : condEntropy (P_b1.map (fun t => (t.2.1, t.2.2))) = (n : ℝ) * log2 4 := by
      unfold condEntropy
      have hq0 : shannonEntropy (P_b1.map (fun t => (t.2.1, t.2.2))).snd = 0 :=
        shannonEntropy_eq_zero_of_card_le_one _ (by simp)
      have hj : shannonEntropy (P_b1.map (fun t => (t.2.1, t.2.2))) =
          shannonEntropy (P_b1.map (fun t => (t.2.1, t.2.2))).fst := by
        have hinv : (P_b1.map (fun t => (t.2.1, t.2.2))) =
            ((P_b1.map (fun t => (t.2.1, t.2.2))).fst).map (fun y => (y, (0 : Fin 1))) := by
          apply probDist_ext; rintro ⟨y, q⟩; fin_cases q
          symm
          simp only [ProbDist.map, ProbDist.fst]
          rw [Finset.sum_eq_single y]
          · simp
          · intro y' _ hy'; simp [Prod.ext_iff, hy']
          · simp
        conv_lhs => rw [hinv]
        exact shannonEntropy_map_injective _ (fun _ _ h => (Prod.mk.inj h).1)
      rw [hq0, sub_zero, hj, hY_marg]
      have hkl0 : klDivergence (unifEPow n) (unifEPow n) = 0 := by
        unfold klDivergence
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [ite_eq_right (not_le.mpr (unifEPow_pos n y)), div_self (unifEPow_pos n y).ne']
        simp [log2]
      linarith [log2_four_pow_sub_entropy_eq_kl n (unifEPow n)]
    -- Second term: H(Y^n | T^n, U₂, Q) = (1/4) ∑_{b, σ} H(pushAPow b^n P_σ).
    let P_cond := P_b1.map (fun t => (t.2.1, (t.1, t.2.2)))
    have hcond_pmf (y : Fin n → AxisSym) (c : ((Fin n → Bool) × Fin 2) × Fin 1) :
        P_cond.pmf (y, c) =
          (PT_unif.pmf c.1.1 * (1 / 2 : ℝ)) *
            (pushAPow K hK n c.1.1 (witnessP hn1 (u2Bool c.1.2))).pmf y := by
      rcases c with ⟨⟨t, u₂⟩, q⟩
      fin_cases q
      simp only [P_cond, P_b1, map_comp_eq, Function.comp_def, ProbDist.map, J]
      rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_one]
      have hstep :
          (∑ x₁ : Fin n → Bool, ∑ u₂' : Fin 2, ∑ x₂ : Fin n → AxisSym,
            ∑ y₁ : Fin n → AxisSym, ∑ y₂ : Fin n → Option AxisSym,
              if (y₁, (x₁, u₂'), (0 : Fin 1)) = (y, (t, u₂), (0 : Fin 1)) then
                Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂', x₂) *
                  (icPower W n).trans (x₁, x₂) (y₁, y₂)
              else 0) =
          ∑ x₂ : Fin n → AxisSym, ∑ y₂ : Fin n → Option AxisSym,
            Pq.pmf 0 * (P₁ 0).pmf (0, t) * (P₂ 0).pmf (u₂, x₂) *
              (icPower W n).trans (t, x₂) (y, y₂) := by
        rw [Finset.sum_eq_single t]
        · rw [Finset.sum_eq_single u₂]
          · refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [Finset.sum_eq_single y]
            · refine Finset.sum_congr rfl fun y₂ _ => by simp
            · intro y₁ _ hy₁; exact Finset.sum_eq_zero fun y₂ _ => by simp [Prod.ext_iff, hy₁]
            · simp
          · intro u₂' _ hu₂'
            exact Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun y₁ _ =>
              Finset.sum_eq_zero fun y₂ _ => by simp [Prod.ext_iff, hu₂']
          · simp
        · intro x₁ _ hx₁
          exact Finset.sum_eq_zero fun u₂' _ => Finset.sum_eq_zero fun x₂ _ =>
            Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => by simp [Prod.ext_iff, hx₁]
        · simp
      trans ∑ x₂ : Fin n → AxisSym, ∑ y₂ : Fin n → Option AxisSym,
            Pq.pmf 0 * (P₁ 0).pmf (0, t) * (P₂ 0).pmf (u₂, x₂) *
              (icPower W n).trans (t, x₂) (y, y₂)
      · exact hstep
      simp_rw [hW_factor]
      have hsumz (x₂ : Fin n → AxisSym) :
          (∑ y₂ : Fin n → Option AxisSym,
            Pq.pmf 0 * (P₁ 0).pmf (0, t) * (P₂ 0).pmf (u₂, x₂) *
              ((channelAPow K hK n t).trans x₂ y * (channelBPow K hK n).trans x₂ y₂)) =
          Pq.pmf 0 * (P₁ 0).pmf (0, t) * (P₂ 0).pmf (u₂, x₂) * (channelAPow K hK n t).trans x₂ y := by
        simp_rw [← mul_assoc]
        rw [← Finset.mul_sum, (channelBPow K hK n).sum_one, mul_one]
      simp_rw [hsumz]
      have hpq : Pq.pmf 0 = 1 := by simp [Pq, ProbDist.uniform]
      dsimp only [P₁, P₂, pushAPow, DMC.joint, ProbDist.snd]
      rw [hpq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => by ring
    have hcond_snd (c : ((Fin n → Bool) × Fin 2) × Fin 1) :
        P_cond.snd.pmf c = PT_unif.pmf c.1.1 * (1 / 2 : ℝ) := by
      change ∑ y, P_cond.pmf (y, c) = _
      simp_rw [hcond_pmf, ← Finset.mul_sum, (pushAPow K hK n _ _).sum_one, mul_one]
    have hH2 : condEntropy P_cond =
        ∑ c : ((Fin n → Bool) × Fin 2) × Fin 1,
          (PT_unif.pmf c.1.1 * (1 / 2 : ℝ)) *
            shannonEntropy (pushAPow K hK n c.1.1 (witnessP hn1 (u2Bool c.1.2))) := by
      rw [condEntropy_eq_sum_cond P_cond (fun c => pushAPow K hK n c.1.1 (witnessP hn1 (u2Bool c.1.2)))]
      · simp_rw [hcond_snd]
      · intro c hc y
        rw [hcond_snd] at hc ⊢
        rw [hcond_pmf, mul_div_cancel_left₀ _ hc]
    have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := by
      intro h; have := congr_fun h ⟨0, by omega⟩; simp at this
    have hkl_comb : (n : ℝ) * log2 4 - condEntropy P_cond =
        ∑ c : ((Fin n → Bool) × Fin 2) × Fin 1,
          (PT_unif.pmf c.1.1 * (1 / 2 : ℝ)) *
            klDivergence (pushAPow K hK n c.1.1 (witnessP hn1 (u2Bool c.1.2))) (unifEPow n) := by
      rw [hH2]
      have h1 : (n : ℝ) * log2 4 = ∑ c : ((Fin n → Bool) × Fin 2) × Fin 1,
          (PT_unif.pmf c.1.1 * (1 / 2 : ℝ)) * ((n : ℝ) * log2 4) := by
        rw [← Finset.sum_mul]
        have hsum : ∑ c : ((Fin n → Bool) × Fin 2) × Fin 1, PT_unif.pmf c.1.1 * (1 / 2 : ℝ) = 1 := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          simp only [Fin.sum_univ_one, Fin.sum_univ_two]
          simp_rw [← mul_two, mul_assoc]
          norm_num; exact PT_unif.sum_one
        rw [hsum, one_mul]
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by rw [← mul_sub, log2_four_pow_sub_entropy_eq_kl]
    rw [hH1, hkl_comb, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two]
    have hu0 : u2Bool 0 = false := rfl
    have hu1 : u2Bool 1 = true := rfl
    simp_rw [hu0, hu1]
    -- Sum over t ∈ {0^n, 1^n}.
    have hsum_t :
        (∑ t : Fin n → Bool,
          (PT_unif.pmf t * (1 / 2 : ℝ) * klDivergence (pushAPow K hK n t (witnessP hn1 false)) (unifEPow n) +
           PT_unif.pmf t * (1 / 2 : ℝ) * klDivergence (pushAPow K hK n t (witnessP hn1 true)) (unifEPow n))) =
        ∑ t ∈ ({(fun _ => false), (fun _ => true)} : Finset (Fin n → Bool)),
          (PT_unif.pmf t * (1 / 2 : ℝ) * klDivergence (pushAPow K hK n t (witnessP hn1 false)) (unifEPow n) +
           PT_unif.pmf t * (1 / 2 : ℝ) * klDivergence (pushAPow K hK n t (witnessP hn1 true)) (unifEPow n)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro t _ ht
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      have h0 : PT_unif.pmf t = 0 := by simp [PT_unif, ht.1, ht.2]
      simp [h0]
    rw [hsum_t, Finset.sum_pair hne]
    have hpf : PT_unif.pmf (fun _ => false) = 1 / 2 := by simp [PT_unif]
    have hpt : PT_unif.pmf (fun _ => true) = 1 / 2 := by simp [PT_unif]
    rw [hpf, hpt]
    ring
  -- Evaluate a1 = (1/2) * (I(T^n; Y^n | U₂ = 0) + I(T^n; Y^n | U₂ = 1)) in nats!
  have ha1_nats : a1 * Real.log 2 =
      ∑ y : Fin n → AxisSym, (unifEPow n).pmf y *
        ((symmetricLogTerm (deltaA K n false y) + symmetricLogTerm (deltaA K n true y)) / 2 -
          symmetricLogTerm ((deltaA K n false y + deltaA K n true y) / 2)) := by
    -- Express a1 = (1/2) ∑_σ mutualInfo (jointTY PT_unif (witnessP σ)).
    let P_a1 := J.map (fun t => (t.2.1.2, t.2.2.2.1, (t.2.2.1.1, t.1)))
    have hpmf (t : Fin n → Bool) (y : Fin n → AxisSym) (uq : Fin 2 × Fin 1) :
        P_a1.pmf (t, y, uq) =
          (1 / 2 : ℝ) * (jointTY K hK n PT_unif (witnessP hn1 (u2Bool uq.1))).pmf (t, y) := by
      rcases uq with ⟨u₂, q⟩; fin_cases q
      simp only [P_a1, ProbDist.map, J]
      rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_one]
      have hstep :
          (∑ x₁ : Fin n → Bool, ∑ u₂' : Fin 2, ∑ x₂ : Fin n → AxisSym,
            ∑ y₁ : Fin n → AxisSym, ∑ y₂ : Fin n → Option AxisSym,
              if (x₁, y₁, u₂', (0 : Fin 1)) = (t, y, u₂, (0 : Fin 1)) then
                Pq.pmf 0 * (P₁ 0).pmf (0, x₁) * (P₂ 0).pmf (u₂', x₂) *
                  (icPower W n).trans (x₁, x₂) (y₁, y₂)
              else 0) =
          ∑ x₂ : Fin n → AxisSym, ∑ y₂ : Fin n → Option AxisSym,
            Pq.pmf 0 * (P₁ 0).pmf (0, t) * (P₂ 0).pmf (u₂, x₂) *
              (icPower W n).trans (t, x₂) (y, y₂) := by
        rw [Finset.sum_eq_single t]
        · rw [Finset.sum_eq_single u₂]
          · refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [Finset.sum_eq_single y]
            · refine Finset.sum_congr rfl fun y₂ _ => by simp
            · intro y₁ _ hy₁; exact Finset.sum_eq_zero fun y₂ _ => by simp [Prod.ext_iff, hy₁]
            · simp
          · intro u₂' _ hu₂'
            exact Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun y₁ _ =>
              Finset.sum_eq_zero fun y₂ _ => by simp [Prod.ext_iff, hu₂']
          · simp
        · intro x₁ _ hx₁
          exact Finset.sum_eq_zero fun u₂' _ => Finset.sum_eq_zero fun x₂ _ =>
            Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => by simp [Prod.ext_iff, hx₁]
        · simp
      trans ∑ x₂ : Fin n → AxisSym, ∑ y₂ : Fin n → Option AxisSym,
            Pq.pmf 0 * (P₁ 0).pmf (0, t) * (P₂ 0).pmf (u₂, x₂) *
              (icPower W n).trans (t, x₂) (y, y₂)
      · exact hstep
      simp_rw [hW_factor]
      have hsumz (x₂ : Fin n → AxisSym) :
          (∑ y₂ : Fin n → Option AxisSym,
            Pq.pmf 0 * (P₁ 0).pmf (0, t) * (P₂ 0).pmf (u₂, x₂) *
              ((channelAPow K hK n t).trans x₂ y * (channelBPow K hK n).trans x₂ y₂)) =
          Pq.pmf 0 * (P₁ 0).pmf (0, t) * (P₂ 0).pmf (u₂, x₂) * (channelAPow K hK n t).trans x₂ y := by
        simp_rw [← mul_assoc]
        rw [← Finset.mul_sum, (channelBPow K hK n).sum_one, mul_one]
      simp_rw [hsumz]
      have hpq : Pq.pmf 0 = 1 := by simp [Pq, ProbDist.uniform]
      dsimp only [P₁, P₂, jointTY, pushAPow, DMC.joint, ProbDist.snd]
      rw [hpq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => by ring
    have hmarg (uq : Fin 2 × Fin 1) : (P_a1.map (fun t => t.2.2)).pmf uq = 1 / 2 := by
      have h1 : (P_a1.map (fun t => t.2.2)).pmf uq = ∑ t, ∑ y, P_a1.pmf (t, y, uq) := by
        simp only [ProbDist.map]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single uq]
        · simp
        · intro uq' _ huq'; simp [huq']
        · simp
      rw [h1]
      simp_rw [hpmf, ← Finset.mul_sum]
      rw [← Fintype.sum_prod_type, (jointTY K hK n PT_unif _).sum_one, mul_one]
    have ha1_split : a1 =
        (mutualInfo (jointTY K hK n PT_unif (witnessP hn1 false)) +
         mutualInfo (jointTY K hK n PT_unif (witnessP hn1 true))) / 2 := by
      dsimp only [a1]
      rw [condMutualInfo_eq_sum_cond P_a1 (fun uq => jointTY K hK n PT_unif (witnessP hn1 (u2Bool uq.1)))]
      · simp_rw [hmarg]
        rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp only [Fin.sum_univ_one]
        have h0 : u2Bool 0 = false := rfl
        have h1 : u2Bool 1 = true := rfl
        rw [h0, h1]
        ring
      · intro uq _ t y
        rw [hmarg uq, hpmf]; field_simp
    -- Now rewrite mutualInfo (jointTY PT_unif P_σ) = (1/2) (D_0(P_σ) + D_1(P_σ)) - D(Pbar_σ ‖ u^{⊗ n})!
    have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := by
      intro h; have := congr_fun h ⟨0, by omega⟩; simp at this
    have hmi_kl (σ : Bool) :
        mutualInfo (jointTY K hK n PT_unif (witnessP hn1 σ)) =
          (klDivergence (pushAPow K hK n (fun _ => false) (witnessP hn1 σ)) (unifEPow n) +
           klDivergence (pushAPow K hK n (fun _ => true) (witnessP hn1 σ)) (unifEPow n)) / 2 -
          klDivergence (jointTY K hK n PT_unif (witnessP hn1 σ)).snd (unifEPow n) := by
      have h1 : shannonEntropy (jointTY K hK n PT_unif (witnessP hn1 σ)).snd =
          (n : ℝ) * log2 4 - klDivergence (jointTY K hK n PT_unif (witnessP hn1 σ)).snd (unifEPow n) := by
        linarith [log2_four_pow_sub_entropy_eq_kl n (jointTY K hK n PT_unif (witnessP hn1 σ)).snd]
      have h2 : shannonEntropy (jointTY K hK n PT_unif (witnessP hn1 σ)) -
          shannonEntropy (jointTY K hK n PT_unif (witnessP hn1 σ)).fst =
          (shannonEntropy (pushAPow K hK n (fun _ => false) (witnessP hn1 σ)) +
           shannonEntropy (pushAPow K hK n (fun _ => true) (witnessP hn1 σ))) / 2 := by
        let Jswap := (jointTY K hK n PT_unif (witnessP hn1 σ)).map Prod.swap
        have hce := condEntropy_eq_sum_cond Jswap (fun t => pushAPow K hK n t (witnessP hn1 σ)) ?_
        · have hsh : shannonEntropy Jswap = shannonEntropy (jointTY K hK n PT_unif (witnessP hn1 σ)) :=
            shannonEntropy_map_injective _ Prod.swap_injective
          have hsnd : Jswap.snd = PT_unif := by
            apply probDist_ext; intro t
            change ∑ y, Jswap.pmf (y, t) = PT_unif.pmf t
            have hpmf' (y : Fin n → AxisSym) : Jswap.pmf (y, t) =
                PT_unif.pmf t * (pushAPow K hK n t (witnessP hn1 σ)).pmf y := by
              simp only [Jswap, ProbDist.map, jointTY]
              rw [Finset.sum_eq_single (t, y)]
              · simp
              · intro ⟨t', y'⟩ _ hne'; simp [Prod.ext_iff]; intro h1 h2; exact (hne' (Prod.ext h2 h1)).elim
              · simp
            simp_rw [hpmf', ← Finset.mul_sum, (pushAPow K hK n t _).sum_one, mul_one]
          have hfst : (jointTY K hK n PT_unif (witnessP hn1 σ)).fst = PT_unif := by
            apply probDist_ext; intro t
            change ∑ y, PT_unif.pmf t * (pushAPow K hK n t (witnessP hn1 σ)).pmf y = PT_unif.pmf t
            rw [← Finset.mul_sum, (pushAPow K hK n t _).sum_one, mul_one]
          unfold condEntropy at hce
          rw [hsh, hsnd] at hce
          rw [hfst, hce]
          have hsub : ∑ t : Fin n → Bool, PT_unif.pmf t * shannonEntropy (pushAPow K hK n t (witnessP hn1 σ)) =
              ∑ t ∈ ({(fun _ => false), (fun _ => true)} : Finset (Fin n → Bool)),
                PT_unif.pmf t * shannonEntropy (pushAPow K hK n t (witnessP hn1 σ)) := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
            have h0 : PT_unif.pmf t = 0 := by simp [PT_unif, ht.1, ht.2]
            simp [h0]
          rw [hsub, Finset.sum_pair hne]
          have hpf : PT_unif.pmf (fun _ => false) = 1 / 2 := by simp [PT_unif]
          have hpt : PT_unif.pmf (fun _ => true) = 1 / 2 := by simp [PT_unif]
          rw [hpf, hpt]; ring
        · intro t ht y
          have hsnd : Jswap.snd.pmf t = PT_unif.pmf t := by
            change ∑ y', Jswap.pmf (y', t) = PT_unif.pmf t
            have hpmf' (y' : Fin n → AxisSym) : Jswap.pmf (y', t) =
                PT_unif.pmf t * (pushAPow K hK n t (witnessP hn1 σ)).pmf y' := by
              simp only [Jswap, ProbDist.map, jointTY]
              rw [Finset.sum_eq_single (t, y')]
              · simp
              · intro ⟨t', y''⟩ _ hne'; simp [Prod.ext_iff]; intro h1 h2; exact (hne' (Prod.ext h2 h1)).elim
              · simp
            simp_rw [hpmf', ← Finset.mul_sum, (pushAPow K hK n t _).sum_one, mul_one]
          have hpmf' : Jswap.pmf (y, t) = PT_unif.pmf t * (pushAPow K hK n t (witnessP hn1 σ)).pmf y := by
            simp only [Jswap, ProbDist.map, jointTY]
            rw [Finset.sum_eq_single (t, y)]
            · simp
            · intro ⟨t', y'⟩ _ hne'; simp [Prod.ext_iff]; intro h1 h2; exact (hne' (Prod.ext h2 h1)).elim
            · simp
          rw [hsnd] at ht ⊢
          rw [hpmf', mul_div_cancel_left₀ _ ht]
      unfold mutualInfo
      linarith [h1, h2,
        log2_four_pow_sub_entropy_eq_kl n (pushAPow K hK n (fun _ => false) (witnessP hn1 σ)),
        log2_four_pow_sub_entropy_eq_kl n (pushAPow K hK n (fun _ => true) (witnessP hn1 σ))]
    rw [ha1_split, hmi_kl false, hmi_kl true]
    have hΔ0_lt : ∀ y, |deltaA K n false y| < 1 := fun y => by
      refine (deltaA_abs_le hK false y).trans_lt ?_
      have h1 : (paramD K * paramRho K) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
      linarith
    have hΔ1_lt : ∀ y, |deltaA K n true y| < 1 := fun y => by
      refine (deltaA_abs_le hK true y).trans_lt ?_
      have h1 : (paramD K * paramRho K) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
      linarith
    have hΔmid_lt : ∀ y, |(deltaA K n false y + deltaA K n true y) / 2| < 1 := fun y => by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have := (abs_add_le (deltaA K n false y) (deltaA K n true y)).trans_lt (add_lt_add (hΔ0_lt y) (hΔ1_lt y))
      linarith
    have h0 := avg_kl_of_sym_density (unifEPow n)
      (pushAPow K hK n (fun _ => false) (witnessP hn1 true))
      (pushAPow K hK n (fun _ => false) (witnessP hn1 false))
      (deltaA K n false) (unifEPow_pos n) hΔ0_lt
      (fun y => by simpa [signBool] using pushAPow_witnessP_pmf hK hn1 false true y)
      (fun y => by
        have := pushAPow_witnessP_pmf hK hn1 false false y
        simp only [signBool, Bool.false_eq_true, ↓reduceIte] at this
        linarith)
    have h1 := avg_kl_of_sym_density (unifEPow n)
      (pushAPow K hK n (fun _ => true) (witnessP hn1 true))
      (pushAPow K hK n (fun _ => true) (witnessP hn1 false))
      (deltaA K n true) (unifEPow_pos n) hΔ1_lt
      (fun y => by simpa [signBool] using pushAPow_witnessP_pmf hK hn1 true true y)
      (fun y => by
        have := pushAPow_witnessP_pmf hK hn1 true false y
        simp only [signBool, Bool.false_eq_true, ↓reduceIte] at this
        linarith)
    have hbar_pmf (σ : Bool) (y : Fin n → AxisSym) :
        (jointTY K hK n PT_unif (witnessP hn1 σ)).snd.pmf y =
          (unifEPow n).pmf y * (1 + signBool σ * ((deltaA K n false y + deltaA K n true y) / 2)) := by
      change ∑ t : Fin n → Bool, PT_unif.pmf t * (pushAPow K hK n t (witnessP hn1 σ)).pmf y = _
      have hsub : ∑ t : Fin n → Bool, PT_unif.pmf t * (pushAPow K hK n t (witnessP hn1 σ)).pmf y =
          ∑ t ∈ ({(fun _ => false), (fun _ => true)} : Finset (Fin n → Bool)),
            PT_unif.pmf t * (pushAPow K hK n t (witnessP hn1 σ)).pmf y := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        have h0' : PT_unif.pmf t = 0 := by simp [PT_unif, ht.1, ht.2]
        simp [h0']
      rw [hsub, Finset.sum_pair hne]
      have hpf : PT_unif.pmf (fun _ => false) = 1 / 2 := by simp [PT_unif]
      have hpt : PT_unif.pmf (fun _ => true) = 1 / 2 := by simp [PT_unif]
      rw [hpf, hpt, pushAPow_witnessP_pmf hK hn1 false σ y, pushAPow_witnessP_pmf hK hn1 true σ y]
      ring
    have hmid := avg_kl_of_sym_density (unifEPow n)
      (jointTY K hK n PT_unif (witnessP hn1 true)).snd
      (jointTY K hK n PT_unif (witnessP hn1 false)).snd
      (fun y => (deltaA K n false y + deltaA K n true y) / 2) (unifEPow_pos n) hΔmid_lt
      (fun y => by simpa [signBool] using hbar_pmf true y)
      (fun y => by
        have := hbar_pmf false y
        simp only [signBool, Bool.false_eq_true, ↓reduceIte] at this
        linarith)
    have hcomb :
        (((klDivergence (pushAPow K hK n (fun _ => false) (witnessP hn1 false)) (unifEPow n) +
           klDivergence (pushAPow K hK n (fun _ => true) (witnessP hn1 false)) (unifEPow n)) / 2 -
          klDivergence (jointTY K hK n PT_unif (witnessP hn1 false)).snd (unifEPow n) +
         ((klDivergence (pushAPow K hK n (fun _ => false) (witnessP hn1 true)) (unifEPow n) +
           klDivergence (pushAPow K hK n (fun _ => true) (witnessP hn1 true)) (unifEPow n)) / 2 -
          klDivergence (jointTY K hK n PT_unif (witnessP hn1 true)).snd (unifEPow n))) / 2) * Real.log 2 =
        (((klDivergence (pushAPow K hK n (fun _ => false) (witnessP hn1 true)) (unifEPow n) +
           klDivergence (pushAPow K hK n (fun _ => false) (witnessP hn1 false)) (unifEPow n)) / 2) * Real.log 2 +
         ((klDivergence (pushAPow K hK n (fun _ => true) (witnessP hn1 true)) (unifEPow n) +
           klDivergence (pushAPow K hK n (fun _ => true) (witnessP hn1 false)) (unifEPow n)) / 2) * Real.log 2) / 2 -
        ((klDivergence (jointTY K hK n PT_unif (witnessP hn1 true)).snd (unifEPow n) +
          klDivergence (jointTY K hK n PT_unif (witnessP hn1 false)).snd (unifEPow n)) / 2) * Real.log 2 := by ring
    rw [hcomb, h0, h1, hmid]
    rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  -- Now prove the analytic lower bound on a1 * log 2 and upper bound on (nC - a - b) * log 2!
  let w := d ^ (2 * n) / (8 * 4 ^ n)
  have hw_pos : 0 < w := by positivity
  -- Lower bound on a1 * log 2 (eq. (18)):
  have ha1_lb : w / 2 * ρ ^ (2 * n) * Real.sin ((n : ℝ) * d / 2) ^ 2 ≤ a1 * Real.log 2 := by
    rw [ha1_nats]
    have hΔ0_lt : ∀ y, |deltaA K n false y| < 1 := fun y => by
      refine (deltaA_abs_le hK false y).trans_lt ?_
      have : (paramD K * paramRho K) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
      linarith
    have hΔ1_lt : ∀ y, |deltaA K n true y| < 1 := fun y => by
      refine (deltaA_abs_le hK true y).trans_lt ?_
      have : (paramD K * paramRho K) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
      linarith
    calc w / 2 * ρ ^ (2 * n) * Real.sin ((n : ℝ) * d / 2) ^ 2
        = (1 / 8 : ℝ) * (4 * w * ρ ^ (2 * n) * Real.sin ((n : ℝ) * d / 2) ^ 2) := by ring
      _ = (1 / 8 : ℝ) * ∑ y : Fin n → AxisSym, (unifEPow n).pmf y *
            (deltaA K n false y - deltaA K n true y) ^ 2 := by rw [deltaA_diff_sq_avg hn1]
      _ = ∑ y : Fin n → AxisSym, (unifEPow n).pmf y * ((deltaA K n false y - deltaA K n true y) ^ 2 / 8) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (symmetricLogTerm_midpoint_gap (hΔ0_lt y) (hΔ1_lt y)) ((unifEPow n).nonneg y)
  have hφ_pos : 0 < (n : ℝ) * d / 2 := by positivity
  have hφ_le : (n : ℝ) * d / 2 ≤ 1 / 400 := by
    have hnK' : (n : ℝ) ≤ K := by exact_mod_cast hnK
    have hKd : (K : ℝ) * d = 1 / (100 * (K : ℝ)) := by
      dsimp [d, paramD]; field_simp [(by linarith : (K : ℝ) ≠ 0)]
    have h1 : (n : ℝ) * d ≤ (K : ℝ) * d := mul_le_mul_of_nonneg_right hnK' hd_pos.le
    have h2 : 1 / (100 * (K : ℝ)) ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hsin_pos : 0 < Real.sin ((n : ℝ) * d / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith [Real.pi_gt_three])
  have ha1_pos : 0 < a1 := by
    have : 0 < w / 2 * ρ ^ (2 * n) * Real.sin ((n : ℝ) * d / 2) ^ 2 := by positivity
    nlinarith
  -- Upper bound on (nC - a - b) * log 2 (eq. (17)) and strict positivity!
  have hloss_eq : ((n : ℝ) * capBits K - a - b) * Real.log 2 =
      (∑ z : Fin n → Option AxisSym, (refVPow n).pmf z * symmetricLogTerm (deltaB K n z)) -
      ((∑ y : Fin n → AxisSym, (unifEPow n).pmf y * symmetricLogTerm (deltaA K n false y)) +
       (∑ y : Fin n → AxisSym, (unifEPow n).pmf y * symmetricLogTerm (deltaA K n true y))) / 2 := by
    have hΔB_lt : ∀ z, |deltaB K n z| < 1 := fun z =>
      (deltaB_abs_le hK z).trans_lt (by have : d ^ n ≤ 1 := pow_le_one₀ hd_pos.le (by linarith); linarith)
    have hΔ0_lt : ∀ y, |deltaA K n false y| < 1 := fun y =>
      (deltaA_abs_le hK false y).trans_lt (by have : (d * ρ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith); linarith)
    have hΔ1_lt : ∀ y, |deltaA K n true y| < 1 := fun y =>
      (deltaA_abs_le hK true y).trans_lt (by have : (d * ρ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith); linarith)
    have hB_avg := avg_kl_of_sym_density (refVPow n)
      (pushBPow K hK n (witnessP hn1 true)) (pushBPow K hK n (witnessP hn1 false))
      (deltaB K n) (refVPow_pos n) hΔB_lt
      (fun z => by simpa [signBool] using pushBPow_witnessP_pmf hK hn1 true z)
      (fun z => by
        have := pushBPow_witnessP_pmf hK hn1 false z
        simp only [signBool, Bool.false_eq_true, ↓reduceIte] at this; linarith)
    have hA0_avg := avg_kl_of_sym_density (unifEPow n)
      (pushAPow K hK n (fun _ => false) (witnessP hn1 true))
      (pushAPow K hK n (fun _ => false) (witnessP hn1 false))
      (deltaA K n false) (unifEPow_pos n) hΔ0_lt
      (fun y => by simpa [signBool] using pushAPow_witnessP_pmf hK hn1 false true y)
      (fun y => by
        have := pushAPow_witnessP_pmf hK hn1 false false y
        simp only [signBool, Bool.false_eq_true, ↓reduceIte] at this; linarith)
    have hA1_avg := avg_kl_of_sym_density (unifEPow n)
      (pushAPow K hK n (fun _ => true) (witnessP hn1 true))
      (pushAPow K hK n (fun _ => true) (witnessP hn1 false))
      (deltaA K n true) (unifEPow_pos n) hΔ1_lt
      (fun y => by simpa [signBool] using pushAPow_witnessP_pmf hK hn1 true true y)
      (fun y => by
        have := pushAPow_witnessP_pmf hK hn1 true false y
        simp only [signBool, Bool.false_eq_true, ↓reduceIte] at this; linarith)
    have hab : (n : ℝ) * capBits K - a - b = (n : ℝ) * capBits K - b1 - c2 := by dsimp [a, b]; ring
    rw [hab, hb1_eq, hc2_eq]
    linarith [hB_avg, hA0_avg, hA1_avg]
  have hloss_ub : ((n : ℝ) * capBits K - a - b) * Real.log 2 ≤ w / 2 * (1 - ρ ^ (2 * n) + d ^ (2 * n)) := by
    rw [hloss_eq]
    have hB_ub : ∑ z : Fin n → Option AxisSym, (refVPow n).pmf z * symmetricLogTerm (deltaB K n z) ≤
        ((1 + d ^ (2 * n)) / 2) * w := by
      calc ∑ z, (refVPow n).pmf z * symmetricLogTerm (deltaB K n z)
          ≤ ∑ z, (refVPow n).pmf z * (((1 + d ^ (2 * n)) / 2) * (deltaB K n z) ^ 2) := by
            refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ((refVPow n).nonneg z)
            have habs : |deltaB K n z| ≤ d ^ n / 2 := deltaB_abs_le hK z
            have hd_n : d ^ n ≤ 1 := pow_le_one₀ hd_pos.le (by linarith)
            have hlt1 : |deltaB K n z| < 1 := habs.trans_lt (by linarith)
            have hsq : (deltaB K n z) ^ 2 ≤ d ^ (2 * n) / 4 := by
              have h1 : (deltaB K n z) ^ 2 ≤ (d ^ n / 2) ^ 2 := by
                nlinarith [sq_abs (deltaB K n z), abs_nonneg (deltaB K n z)]
              have h2 : (d ^ n / 2) ^ 2 = d ^ (2 * n) / 4 := by
                rw [div_pow, ← pow_mul, mul_comm n 2]; norm_num
              linarith
            have h1msq : 1 / 2 ≤ 1 - (deltaB K n z) ^ 2 := by
              have : d ^ (2 * n) ≤ 1 := pow_le_one₀ hd_pos.le (by linarith)
              linarith
            have hub := (symmetricLogTerm_bounds hlt1).2
            have hq : (deltaB K n z) ^ 4 / (12 * (1 - (deltaB K n z) ^ 2)) ≤
                (d ^ (2 * n) / 2) * (deltaB K n z) ^ 2 := by
              have h1 : (deltaB K n z) ^ 4 / (12 * (1 - (deltaB K n z) ^ 2)) ≤
                  (deltaB K n z) ^ 4 / 6 :=
                div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
              have h2 : (deltaB K n z) ^ 4 = (deltaB K n z) ^ 2 * (deltaB K n z) ^ 2 := by ring
              nlinarith [sq_nonneg (deltaB K n z)]
            linarith
        _ = ((1 + d ^ (2 * n)) / 2) * ∑ z, (refVPow n).pmf z * (deltaB K n z) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
        _ = ((1 + d ^ (2 * n)) / 2) * w := by rw [deltaB_sq_avg hn1]
    have hA_lb (b' : Bool) : w / 2 * ρ ^ (2 * n) ≤
        ∑ y : Fin n → AxisSym, (unifEPow n).pmf y * symmetricLogTerm (deltaA K n b' y) := by
      calc w / 2 * ρ ^ (2 * n)
          = (1 / 2 : ℝ) * ∑ y, (unifEPow n).pmf y * (deltaA K n b' y) ^ 2 := by
            rw [deltaA_sq_avg hn1 b']; ring
        _ = ∑ y, (unifEPow n).pmf y * ((deltaA K n b' y) ^ 2 / 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ((unifEPow n).nonneg y)
      have hlt1 : |deltaA K n b' y| < 1 := (deltaA_abs_le hK b' y).trans_lt
        (by have : (d * ρ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith); linarith)
      linarith [(symmetricLogTerm_bounds hlt1).1, pow_nonneg (sq_nonneg (deltaA K n b' y)) 2]
    linarith [hB_ub, hA_lb false, hA_lb true]
  -- Strict positivity of nC - a - b (using a1 > 0 and converse bound? Even simpler: Lemma 2, or direct!).
  -- Direct: g(Δ_B) ≥ Δ_B²/2 ⇒ E[g(Δ_B)] ≥ w/2, while g(Δ_A) ≤ ((1+(dρ)^{2n})/2) Δ_A² ≤ ((1+d²)/2) Δ_A²,
  -- and (1/2) * (1 - (1 + d²) * ρ^{2n}) > 0 because ρ² = 1 - d² and n ≥ 2 ⇒ (1+d²)(1-d²)^n ≤ (1-d⁴) < 1!
  have hloss_pos : 0 < (n : ℝ) * capBits K - a - b := by
    have hB_lb : w / 2 ≤ ∑ z : Fin n → Option AxisSym, (refVPow n).pmf z * symmetricLogTerm (deltaB K n z) := by
      calc w / 2 = (∑ z, (refVPow n).pmf z * (deltaB K n z) ^ 2) / 2 := by
            rw [deltaB_sq_avg hn1]
        _ = ∑ z, (refVPow n).pmf z * ((deltaB K n z) ^ 2 / 2) := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun z _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ((refVPow n).nonneg z)
      have hlt1 : |deltaB K n z| < 1 := (deltaB_abs_le hK z).trans_lt
        (by have : d ^ n ≤ 1 := pow_le_one₀ hd_pos.le (by linarith); linarith)
      linarith [(symmetricLogTerm_bounds hlt1).1, pow_nonneg (sq_nonneg (deltaB K n z)) 2]
    have hA_ub (b' : Bool) :
        ∑ y : Fin n → AxisSym, (unifEPow n).pmf y * symmetricLogTerm (deltaA K n b' y) ≤
          ((1 + d ^ 2) / 2) * (w * ρ ^ (2 * n)) := by
      calc ∑ y, (unifEPow n).pmf y * symmetricLogTerm (deltaA K n b' y)
          ≤ ∑ y, (unifEPow n).pmf y * (((1 + d ^ 2) / 2) * (deltaA K n b' y) ^ 2) := by
            refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ((unifEPow n).nonneg y)
            have habs : |deltaA K n b' y| ≤ (d * ρ) ^ n / 2 := deltaA_abs_le hK b' y
            have hdr : (d * ρ) ^ n ≤ d := by
              have h1 : d * ρ ≤ d := by nlinarith only [hd_pos, hρ_le]
              have h2 : (d * ρ) ^ n ≤ d ^ n := pow_le_pow_left₀ (mul_nonneg hd_pos.le hρ_pos.le) h1 n
              have h3 : d ^ n ≤ d ^ 1 := pow_le_pow_of_le_one hd_pos.le (by linarith only [hd_le]) hn1
              linarith only [h2, h3, pow_one d]
            have hlt1 : |deltaA K n b' y| < 1 := habs.trans_lt (by linarith only [hdr, hd_le])
            have hsq : (deltaA K n b' y) ^ 2 ≤ d ^ 2 / 4 := by
              have h1 : |deltaA K n b' y| ≤ d / 2 := by linarith only [habs, hdr]
              nlinarith only [h1, sq_abs (deltaA K n b' y), abs_nonneg (deltaA K n b' y), hd_pos]
            have h1msq : 1 / 2 ≤ 1 - (deltaA K n b' y) ^ 2 := by
              linarith only [hsq, paramD_sq_le_half hK]
            have hub := (symmetricLogTerm_bounds hlt1).2
            have hq : (deltaA K n b' y) ^ 4 / (12 * (1 - (deltaA K n b' y) ^ 2)) ≤
                (d ^ 2 / 2) * (deltaA K n b' y) ^ 2 := by
              have h1 : (deltaA K n b' y) ^ 4 / (12 * (1 - (deltaA K n b' y) ^ 2)) ≤
                  (deltaA K n b' y) ^ 4 / 6 :=
                div_le_div_of_nonneg_left (by positivity)
                  (by norm_num) (by linarith only [h1msq])
              have h2 : (deltaA K n b' y) ^ 4 = (deltaA K n b' y) ^ 2 * (deltaA K n b' y) ^ 2 := by ring
              nlinarith only [h1, h2, hsq, sq_nonneg (deltaA K n b' y)]
            linarith only [hub, hq]
        _ = ((1 + d ^ 2) / 2) * ∑ y, (unifEPow n).pmf y * (deltaA K n b' y) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        _ = ((1 + d ^ 2) / 2) * (w * ρ ^ (2 * n)) := by rw [deltaA_sq_avg hn1 b']
    have hρ2n : ρ ^ (2 * n) ≤ (1 - d ^ 2) ^ 2 := by
      have h1 : ρ ^ (2 * n) = (1 - d ^ 2) ^ n := by rw [pow_mul, hρ_sq]
      rw [h1]
      exact pow_le_pow_of_le_one (by linarith only [paramD_sq_le_half hK]) (by linarith only [sq_nonneg d]) hn2
    have hstrict : (1 + d ^ 2) * ρ ^ (2 * n) < 1 := by
      have h1 : (1 + d ^ 2) * (1 - d ^ 2) ^ 2 = (1 - d ^ 4) * (1 - d ^ 2) := by ring
      have h2 : (1 + d ^ 2) * ρ ^ (2 * n) ≤ (1 + d ^ 2) * (1 - d ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hρ2n (by positivity)
      have h3 : (1 - d ^ 4) * (1 - d ^ 2) < 1 := by
        have hd4 : 0 < d ^ 4 := pow_pos hd_pos 4
        have hd2 : 0 < d ^ 2 := pow_pos hd_pos 2
        nlinarith only [hd4, hd2, paramD_sq_le_half hK]
      linarith only [h1, h2, h3]
    have hnats_pos : 0 < ((n : ℝ) * capBits K - a - b) * Real.log 2 := by
      rw [hloss_eq]
      have hA_avg_ub : ((∑ y, (unifEPow n).pmf y * symmetricLogTerm (deltaA K n false y)) +
          (∑ y, (unifEPow n).pmf y * symmetricLogTerm (deltaA K n true y))) / 2 ≤
          ((1 + d ^ 2) / 2) * (w * ρ ^ (2 * n)) := by linarith only [hA_ub false, hA_ub true]
      nlinarith only [hB_lb, hA_avg_ub, hstrict, hw_pos]
    nlinarith only [hnats_pos, hlog2_pos]
  -- Strict positivity of b (since c2 > 0 and b = b1 - a1 + c2 ≥ c2)!
  have hb_pos : 0 < b := by
    have hb1_ge_a1 : a1 ≤ b1 := by
      -- b1 - a1 = I(U₂; Y^n | Q) ≥ 0, or directly from b1_eq vs a1_nats!
      have hΔ0_lt : ∀ y, |deltaA K n false y| < 1 := fun y =>
        (deltaA_abs_le hK false y).trans_lt (by have : (d * ρ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith); linarith)
      have hΔ1_lt : ∀ y, |deltaA K n true y| < 1 := fun y =>
        (deltaA_abs_le hK true y).trans_lt (by have : (d * ρ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith); linarith)
      have hA0_avg := avg_kl_of_sym_density (unifEPow n)
        (pushAPow K hK n (fun _ => false) (witnessP hn1 true))
        (pushAPow K hK n (fun _ => false) (witnessP hn1 false))
        (deltaA K n false) (unifEPow_pos n) hΔ0_lt
        (fun y => by simpa [signBool] using pushAPow_witnessP_pmf hK hn1 false true y)
        (fun y => by
          have := pushAPow_witnessP_pmf hK hn1 false false y
          simp only [signBool, Bool.false_eq_true, ↓reduceIte] at this; linarith)
      have hA1_avg := avg_kl_of_sym_density (unifEPow n)
        (pushAPow K hK n (fun _ => true) (witnessP hn1 true))
        (pushAPow K hK n (fun _ => true) (witnessP hn1 false))
        (deltaA K n true) (unifEPow_pos n) hΔ1_lt
        (fun y => by simpa [signBool] using pushAPow_witnessP_pmf hK hn1 true true y)
        (fun y => by
          have := pushAPow_witnessP_pmf hK hn1 true false y
          simp only [signBool, Bool.false_eq_true, ↓reduceIte] at this; linarith)
      have hb1_nats : b1 * Real.log 2 =
          ∑ y : Fin n → AxisSym, (unifEPow n).pmf y *
            ((symmetricLogTerm (deltaA K n false y) + symmetricLogTerm (deltaA K n true y)) / 2) := by
        rw [hb1_eq]
        have : ((klDivergence (pushAPow K hK n (fun _ => false) (witnessP hn1 false)) (unifEPow n) +
              klDivergence (pushAPow K hK n (fun _ => false) (witnessP hn1 true)) (unifEPow n)) / 2 +
            (klDivergence (pushAPow K hK n (fun _ => true) (witnessP hn1 false)) (unifEPow n) +
              klDivergence (pushAPow K hK n (fun _ => true) (witnessP hn1 true)) (unifEPow n)) / 2) / 2 * Real.log 2 =
            (((klDivergence (pushAPow K hK n (fun _ => false) (witnessP hn1 true)) (unifEPow n) +
                klDivergence (pushAPow K hK n (fun _ => false) (witnessP hn1 false)) (unifEPow n)) / 2) * Real.log 2 +
             ((klDivergence (pushAPow K hK n (fun _ => true) (witnessP hn1 true)) (unifEPow n) +
                klDivergence (pushAPow K hK n (fun _ => true) (witnessP hn1 false)) (unifEPow n)) / 2) * Real.log 2) / 2 := by ring
        rw [this, hA0_avg, hA1_avg, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hdiff_nn : 0 ≤ (b1 - a1) * Real.log 2 := by
        rw [sub_mul, hb1_nats, ha1_nats, ← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun y _ => ?_
        have hlt1 : |(deltaA K n false y + deltaA K n true y) / 2| < 1 := by
          rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
          linarith [(abs_add_le (deltaA K n false y) (deltaA K n true y)).trans_lt (add_lt_add (hΔ0_lt y) (hΔ1_lt y))]
        have hg_nn : 0 ≤ symmetricLogTerm ((deltaA K n false y + deltaA K n true y) / 2) := by
          linarith [(symmetricLogTerm_bounds hlt1).1, sq_nonneg ((deltaA K n false y + deltaA K n true y) / 2),
            pow_nonneg (sq_nonneg ((deltaA K n false y + deltaA K n true y) / 2)) 2]
        have hsimp : (unifEPow n).pmf y * ((symmetricLogTerm (deltaA K n false y) + symmetricLogTerm (deltaA K n true y)) / 2) -
            (unifEPow n).pmf y * ((symmetricLogTerm (deltaA K n false y) + symmetricLogTerm (deltaA K n true y)) / 2 -
              symmetricLogTerm ((deltaA K n false y + deltaA K n true y) / 2)) =
            (unifEPow n).pmf y * symmetricLogTerm ((deltaA K n false y + deltaA K n true y) / 2) := by ring
        rw [hsimp]
        exact mul_nonneg ((unifEPow n).nonneg y) hg_nn
      nlinarith
    have hc2_pos : 0 < c2 := by
      have hB_avg := avg_kl_of_sym_density (refVPow n)
        (pushBPow K hK n (witnessP hn1 true)) (pushBPow K hK n (witnessP hn1 false))
        (deltaB K n) (refVPow_pos n)
        (fun z => (deltaB_abs_le hK z).trans_lt (by have : d ^ n ≤ 1 := pow_le_one₀ hd_pos.le (by linarith); linarith))
        (fun z => by simpa [signBool] using pushBPow_witnessP_pmf hK hn1 true z)
        (fun z => by
          have := pushBPow_witnessP_pmf hK hn1 false z
          simp only [signBool, Bool.false_eq_true, ↓reduceIte] at this; linarith)
      have hB_ub : ∑ z : Fin n → Option AxisSym, (refVPow n).pmf z * symmetricLogTerm (deltaB K n z) ≤ w := by
        calc ∑ z, (refVPow n).pmf z * symmetricLogTerm (deltaB K n z)
            ≤ ∑ z, (refVPow n).pmf z * (deltaB K n z) ^ 2 := by
              refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ((refVPow n).nonneg z)
              have habs := deltaB_abs_le hK z
              have hd_n : d ^ n ≤ 1 := pow_le_one₀ hd_pos.le (by linarith)
              have hlt1 : |deltaB K n z| < 1 := habs.trans_lt (by linarith)
              have hsq : (deltaB K n z) ^ 2 ≤ 1 / 4 := by
                nlinarith [sq_abs (deltaB K n z), abs_nonneg (deltaB K n z)]
              have hub := (symmetricLogTerm_bounds hlt1).2
              have hq : (deltaB K n z) ^ 4 / (12 * (1 - (deltaB K n z) ^ 2)) ≤ (deltaB K n z) ^ 2 / 2 := by
                have h1 : (deltaB K n z) ^ 4 / (12 * (1 - (deltaB K n z) ^ 2)) ≤ (deltaB K n z) ^ 4 / 6 :=
                  div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
                have h2 : (deltaB K n z) ^ 4 = (deltaB K n z) ^ 2 * (deltaB K n z) ^ 2 := by ring
                nlinarith [sq_nonneg (deltaB K n z)]
              linarith
          _ = w := deltaB_sq_avg hn1
      have hC_lb : d ^ 2 / 4 ≤ capNats K := by
        unfold capNats
        have hlt1 : |2 * d| < 1 := by rw [abs_of_pos (mul_pos two_pos hd_pos)]; exact two_paramD_lt_one hK
        linarith [(symmetricLogTerm_bounds hlt1).1, pow_nonneg (sq_nonneg (2 * d)) 2]
      have hw_lt : w < (n : ℝ) * capNats K := by
        have hdn : d ^ (2 * n) ≤ d ^ 2 := pow_le_pow_of_le_one hd_pos.le (by linarith) (by omega)
        have h4n : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
        have hw1 : w ≤ d ^ 2 / 8 := by
          dsimp [w]
          exact div_le_div₀ (by positivity) hdn (by norm_num) (by linarith)
        have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        nlinarith [pow_pos hd_pos 2]
      have hc2_nats : c2 * Real.log 2 = (n : ℝ) * capNats K -
          ∑ z : Fin n → Option AxisSym, (refVPow n).pmf z * symmetricLogTerm (deltaB K n z) := by
        rw [hc2_eq, sub_mul]
        have h1 : (n : ℝ) * capBits K * Real.log 2 = (n : ℝ) * capNats K := by
          unfold capBits; field_simp [hlog2_pos.ne']
        linarith [h1, hB_avg]
      nlinarith
    dsimp [b]; linarith
  -- Verify all 7 HK inequalities at (a, b)!
  have hab_mem : (a, b) ∈ hanKobayashiRegion (icPower W n) := by
    refine ⟨ha1_pos.le, hb_pos.le, 1, 1, 2, Pq, P₁, P₂, ?_⟩
    dsimp only
    change a ≤ a1 ∧ b ≤ a2 ∧ a + b ≤ b1 + c2 ∧ a + b ≤ c1 + b2 ∧
      a + b ≤ d1 + d2 ∧ 2 * a + b ≤ b1 + c1 + d2 ∧ a + 2 * b ≤ b2 + c2 + d1
    have hab_eq : a + b = b1 + c2 := by dsimp [a, b]; ring
    have hlt_nC : a + b < (n : ℝ) * capBits K := by linarith
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ha2_eq]; linarith
    · linarith
    · rw [hc1_eq, hb2_eq, ha2_eq]; linarith
    · rw [hd1_eq, hd2_eq]; linarith
    · rw [hc1_eq, hd2_eq]; linarith
    · rw [hb2_eq, ha2_eq, hd1_eq]; linarith
  -- Verify operational achievability `(a / n, b / n) ∈ icCapacityRegion W` via superposition
  -- coding with sequential successive-cancellation decoding at both receivers!
  have hab_cap : (a / (n : ℝ), b / (n : ℝ)) ∈ icCapacityRegion W := by
    let Jsup := icSupJoint (icPower W n) PT_unif (P₂ 0)
    let eJ : ((Fin n → Bool) × (Fin 2 × (Fin n → AxisSym)) ×
        ((Fin n → AxisSym) × (Fin n → Option AxisSym))) ≃
        (Fin 1 × (Fin 1 × (Fin n → Bool)) × (Fin 2 × (Fin n → AxisSym)) ×
        ((Fin n → AxisSym) × (Fin n → Option AxisSym))) :=
      { toFun := fun z => (0, (0, z.1), z.2.1, z.2.2)
        invFun := fun t => (t.2.1.2, t.2.2.1, t.2.2.2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨q, ⟨u₁, t⟩, us, yz⟩ => by fin_cases q; fin_cases u₁; rfl }
    have hJ_eq : J = Jsup.map eJ := by
      apply probDist_ext; intro t
      rcases t with ⟨q, ⟨u₁, x₁⟩, us, yz⟩
      fin_cases q; fin_cases u₁
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (x₁, us, yz)]
      · simp only [eJ, Equiv.coe_fn_mk, J, Jsup, icSupJoint, Pq, P₁, ProbDist.uniform]
        simp
      · intro z _ hz
        rw [if_neg]; intro heq
        apply hz
        have := congr_arg eJ.symm heq
        simpa [eJ] using this
      · intro h; exact (h (Finset.mem_univ _)).elim
    have ha1_sup : a1 = condMutualInfo (Jsup.map (fun z => (z.1, z.2.2.1, z.2.1.1))) := by
      let e : Fin 2 ≃ (Fin 2 × Fin 1) :=
        { toFun := fun u => (u, 0), invFun := fun p => p.1
          left_inv := fun _ => rfl, right_inv := fun ⟨_, q⟩ => by fin_cases q; rfl }
      dsimp only [a1]
      rw [hJ_eq, map_comp_eq]
      have hmap : Jsup.map ((fun t => (t.2.1.2, t.2.2.2.1, (t.2.2.1.1, t.1))) ∘ eJ) =
          (Jsup.map (fun z => (z.1, z.2.2.1, z.2.1.1))).map (fun p => (p.1, p.2.1, e p.2.2)) := by
        rw [map_comp_eq]; rfl
      rw [hmap]
      exact condMutualInfo_map_cond_equiv e _
    have hc2_sup : c2 = condMutualInfo (Jsup.map (fun z => (z.2.1.2, z.2.2.2, z.2.1.1))) := by
      let e : Fin 2 ≃ (Fin 1 × Fin 2 × Fin 1) :=
        { toFun := fun u => (0, u, 0), invFun := fun p => p.2.1
          left_inv := fun _ => rfl, right_inv := fun ⟨u₁, _, q⟩ => by fin_cases u₁; fin_cases q; rfl }
      dsimp only [c2]
      rw [hJ_eq, map_comp_eq]
      have hmap : Jsup.map ((fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.2.2.1.1, t.1))) ∘ eJ) =
          (Jsup.map (fun z => (z.2.1.2, z.2.2.2, z.2.1.1))).map (fun p => (p.1, p.2.1, e p.2.2)) := by
        rw [map_comp_eq]; rfl
      rw [hmap]
      exact condMutualInfo_map_cond_equiv e _
    have hb1_sup : b1 = mutualInfo (Jsup.map (fun z => ((z.1, z.2.1.1), z.2.2.1))) := by
      dsimp only [b1]
      rw [hJ_eq, map_comp_eq]
      have hmap : Jsup.map ((fun t => ((t.2.1.2, t.2.2.1.1), t.2.2.2.1, t.1)) ∘ eJ) =
          (Jsup.map (fun z => ((z.1, z.2.1.1), z.2.2.1))).map (fun p => (p.1, p.2, (0 : Fin 1))) := by
        rw [map_comp_eq]; rfl
      rw [hmap]
      exact condMutualInfo_map_subsingleton _ 0
    have ha2_sup : a2 = mutualInfo (Jsup.map (fun z => (z.2.1.2, z.2.2.2))) := by
      dsimp only [a2]
      rw [hJ_eq, map_comp_eq]
      have hmap : Jsup.map ((fun t => (t.2.2.1.2, t.2.2.2.2, (t.2.1.1, t.1))) ∘ eJ) =
          (Jsup.map (fun z => (z.2.1.2, z.2.2.2))).map (fun p => (p.1, p.2, ((0 : Fin 1), (0 : Fin 1)))) := by
        rw [map_comp_eq]; rfl
      rw [hmap]
      exact condMutualInfo_map_subsingleton _ (0, 0)
    have hR2c_eq : b1 - a1 = mutualInfo (Jsup.map (fun z => (z.2.1.1, z.2.2.1))) := by
      have hch := mutualInfo_pair_eq_add_condMutualInfo (Jsup.map (fun z => (z.1, z.2.2.1, z.2.1.1)))
      simp only [map_comp_eq, Function.comp_def] at hch
      linarith [hb1_sup, ha1_sup, hch]
    have hR2c_lt_Z : b1 - a1 < mutualInfo (Jsup.map (fun z => (z.2.1.1, z.2.2.2))) := by
      have hch1 := mutualInfo_pair_eq_add_condMutualInfo (Jsup.map (fun z => (z.2.1.2, z.2.2.2, z.2.1.1)))
      have hch2 := mutualInfo_pair_eq_add_condMutualInfo (Jsup.map (fun z => (z.2.1.1, z.2.2.2, z.2.1.2)))
      simp only [map_comp_eq, Function.comp_def] at hch1 hch2
      have hmi_eq : mutualInfo (Jsup.map (fun z => ((z.2.1.2, z.2.1.1), z.2.2.2))) =
          mutualInfo (Jsup.map (fun z => ((z.2.1.1, z.2.1.2), z.2.2.2))) := by
        unfold mutualInfo
        rw [map_fst_eq, map_snd_eq, map_fst_eq, map_snd_eq]
        have h1 : Jsup.map (fun z => (z.2.1.2, z.2.1.1)) =
            (Jsup.map (fun z => (z.2.1.1, z.2.1.2))).map Prod.swap := by
          rw [map_comp_eq]; rfl
        have h3 : Jsup.map (fun z => ((z.2.1.2, z.2.1.1), z.2.2.2)) =
            (Jsup.map (fun z => ((z.2.1.1, z.2.1.2), z.2.2.2))).map (fun p => (Prod.swap p.1, p.2)) := by
          rw [map_comp_eq]; rfl
        rw [h1, h3,
          shannonEntropy_map_injective _ Prod.swap_injective,
          shannonEntropy_map_injective _ (fun p₁ p₂ h => Prod.ext (Prod.swap_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)]
      have hcmi_nn : 0 ≤ condMutualInfo (Jsup.map (fun z => (z.2.1.1, z.2.2.2, z.2.1.2))) :=
        condMutualInfo_nonneg _
      have hlt_nC : b1 + c2 < (n : ℝ) * capBits K := by
        have : (n : ℝ) * capBits K - a - b = (n : ℝ) * capBits K - b1 - c2 := by dsimp [a, b]; ring
        linarith
      linarith [hch1, hch2, hmi_eq, hcmi_nn, ha2_sup, ha2_eq, hc2_sup, ha1_pos]
    have hmem := ic_superposition_sequential_mem_icCapacityRegion W hn1 PT_unif (P₂ 0)
      (R₁ := a1) (R₂c := b1 - a1) (R₂p := c2)
      ha1_pos.le (by rw [hR2c_eq]; exact mutualInfo_nonneg _)
      (by rw [hc2_sup]; exact condMutualInfo_nonneg _)
      (by rw [← ha1_sup]) (by rw [← hR2c_eq]) hR2c_lt_Z.le (by rw [← hc2_sup])
    have hb_eq : (b1 - a1) + c2 = b := by dsimp [b]; ring
    rw [hb_eq] at hmem
    exact hmem
  -- Verify the strict slope inequality (eq. (6))!
  have hslope : ((n : ℝ) / 4) * (1 - 1 / (10 * (K : ℝ))) * ((n : ℝ) * capBits K - a - b) < a :=
    witness_slope_lt hK hn2 hnK ha1_lb hloss_ub
  -- Return R = (a / n, b / n)!
  refine ⟨(a / (n : ℝ), b / (n : ℝ)), ?_, hab_cap, div_pos ha1_pos hn_pos, div_pos hb_pos hn_pos, ?_, ?_⟩
  · refine subset_closure ?_
    show ((n : ℝ) * (a / (n : ℝ)), (n : ℝ) * (b / (n : ℝ))) ∈ hanKobayashiRegion (icPower W n)
    rw [mul_div_cancel₀ _ hn_pos.ne', mul_div_cancel₀ _ hn_pos.ne']
    exact hab_mem
  · have : capBits K - a / (n : ℝ) - b / (n : ℝ) = ((n : ℝ) * capBits K - a - b) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [this]; exact div_pos hloss_pos hn_pos
  · have : capBits K - a / (n : ℝ) - b / (n : ℝ) = ((n : ℝ) * capBits K - a - b) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [this]
    have hdiv := div_lt_div_of_pos_right hslope hn_pos
    linarith [show ((n : ℝ) / 4) * (1 - 1 / (10 * (K : ℝ))) * ((n : ℝ) * capBits K - a - b) / (n : ℝ) =
        ((n : ℝ) / 4) * (1 - 1 / (10 * (K : ℝ))) * (((n : ℝ) * capBits K - a - b) / (n : ℝ)) by ring]

/-! ### 6. Corollary 1 (`cor:no-uniform-depth`) -/

/-- **Corollary 1 (`cor:no-uniform-depth`)**:
    For every `K ≥ 2` and every `2 ≤ n ≤ K`,
      `H_n(W^{(K)}) ⊄ closure (convexHull ℝ (⋃ k ∈ Icc 1 (n - 1), H_k(W^{(K)})))`.
    In particular, for any capacity-region map `C` with `H_n(W^{(K)}) ⊆ C(W^{(K)})`,
    `C(W^{(K)}) ≠ H_k(W^{(K)})` for all `1 ≤ k ≤ K - 1`. -/
theorem cor_no_uniform_depth {K n : ℕ} (hK : 2 ≤ K) (hn2 : 2 ≤ n) (hnK : n ≤ K) :
    ¬ (hanKobayashiKLetterRegion n (rotatingZChannel K hK) ⊆
        closure (convexHull ℝ (⋃ k ∈ Icc 1 (n - 1),
          hanKobayashiKLetterRegion k (rotatingZChannel K hK)))) := by
  intro hsub
  obtain ⟨R, hR_mem, _, _, _, hloss_pos, hR_gt⟩ := thm_unbounded_depth_witness hK hn2 hnK
  let slope := (((n - 1 : ℕ) : ℝ) / 4) * (1 + 1 / (10 * (K : ℝ)))
  let H : Set (ℝ × ℝ) := { p | p.1 ≤ slope * (capBits K - p.1 - p.2) }
  have hH_closed : IsClosed H :=
    isClosed_le continuous_fst (continuous_const.mul
      ((continuous_const.sub continuous_fst).sub continuous_snd))
  have hH_convex : Convex ℝ H := by
    intro p hp q hq a b ha hb hab
    change a * p.1 + b * q.1 ≤ slope * (capBits K - (a * p.1 + b * q.1) - (a * p.2 + b * q.2))
    have h1 : a * p.1 ≤ a * (slope * (capBits K - p.1 - p.2)) := mul_le_mul_of_nonneg_left hp ha
    have h2 : b * q.1 ≤ b * (slope * (capBits K - q.1 - q.2)) := mul_le_mul_of_nonneg_left hq hb
    have h3 : a * (slope * (capBits K - p.1 - p.2)) + b * (slope * (capBits K - q.1 - q.2)) =
        slope * ((a + b) * capBits K - (a * p.1 + b * q.1) - (a * p.2 + b * q.2)) := by ring
    rw [hab, one_mul] at h3
    linarith
  have hunion_sub : (⋃ k ∈ Icc 1 (n - 1), hanKobayashiKLetterRegion k (rotatingZChannel K hK)) ⊆ H := by
    refine iUnion₂_subset fun k hk p hp => ?_
    have hconv := thm_unbounded_depth_converse hK hk.1 (hk.2.trans (by omega)) hp
    change p.1 ≤ slope * (capBits K - p.1 - p.2)
    have hk_le : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hk.2
    have h1p : 0 ≤ 1 + 1 / (10 * (K : ℝ)) := by positivity
    refine hconv.2.trans ?_
    apply mul_le_mul_of_nonneg_right _ (by linarith [hconv.1])
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk_le (by norm_num)) h1p
  have hR_in_H : R ∈ H :=
    closure_minimal (convexHull_min hunion_sub hH_convex) hH_closed (hsub hR_mem)
  -- Contradiction: slope < (n / 4) * (1 - 1 / (10 * K))!
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hn' : (n : ℝ) ≤ K := by exact_mod_cast hnK
  have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
  have hgap : slope < ((n : ℝ) / 4) * (1 - 1 / (10 * (K : ℝ))) := by
    dsimp only [slope]
    rw [hnm1]
    have hdiff : ((n : ℝ) * (1 - 1 / (10 * (K : ℝ)))) -
        (((n : ℝ) - 1) * (1 + 1 / (10 * (K : ℝ)))) =
        1 - (2 * (n : ℝ) - 1) / (10 * (K : ℝ)) := by ring
    have hpos : 0 < 1 - (2 * (n : ℝ) - 1) / (10 * (K : ℝ)) := by
      have : (2 * (n : ℝ) - 1) / (10 * (K : ℝ)) ≤ (2 * (K : ℝ) - 1) / (10 * (K : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have : (2 * (K : ℝ) - 1) / (10 * (K : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      linarith
    linarith
  have hle : R.1 ≤ slope * (capBits K - R.1 - R.2) := hR_in_H
  have hlt : slope * (capBits K - R.1 - R.2) <
      ((n : ℝ) / 4) * (1 - 1 / (10 * (K : ℝ))) * (capBits K - R.1 - R.2) :=
    mul_lt_mul_of_pos_right hgap hloss_pos
  linarith

/-- Consequence of Corollary 1: for any `C` satisfying `H_K(W^{(K)}) ⊆ C(W^{(K)})`,
    `C(W^{(K)}) ≠ H_k(W^{(K)})` for every `1 ≤ k ≤ K - 1`. -/
theorem cor_no_uniform_depth_neq {K k : ℕ} (hK : 2 ≤ K) (hk1 : 1 ≤ k) (hkK : k ≤ K - 1)
    (C : InterferenceChannel Bool AxisSym AxisSym (Option AxisSym) → Set (ℝ × ℝ))
    (hH_sub_C : hanKobayashiKLetterRegion K (rotatingZChannel K hK) ⊆ C (rotatingZChannel K hK)) :
    C (rotatingZChannel K hK) ≠ hanKobayashiKLetterRegion k (rotatingZChannel K hK) := by
  intro heq
  apply cor_no_uniform_depth hK hK le_rfl
  intro R hR
  have hRk : R ∈ hanKobayashiKLetterRegion k (rotatingZChannel K hK) := heq ▸ hH_sub_C hR
  exact subset_closure (subset_convexHull ℝ _ (mem_iUnion₂.mpr ⟨k, ⟨hk1, hkK⟩, hRk⟩))

/-- Unconditional operational consequence of Corollary 1 (with no external `H_K ⊆ C` hypothesis):
    `icCapacityRegion (rotatingZChannel K hK) ≠ H_k(rotatingZChannel K hK)` for all `1 ≤ k ≤ K - 1`. -/
theorem cor_no_uniform_depth_icCapacityRegion {K k : ℕ} (hK : 2 ≤ K) (hk1 : 1 ≤ k) (hkK : k ≤ K - 1) :
    icCapacityRegion (rotatingZChannel K hK) ≠ hanKobayashiKLetterRegion k (rotatingZChannel K hK) := by
  intro heq
  obtain ⟨R, _, hR_cap, _, _, hloss_pos, hR_gt⟩ := thm_unbounded_depth_witness hK hK le_rfl
  have hRk : R ∈ hanKobayashiKLetterRegion k (rotatingZChannel K hK) := heq ▸ hR_cap
  have hconv := thm_unbounded_depth_converse hK hk1 (hkK.trans (by omega)) hRk
  have hk_le : (k : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast hkK
  have hKm1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := Nat.cast_sub (by omega)
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h1p : 0 ≤ 1 + 1 / (10 * (K : ℝ)) := by positivity
  have hgap : ((k : ℝ) / 4) * (1 + 1 / (10 * (K : ℝ))) <
      ((K : ℝ) / 4) * (1 - 1 / (10 * (K : ℝ))) := by
    have hle1 : ((k : ℝ) / 4) * (1 + 1 / (10 * (K : ℝ))) ≤
        (((K : ℝ) - 1) / 4) * (1 + 1 / (10 * (K : ℝ))) := by
      rw [← hKm1]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk_le (by norm_num)) h1p
    have hdiff : ((K : ℝ) * (1 - 1 / (10 * (K : ℝ)))) -
        (((K : ℝ) - 1) * (1 + 1 / (10 * (K : ℝ)))) =
        1 - (2 * (K : ℝ) - 1) / (10 * (K : ℝ)) := by ring
    have hpos : 0 < 1 - (2 * (K : ℝ) - 1) / (10 * (K : ℝ)) := by
      have : (2 * (K : ℝ) - 1) / (10 * (K : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      linarith
    linarith
  have hlt := mul_lt_mul_of_pos_right hgap hloss_pos
  linarith [hconv.2]

/-- **Corollary 1 (`cor:no-uniform-depth`) — Larger-alphabet extension**:
    On any finite alphabets `(X₁, X₂, Y₁, Y₂)` with `|X₁| ≥ 2`, `|X₂| ≥ 4`, `|Y₁| ≥ 4`, `|Y₂| ≥ 5`,
    and every `K ≥ 2`, duplicating inputs and adding unused outputs yields a channel
    `W' : InterferenceChannel X₁ X₂ Y₁ Y₂` with the same `H_k` and `icCapacityRegion` as
    `rotatingZChannel K hK`, so no uniform blocklength bound suffices on any alphabets of size
    at least `(2, 4, 4, 5)`. -/
theorem cor_no_uniform_depth_larger_alphabets
    {X₁ X₂ Y₁ Y₂ : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (hX₁ : 2 ≤ Fintype.card X₁) (hX₂ : 4 ≤ Fintype.card X₂)
    (hY₁ : 4 ≤ Fintype.card Y₁) (hY₂ : 5 ≤ Fintype.card Y₂)
    {K : ℕ} (hK : 2 ≤ K) :
    ∃ W' : InterferenceChannel X₁ X₂ Y₁ Y₂,
      (∀ n, 2 ≤ n → n ≤ K →
        ¬ (hanKobayashiKLetterRegion n W' ⊆
          closure (convexHull ℝ (⋃ k ∈ Icc 1 (n - 1), hanKobayashiKLetterRegion k W')))) ∧
      (∀ k, 1 ≤ k → k ≤ K - 1 →
        icCapacityRegion W' ≠ hanKobayashiKLetterRegion k W') ∧
      (∀ (C : InterferenceChannel X₁ X₂ Y₁ Y₂ → Set (ℝ × ℝ)),
        hanKobayashiKLetterRegion K W' ⊆ C W' →
        ∀ k, 1 ≤ k → k ≤ K - 1 → C W' ≠ hanKobayashiKLetterRegion k W') := by
  haveI : Nonempty Y₁ := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty Y₂ := Fintype.card_pos_iff.mp (by omega)
  have hcB : Fintype.card Bool ≤ Fintype.card X₁ := by simpa using hX₁
  have hcA1 : Fintype.card AxisSym ≤ Fintype.card X₂ := by
    have : Fintype.card AxisSym = 4 := by decide
    omega
  have hcA2 : Fintype.card AxisSym ≤ Fintype.card Y₁ := by
    have : Fintype.card AxisSym = 4 := by decide
    omega
  have hcOA : Fintype.card (Option AxisSym) ≤ Fintype.card Y₂ := by
    have : Fintype.card (Option AxisSym) = 5 := by decide
    omega
  obtain ⟨π₁, ι₁, hπ₁, _⟩ := exists_retraction_of_card_le hcB
  obtain ⟨π₂, ι₂, hπ₂, _⟩ := exists_retraction_of_card_le hcA1
  obtain ⟨_, j₁, _, hj₁⟩ := exists_retraction_of_card_le hcA2
  obtain ⟨_, j₂, _, hj₂⟩ := exists_retraction_of_card_le hcOA
  let W := rotatingZChannel K hK
  let W' := embedIC W π₁ π₂ j₁ j₂
  have hH_eq : ∀ m, hanKobayashiKLetterRegion m W' = hanKobayashiKLetterRegion m W := fun m =>
    hanKobayashiKLetterRegion_embedIC W π₁ ι₁ hπ₁ π₂ ι₂ hπ₂ hj₁ hj₂ m
  have hC_eq : icCapacityRegion W' = icCapacityRegion W :=
    icCapacityRegion_embedIC W π₁ ι₁ hπ₁ π₂ ι₂ hπ₂ hj₁ hj₂
  refine ⟨W', ?_, ?_, ?_⟩
  · intro n hn2 hnK
    simp_rw [hH_eq]
    exact cor_no_uniform_depth hK hn2 hnK
  · intro k hk1 hkK
    rw [hC_eq, hH_eq]
    exact cor_no_uniform_depth_icCapacityRegion hK hk1 hkK
  · intro C hHC k hk1 hkK heq
    apply cor_no_uniform_depth hK hK le_rfl
    intro R hR
    have hRk : R ∈ hanKobayashiKLetterRegion k W := by
      rw [← hH_eq k, ← heq]
      exact hHC (by rwa [hH_eq K])
    exact subset_closure (subset_convexHull ℝ _ (mem_iUnion₂.mpr ⟨k, ⟨hk1, hkK⟩, hRk⟩))

end InfoTheory.PaperProofs.DmInterferenceChannelBounds
