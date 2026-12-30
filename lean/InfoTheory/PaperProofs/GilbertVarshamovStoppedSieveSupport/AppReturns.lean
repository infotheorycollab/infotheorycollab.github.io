import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.ReturnBounds
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.KrawtchoukPeeling

/-!
# Auxiliary Return Estimates for Plotkin and Sublinear Regimes (Lemma 4 / Appendix A)

Formalizes Lemma 4 (`lem:app-returns`):
- Fourier inversion for binary `j`-fold return probabilities `P_j = a ∑_w Û(w)^{j+1}` and balanced
  return probabilities `P_j^± = 2 a ∑_{wt(w) even} Û(w)^{j+1}`.
- Part (a): Interior and Plotkin moderate-deviation regime (`θ₀ ≤ t/n < 1/2`, `n u^2 → ∞`).
- Part (b): Diverging sublinear regime (`t → ∞`, `t/n → 0`), including self-contained proof of the
  Harrow–Kolla–Schulman Krawtchouk decay bound `|Û(w)| ≤ exp(-b t min(h, n+1-h) / n)`.
- Part (c): Balanced forbidden set `K_± = K ∪ (1 + K)`.
- Circuit-sum consequences (i) and (ii) for both `P_j` and `P_j^±`.
-/

namespace InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve

open scoped BigOperators Classical
open Finset Filter Topology

section FourierInversion

/-- Binary Walsh–Hadamard character `χ_w(x) = (-1)^{w · x}` on `𝔽_2^n`. -/
def binChar {n : ℕ} (w x : Fin n → ZMod 2) : ℝ :=
  if (∑ i : Fin n, w i * x i) = 0 then 1 else -1

lemma binChar_zero_left {n : ℕ} (x : Fin n → ZMod 2) : binChar (0 : Fin n → ZMod 2) x = 1 := by
  simp [binChar]

lemma binChar_zero_right {n : ℕ} (w : Fin n → ZMod 2) : binChar w (0 : Fin n → ZMod 2) = 1 := by
  simp [binChar]

lemma binChar_add_right {n : ℕ} (w x y : Fin n → ZMod 2) :
    binChar w (x + y) = binChar w x * binChar w y := by
  unfold binChar
  have hsum : (∑ i : Fin n, w i * (x + y) i) = (∑ i : Fin n, w i * x i) + (∑ i : Fin n, w i * y i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp [mul_add]
  rw [hsum]
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hz2 (∑ i : Fin n, w i * x i) with hx | hx <;>
  rcases hz2 (∑ i : Fin n, w i * y i) with hy | hy <;>
    simp [hx, hy, show (1 : ZMod 2) + 1 = 0 by decide]

lemma binChar_add_left {n : ℕ} (w₁ w₂ x : Fin n → ZMod 2) :
    binChar (w₁ + w₂) x = binChar w₁ x * binChar w₂ x := by
  unfold binChar
  have hsum : (∑ i : Fin n, (w₁ + w₂) i * x i) = (∑ i : Fin n, w₁ i * x i) + (∑ i : Fin n, w₂ i * x i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp [add_mul]
  rw [hsum]
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hz2 (∑ i : Fin n, w₁ i * x i) with hx | hx <;>
  rcases hz2 (∑ i : Fin n, w₂ i * x i) with hy | hy <;>
    simp [hx, hy, show (1 : ZMod 2) + 1 = 0 by decide]

lemma binChar_abs {n : ℕ} (w x : Fin n → ZMod 2) : |binChar w x| = 1 := by
  unfold binChar; split_ifs <;> norm_num

lemma binChar_sum_left {n : ℕ} (x : Fin n → ZMod 2) :
    ∑ w : Fin n → ZMod 2, binChar w x = if x = 0 then (2 : ℝ) ^ n else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp only [binChar_zero_right, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast; rfl
  · rw [if_neg hx]
    have hex : ∃ i₀ : Fin n, x i₀ ≠ 0 := by
      by_contra h; push_neg at h; exact hx (funext h)
    rcases hex with ⟨i₀, hi₀⟩
    have hi1 : x i₀ = 1 := by
      have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      exact (hz2 (x i₀)).resolve_left hi₀
    let e₀ : Fin n → ZMod 2 := Pi.single i₀ 1
    have hneg : binChar e₀ x = -1 := by
      unfold binChar
      have hsum : ∑ i : Fin n, e₀ i * x i = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp [e₀, hi1]
        · intro i _ hne; simp [e₀, Pi.single_eq_of_ne hne]
        · intro h; exact absurd (mem_univ i₀) h
      rw [hsum]; simp
    have hshift : ∑ w : Fin n → ZMod 2, binChar w x = ∑ w : Fin n → ZMod 2, binChar (e₀ + w) x :=
      (Equiv.sum_comp (Equiv.addLeft e₀) (fun w => binChar w x)).symm
    have hmul : ∑ w : Fin n → ZMod 2, binChar (e₀ + w) x = -(∑ w : Fin n → ZMod 2, binChar w x) := by
      simp_rw [binChar_add_left, hneg, neg_one_mul, Finset.sum_neg_distrib]
    linarith

lemma binChar_sum_right {n : ℕ} (w : Fin n → ZMod 2) :
    ∑ x : Fin n → ZMod 2, binChar w x = if w = 0 then (2 : ℝ) ^ n else 0 := by
  have hcomm : ∀ x : Fin n → ZMod 2, binChar w x = binChar x w := fun x => by
    unfold binChar; congr 1; congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm (w i) (x i)
  simp_rw [hcomm]
  exact binChar_sum_left w

/-- Fourier coefficient `Û_S(w) = E_{X ~ Unif(S)}[χ_w(X)]` of a nonempty subset `S ⊆ 𝔽_2^n`. -/
noncomputable def subsetFourier {n : ℕ} (S : Finset (Fin n → ZMod 2)) (w : Fin n → ZMod 2) : ℝ :=
  (∑ x ∈ S, binChar w x) / (S.card : ℝ)

lemma subsetFourier_zero {n : ℕ} {S : Finset (Fin n → ZMod 2)} (hS : S.Nonempty) :
    subsetFourier S 0 = 1 := by
  unfold subsetFourier
  have hpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  simp [binChar_zero_left, div_self (ne_of_gt hpos)]

lemma abs_subsetFourier_le_one {n : ℕ} {S : Finset (Fin n → ZMod 2)} (hS : S.Nonempty) (w : Fin n → ZMod 2) :
    |subsetFourier S w| ≤ 1 := by
  unfold subsetFourier
  have hpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  calc |∑ x ∈ S, binChar w x| ≤ ∑ x ∈ S, |binChar w x| := Finset.abs_sum_le_sum_abs _ _
    _ = (S.card : ℝ) := by simp [binChar_abs]

/-- General `j`-fold return probability of any nonempty subset `S ⊆ 𝔽_2^n`. -/
noncomputable def subsetReturnProb {n : ℕ} (S : Finset (Fin n → ZMod 2)) (j : ℕ) : ℝ :=
  ((Finset.univ.filter (fun U : Fin j → ↥S => (∑ i : Fin j, (U i).1) ∈ S)).card : ℝ) / (S.card : ℝ) ^ j

lemma subsetReturnProb_hammingBall (n t j : ℕ) :
    subsetReturnProb (hammingBall (ZMod 2) n t) j = binReturnProb n t j := by
  unfold subsetReturnProb binReturnProb returnProbQ
  congr 1; exact_mod_cast (show _ = _ by congr 1; ext U; simp)

/-- **Fourier inversion for `j`-fold return probability:**
`P_j(S) = (|S| / 2^n) * ∑_{w ∈ 𝔽_2^n} Û_S(w)^{j + 1}`. -/
theorem subsetReturnProb_fourier {n : ℕ} {S : Finset (Fin n → ZMod 2)} (hS : S.Nonempty) (j : ℕ) :
    subsetReturnProb S j = ((S.card : ℝ) / (2 : ℝ) ^ n) * ∑ w : Fin n → ZMod 2, (subsetFourier S w) ^ (j + 1) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  -- Expand `(∑ x ∈ S, binChar w x)^{j + 1} = ∑_{U : Fin (j+1) → ↥S} binChar w (∑ i, U i)`!
  have hpow : ∀ w : Fin n → ZMod 2,
      (∑ x ∈ S, binChar w x) ^ (j + 1) = ∑ U : Fin (j + 1) → ↥S, binChar w (∑ i : Fin (j + 1), (U i).1) := by
    intro w
    have h1 : (∑ x ∈ S, binChar w x) ^ (j + 1) = ∏ _i : Fin (j + 1), ∑ x : ↥S, binChar w x.1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; exact (Finset.sum_attach S (fun x => binChar w x)).symm
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    -- `∏ i, binChar w (U i) = binChar w (∑ i, U i)` by induction on `s : Finset (Fin (j+1))`
    have hprod : ∀ s : Finset (Fin (j + 1)),
        ∏ i ∈ s, binChar w (U i).1 = binChar w (∑ i ∈ s, (U i).1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [binChar_zero_right]
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, binChar_add_right, ih]
    exact hprod Finset.univ
  have hsum_w : ∑ w : Fin n → ZMod 2, (∑ x ∈ S, binChar w x) ^ (j + 1) =
      (2 : ℝ) ^ n * ((Finset.univ.filter (fun U : Fin j → ↥S => (∑ i : Fin j, (U i).1) ∈ S)).card : ℝ) := by
    simp_rw [hpow]
    rw [Finset.sum_comm]
    simp_rw [binChar_sum_left]
    -- Split `Fin (j + 1) → ↥S` as `↥S × (Fin j → ↥S)`: `x + ∑ U = 0 ↔ ∑ U = x` (in `ZMod 2`)!
    let e : (Fin (j + 1) → ↥S) ≃ ↥S × (Fin j → ↥S) :=
      { toFun := fun V => (V 0, fun i => V i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun V => by funext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨x, U⟩ => by ext <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ U : Fin j → ↥S,
        ∑ x : ↥S, (if (∑ i : Fin (j + 1), (e.symm (x, U) i).1) = 0 then (2 : ℝ) ^ n else 0) =
        if (∑ i : Fin j, (U i).1) ∈ S then (2 : ℝ) ^ n else 0 := by
      intro U
      have hiff : ∀ x : ↥S, (∑ i : Fin (j + 1), (e.symm (x, U) i).1) = 0 ↔ x.1 = ∑ i : Fin j, (U i).1 := by
        intro x
        rw [Fin.sum_univ_succ]; simp only [e, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ]
        constructor
        · intro h; funext r; have hr := congrFun h r; simp only [Pi.add_apply, Pi.zero_apply] at hr
          exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hr
        · intro h; rw [h]; funext r; simp only [Pi.add_apply, Pi.zero_apply]
          exact (by decide : ∀ a : ZMod 2, a + a = 0) _
      simp_rw [hiff]
      by_cases hmem : (∑ i : Fin j, (U i).1) ∈ S
      · rw [if_pos hmem, Finset.sum_eq_single (⟨∑ i : Fin j, (U i).1, hmem⟩ : ↥S)]
        · simp
        · intro x _ hne; exact if_neg (fun h => hne (Subtype.ext h))
        · intro h; exact absurd (mem_univ _) h
      · rw [if_neg hmem]
        exact Finset.sum_eq_zero fun x _ => if_neg (fun h => hmem (by have hx := x.2; rwa [h] at hx))
    simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  unfold subsetReturnProb subsetFourier
  simp_rw [div_pow]
  rw [← Finset.sum_div, hsum_w, pow_succ]
  field_simp [ne_of_gt hSpos]

/-- Fourier monotonicity for odd `j₀`: if `Odd j₀` and `j₀ ≤ j`, then `P_j(S) ≤ P_{j₀}(S)`. -/
theorem subsetReturnProb_le_of_odd {n : ℕ} {S : Finset (Fin n → ZMod 2)} (hS : S.Nonempty)
    {j₀ j : ℕ} (hodd : Odd j₀) (hle : j₀ ≤ j) :
    subsetReturnProb S j ≤ subsetReturnProb S j₀ := by
  rw [subsetReturnProb_fourier hS j, subsetReturnProb_fourier hS j₀]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  have habs := abs_subsetFourier_le_one hS w
  have heven : Even (j₀ + 1) := hodd.add_odd odd_one
  calc (subsetFourier S w) ^ (j + 1)
      ≤ |(subsetFourier S w) ^ (j + 1)| := le_abs_self _
    _ = |subsetFourier S w| ^ (j + 1) := abs_pow _ _
    _ ≤ |subsetFourier S w| ^ (j₀ + 1) := pow_le_pow_of_le_one (abs_nonneg _) habs (by omega)
    _ = (subsetFourier S w) ^ (j₀ + 1) := by
        rcases heven with ⟨k, hk⟩
        rw [hk, ← two_mul, pow_mul, pow_mul, sq_abs]

/-- Balanced forbidden set `K_± = K ∪ (1 + K)`. -/
noncomputable def balancedBall (n t : ℕ) : Finset (Fin n → ZMod 2) :=
  hammingBall (ZMod 2) n t ∪ (hammingBall (ZMod 2) n t).image (fun x => (fun _ => 1) + x)

/-- Balanced `j`-fold return probability `P_j^±` on `K_±`. -/
noncomputable def binBalancedReturnProb (n t j : ℕ) : ℝ :=
  subsetReturnProb (balancedBall n t) j

lemma balancedBall_disjoint {n t : ℕ} (ht2 : 2 * t < n) :
    Disjoint (hammingBall (ZMod 2) n t) ((hammingBall (ZMod 2) n t).image (fun x => (fun _ => 1) + x)) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  rcases Finset.mem_image.mp hy2 with ⟨x, hx, rfl⟩
  have hwx : hammingWt x ≤ t := (mem_filter.mp hx).2
  have hw1x : hammingWt ((fun _ : Fin n => (1 : ZMod 2)) + x) ≤ t := (mem_filter.mp hy1).2
  have hsum : hammingWt x + hammingWt ((fun _ : Fin n => (1 : ZMod 2)) + x) = n := by
    unfold hammingWt
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (by simp : (∑ _i : Fin n, (1 : ℕ)) = n)
    have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hz2 (x i) with h | h <;> simp [Pi.add_apply, h, show (1 : ZMod 2) + 1 = 0 by decide]
  omega

lemma card_balancedBall {n t : ℕ} (ht2 : 2 * t < n) :
    (balancedBall n t).card = 2 * (hammingBall (ZMod 2) n t).card := by
  unfold balancedBall
  rw [Finset.card_union_of_disjoint (balancedBall_disjoint ht2), Finset.card_image_of_injective _ (fun x y h => by
    funext i; have hi := congrFun h i; simp only [Pi.add_apply] at hi
    exact (by decide : ∀ a b : ZMod 2, 1 + a = 1 + b → a = b) _ _ hi)]
  omega

lemma subsetFourier_balancedBall {n t : ℕ} (ht2 : 2 * t < n) (w : Fin n → ZMod 2) :
    subsetFourier (balancedBall n t) w =
      if Even (hammingWt w) then subsetFourier (hammingBall (ZMod 2) n t) w else 0 := by
  unfold subsetFourier balancedBall
  rw [Finset.sum_union (balancedBall_disjoint ht2), Finset.sum_image (fun x _ y _ h => by
    funext i; have hi := congrFun h i; simp only [Pi.add_apply] at hi
    exact (by decide : ∀ a b : ZMod 2, 1 + a = 1 + b → a = b) _ _ hi)]
  have hchar1 : binChar w (fun _ : Fin n => (1 : ZMod 2)) = if Even (hammingWt w) then 1 else -1 := by
    unfold binChar
    have hsum : (∑ i : Fin n, w i * (1 : ZMod 2)) = (hammingWt w : ZMod 2) := by
      simp only [mul_one]
      unfold hammingWt
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hz2 (w i) with h | h <;> simp [h]
    rw [hsum]
    have heven_iff : ((hammingWt w : ZMod 2) = 0) ↔ Even (hammingWt w) := by
      rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
    by_cases he : Even (hammingWt w)
    · rw [if_pos (heven_iff.mpr he), if_pos he]
    · rw [if_neg (fun h => he (heven_iff.mp h)), if_neg he]
  have himg : ∑ x ∈ hammingBall (ZMod 2) n t, binChar w ((fun _ => 1) + x) =
      binChar w (fun _ => 1) * ∑ x ∈ hammingBall (ZMod 2) n t, binChar w x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => binChar_add_right w _ x
  rw [himg, hchar1]
  have hcard_eq : (hammingBall (ZMod 2) n t ∪ (hammingBall (ZMod 2) n t).image (fun x => (fun _ => 1) + x)).card =
      2 * (hammingBall (ZMod 2) n t).card := card_balancedBall ht2
  rw [hcard_eq, Nat.cast_mul, Nat.cast_ofNat]
  split_ifs <;> ring

/-- **Lemma 4(c) Fourier parity identity:** For `2t < n`,
`P_j^± = 2 a ∑_{wt(w) even} Û(w)^{j + 1}`. -/
theorem binBalancedReturnProb_fourier {n t : ℕ} (ht2 : 2 * t < n) (j : ℕ) :
    let a : ℝ := ((hammingBall (ZMod 2) n t).card : ℝ) / (2 : ℝ) ^ n
    binBalancedReturnProb n t j =
      2 * a * ∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod 2 => Even (hammingWt w)),
        (subsetFourier (hammingBall (ZMod 2) n t) w) ^ (j + 1) := by
  intro a
  have hne : (balancedBall n t).Nonempty := by
    have hpos : 0 < (hammingBall (ZMod 2) n t).card := card_hammingBall_pos n t
    exact Finset.card_pos.mp (by rw [card_balancedBall ht2]; omega)
  unfold binBalancedReturnProb
  rw [subsetReturnProb_fourier hne j, card_balancedBall ht2, Nat.cast_mul, Nat.cast_ofNat]
  simp_rw [subsetFourier_balancedBall ht2]
  rw [Finset.sum_filter]
  have hmul : (2 * ((hammingBall (ZMod 2) n t).card : ℝ)) / (2 : ℝ) ^ n = 2 * a := by
    dsimp [a]; ring
  rw [hmul]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rfl
  · simp [zero_pow (Nat.succ_ne_zero j)]

end FourierInversion

section InteriorPlotkinRegime

/-- Chebyshev peak lower bound for `Bin(n, θ)` at `t = n θ`:
for `0 < t < n`, `1 / (5 * √n) ≤ C(n, t) * θ^t * (1 - θ)^{n - t}`. -/
lemma binom_peak_sqrt_lower_bound (n t : ℕ) (ht0 : 0 < t) (htn : t < n) :
    let θ : ℝ := (t : ℝ) / (n : ℝ)
    1 / (5 * Real.sqrt (n : ℝ)) ≤ (n.choose t : ℝ) * θ ^ t * (1 - θ) ^ (n - t) := by
  intro θ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_trans ht0 htn
  have hθ0 : 0 < θ := div_pos (by positivity) hn_pos
  have hθ1 : θ < 1 := by dsimp [θ]; rw [div_lt_one hn_pos]; exact_mod_cast htn
  have h1θ : 0 < 1 - θ := by linarith
  -- Let `p k = C(n, k) * θ^k * (1 - θ)^{n - k}` (`∑ p k = 1`, `∑ (k - t)^2 p k = n θ (1 - θ) ≤ n / 4`).
  let p : ℕ → ℝ := fun k => (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - k)
  have hp_nn : ∀ k, 0 ≤ p k := fun k => by dsimp [p]; positivity
  have hp_sum : ∑ k ∈ range (n + 1), p k = 1 := by
    have h := add_pow θ (1 - θ) n
    rw [add_sub_cancel, one_pow] at h
    rw [h]; refine Finset.sum_congr rfl fun k _ => by dsimp [p]; ring
  -- `p k ≤ p t` for all `k ≤ n` (unimodality of `Bin(n, θ)` at `t = n θ`)!
  have hp_max : ∀ k ∈ range (n + 1), p k ≤ p t := by
    have hup : ∀ k, k < t → p k ≤ p (k + 1) := fun k hk => by
      dsimp [p]
      have hkn : k + 1 ≤ n := by omega
      have hch : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) = ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by
        exact_mod_cast (by
          have := Nat.add_one_mul_choose_eq n k
          -- `(k + 1) * C(n, k + 1) = (n - k) * C(n, k)`? Let's use `Nat.choose_succ_right_eq`:
          -- `C(n, k + 1) * (k + 1) = C(n, k) * (n - k)`!
          linarith [Nat.choose_succ_right_eq n k] : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k)
      have hsplit : (1 - θ) ^ (n - k) = (1 - θ) ^ (n - (k + 1)) * (1 - θ) := by
        rw [← pow_succ, show n - (k + 1) + 1 = n - k by omega]
      rw [hsplit, pow_succ θ k]
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hle : ((k + 1 : ℕ) : ℝ) * (1 - θ) ≤ ((n - k : ℕ) : ℝ) * θ := by
        rw [Nat.cast_sub (by omega : k ≤ n)]
        dsimp [θ]; field_simp [ne_of_gt hn_pos]
        have hk1_le : (k + 1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hk
        push_cast; nlinarith
      have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - (k + 1)) by positivity)
      have hLHS : (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - (k + 1)) * (((k + 1 : ℕ) : ℝ) * (1 - θ)) =
          ((k + 1 : ℕ) : ℝ) * ((n.choose k : ℝ) * θ ^ k * ((1 - θ) ^ (n - (k + 1)) * (1 - θ))) := by ring
      have hRHS : (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - (k + 1)) * (((n - k : ℕ) : ℝ) * θ) =
          ((k + 1 : ℕ) : ℝ) * ((n.choose (k + 1) : ℝ) * (θ ^ k * θ) * (1 - θ) ^ (n - (k + 1))) := by
        calc _ = (((n - k : ℕ) : ℝ) * (n.choose k : ℝ)) * (θ ^ k * θ * (1 - θ) ^ (n - (k + 1))) := by ring
          _ = (((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ)) * (θ ^ k * θ * (1 - θ) ^ (n - (k + 1))) := by rw [← hch]
          _ = _ := by ring
      rw [hLHS, hRHS] at hmul
      exact le_of_mul_le_mul_left hmul hk1_pos
    have hdown : ∀ k, t ≤ k → k < n → p (k + 1) ≤ p k := fun k htk hkn => by
      dsimp [p]
      have hch : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) = ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by
        exact_mod_cast (by linarith [Nat.choose_succ_right_eq n k] : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k)
      have hsplit : (1 - θ) ^ (n - k) = (1 - θ) ^ (n - (k + 1)) * (1 - θ) := by
        rw [← pow_succ, show n - (k + 1) + 1 = n - k by omega]
      rw [hsplit, pow_succ θ k]
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hle : ((n - k : ℕ) : ℝ) * θ ≤ ((k + 1 : ℕ) : ℝ) * (1 - θ) := by
        rw [Nat.cast_sub (by omega : k ≤ n)]
        dsimp [θ]; field_simp [ne_of_gt hn_pos]
        have htk_r : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast htk
        have htn_r : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast htn.le
        push_cast; nlinarith
      have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - (k + 1)) by positivity)
      have hLHS : (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - (k + 1)) * (((n - k : ℕ) : ℝ) * θ) =
          ((k + 1 : ℕ) : ℝ) * ((n.choose (k + 1) : ℝ) * (θ ^ k * θ) * (1 - θ) ^ (n - (k + 1))) := by
        calc _ = (((n - k : ℕ) : ℝ) * (n.choose k : ℝ)) * (θ ^ k * θ * (1 - θ) ^ (n - (k + 1))) := by ring
          _ = (((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ)) * (θ ^ k * θ * (1 - θ) ^ (n - (k + 1))) := by rw [← hch]
          _ = _ := by ring
      have hRHS : (n.choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - (k + 1)) * (((k + 1 : ℕ) : ℝ) * (1 - θ)) =
          ((k + 1 : ℕ) : ℝ) * ((n.choose k : ℝ) * θ ^ k * ((1 - θ) ^ (n - (k + 1)) * (1 - θ))) := by ring
      rw [hLHS, hRHS] at hmul
      exact le_of_mul_le_mul_left hmul hk1_pos
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    by_cases hkt : k ≤ t
    · have hind : ∀ d, k + d ≤ t → p k ≤ p (k + d) := fun d => by
        induction d with
        | zero => intro _; simp
        | succ d ih => intro hd; exact (ih (by omega)).trans (hup (k + d) (by omega))
      have h := hind (t - k) (by omega); rwa [Nat.add_sub_cancel' hkt] at h
    · push_neg at hkt
      have hind : ∀ d, t + d ≤ n → p (t + d) ≤ p t := fun d => by
        induction d with
        | zero => intro _; simp
        | succ d ih => intro hd; exact (hdown (t + d) (by omega) (by omega)).trans (ih (by omega))
      have h := hind (k - t) (by omega); rwa [Nat.add_sub_cancel' (le_of_lt hkt)] at h
  -- Variance of `Bin(n, θ)` is `n θ (1 - θ) ≤ n / 4`:
  have hvar : ∑ k ∈ range (n + 1), ((k : ℝ) - (t : ℝ)) ^ 2 * p k = (n : ℝ) * θ * (1 - θ) := by
    -- Compute `∑ k p k = n θ` and `∑ k (k - 1) p k = n (n - 1) θ^2`!
    have hmean : ∑ k ∈ range (n + 1), (k : ℝ) * p k = (n : ℝ) * θ := by
      have hshift : ∑ k ∈ range (n + 1), (k : ℝ) * p k =
          ∑ k ∈ range n, ((k + 1 : ℕ) : ℝ) * p (k + 1) := by
        rw [Finset.sum_range_succ']; simp
      rw [hshift]
      have hterm : ∀ k ∈ range n, ((k + 1 : ℕ) : ℝ) * p (k + 1) =
          (n : ℝ) * θ * (((n - 1).choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - 1 - k)) := by
        intro k hk
        have hkn : k < n := mem_range.mp hk
        have hch : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) = (n : ℝ) * ((n - 1).choose k : ℝ) := by
          have hnat : (k + 1) * n.choose (k + 1) = n * (n - 1).choose k := by
            cases n with
            | zero => omega
            | succ m =>
              simp only [Nat.add_sub_cancel]
              linarith [Nat.add_one_mul_choose_eq m k]
          exact_mod_cast hnat
        dsimp [p]
        rw [pow_succ θ k, show n - (k + 1) = n - 1 - k by omega]
        calc ((k + 1 : ℕ) : ℝ) * ((n.choose (k + 1) : ℝ) * (θ ^ k * θ) * (1 - θ) ^ (n - 1 - k))
            = (((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ)) * (θ ^ k * θ * (1 - θ) ^ (n - 1 - k)) := by ring
          _ = ((n : ℝ) * ((n - 1).choose k : ℝ)) * (θ ^ k * θ * (1 - θ) ^ (n - 1 - k)) := by rw [hch]
          _ = _ := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hbin := add_pow θ (1 - θ) (n - 1)
      rw [add_sub_cancel, one_pow] at hbin
      have hsum1 : ∑ k ∈ range n, ((n - 1).choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - 1 - k) = 1 := by
        have hlen : range n = range ((n - 1) + 1) := by congr 1; omega
        rw [hlen]; conv_rhs => rw [hbin]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum1, mul_one]
    have hfact2 : ∑ k ∈ range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * p k = (n : ℝ) * ((n : ℝ) - 1) * θ ^ 2 := by
      rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn3
      · simp [Finset.sum_range_succ, p]
      · have hshift : ∑ k ∈ range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * p k =
            ∑ k ∈ range (n - 1), ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * p (k + 2) := by
          rw [show n + 1 = (n - 1) + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one, zero_add, sub_self, mul_zero]
          refine Finset.sum_congr rfl fun k _ => by push_cast; ring
        rw [hshift]
        have hterm : ∀ k ∈ range (n - 1), ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * p (k + 2) =
            (n : ℝ) * ((n : ℝ) - 1) * θ ^ 2 * (((n - 2).choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - 2 - k)) := by
          intro k hk
          have hch : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (n.choose (k + 2) : ℝ) =
              (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).choose k : ℝ) := by
            have hnat : (k + 2) * (k + 1) * n.choose (k + 2) = n * (n - 1) * (n - 2).choose k := by
              obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
              simp only [Nat.add_sub_cancel]
              have h1 : (m + 2).choose (k + 2) * (k + 2) = (m + 1).choose (k + 1) * (m + 2) := by
                linarith [Nat.add_one_mul_choose_eq (m + 1) (k + 1)]
              have h2 : (m + 1).choose (k + 1) * (k + 1) = m.choose k * (m + 1) := by
                linarith [Nat.add_one_mul_choose_eq m k]
              have hm1 : m + 2 - 1 = m + 1 := by omega
              rw [hm1]; nlinarith
            have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
            rw [← hcast]; exact_mod_cast hnat
          dsimp [p]
          rw [show n - (k + 2) = n - 2 - k by omega, pow_add θ k 2]
          calc ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((n.choose (k + 2) : ℝ) * (θ ^ k * θ ^ 2) * (1 - θ) ^ (n - 2 - k))
              = (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (n.choose (k + 2) : ℝ)) *
                  (θ ^ k * θ ^ 2 * (1 - θ) ^ (n - 2 - k)) := by ring
            _ = ((n : ℝ) * ((n : ℝ) - 1) * ((n - 2).choose k : ℝ)) * (θ ^ k * θ ^ 2 * (1 - θ) ^ (n - 2 - k)) := by rw [hch]
            _ = _ := by ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hbin := add_pow θ (1 - θ) (n - 2)
        rw [add_sub_cancel, one_pow] at hbin
        have hsum1 : ∑ k ∈ range (n - 1), ((n - 2).choose k : ℝ) * θ ^ k * (1 - θ) ^ (n - 2 - k) = 1 := by
          have hlen : range (n - 1) = range ((n - 2) + 1) := by congr 1; omega
          rw [hlen]; conv_rhs => rw [hbin]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum1, mul_one]
    have ht_eq : (t : ℝ) = (n : ℝ) * θ := by dsimp [θ]; field_simp [ne_of_gt hn_pos]
    have hexp : ∑ k ∈ range (n + 1), ((k : ℝ) - (t : ℝ)) ^ 2 * p k =
        (∑ k ∈ range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * p k) +
        (1 - 2 * (t : ℝ)) * (∑ k ∈ range (n + 1), (k : ℝ) * p k) +
        (t : ℝ) ^ 2 * (∑ k ∈ range (n + 1), p k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hexp, hfact2, hmean, hp_sum, ht_eq]; ring
  -- Chebyshev on `A = {k ∈ range(n+1) : |k - t| ≤ √(2 n)}`:
  let A : Finset ℕ := (range (n + 1)).filter (fun k : ℕ => |(k : ℝ) - (t : ℝ)| ≤ Real.sqrt (2 * (n : ℝ)))
  have htail : ∑ k ∈ (range (n + 1)) \ A, p k ≤ 1 / 8 := by
    have hmul : 2 * (n : ℝ) * ∑ k ∈ (range (n + 1)) \ A, p k ≤ (n : ℝ) * θ * (1 - θ) := by
      rw [Finset.mul_sum, ← hvar]
      calc ∑ k ∈ (range (n + 1)) \ A, 2 * (n : ℝ) * p k
          ≤ ∑ k ∈ (range (n + 1)) \ A, ((k : ℝ) - (t : ℝ)) ^ 2 * p k := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hnotA : Real.sqrt (2 * (n : ℝ)) < |(k : ℝ) - (t : ℝ)| := by
              have h1 := (Finset.mem_sdiff.mp hk).2
              simp only [A, mem_filter, (Finset.mem_sdiff.mp hk).1, true_and, not_le] at h1
              exact h1
            have hsq : 2 * (n : ℝ) ≤ ((k : ℝ) - (t : ℝ)) ^ 2 := by
              have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_lt hnotA) 2
              rw [Real.sq_sqrt (by positivity), sq_abs] at h1
              exact h1
            exact mul_le_mul_of_nonneg_right hsq (hp_nn k)
        _ ≤ ∑ k ∈ range (n + 1), ((k : ℝ) - (t : ℝ)) ^ 2 * p k :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun k _ _ => mul_nonneg (sq_nonneg _) (hp_nn k)
    have hq4 : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
    nlinarith
  have hA_sum : 7 / 8 ≤ ∑ k ∈ A, p k := by
    have hsplit' : ∑ k ∈ (range (n + 1)) \ A, p k + ∑ k ∈ A, p k = 1 := by
      rw [Finset.sum_sdiff (Finset.filter_subset _ _), hp_sum]
    linarith
  -- Bound `A.card ≤ 2 * √(2 n) + 1 ≤ 4 * √n` (for `n ≥ 2`! Check: `2 √2 + 1/√2 = 3.535 < 4`!)
  have hA_card : (A.card : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
    -- Every `k ∈ A` lies in `[t - ⌊√(2n)⌋, t + ⌊√(2n)⌋]`, which has cardinality `≤ 2 * ⌊√(2n)⌋ + 1`!
    let R : ℕ := Nat.floor (Real.sqrt (2 * (n : ℝ)))
    have hsub : A ⊆ Finset.Icc (t - R) (t + R) := by
      intro k hk
      have habs : |(k : ℝ) - (t : ℝ)| ≤ Real.sqrt (2 * (n : ℝ)) := (mem_filter.mp hk).2
      rw [abs_le] at habs
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · by_cases hkt : k ≤ t
        · have hdiff : ((t - k : ℕ) : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
            rw [Nat.cast_sub hkt]; linarith
          have hleR : t - k ≤ R := Nat.le_floor hdiff
          omega
        · omega
      · by_cases htk : t ≤ k
        · have hdiff : ((k - t : ℕ) : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
            rw [Nat.cast_sub htk]; linarith
          have hleR : k - t ≤ R := Nat.le_floor hdiff
          omega
        · omega
    have hcard_Icc : (Finset.Icc (t - R) (t + R)).card ≤ 2 * R + 1 := by
      rw [Nat.card_Icc]; omega
    have hR_le : (R : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
    have hcard_le : (A.card : ℝ) ≤ 2 * Real.sqrt (2 * (n : ℝ)) + 1 := by
      have h1 : (A.card : ℝ) ≤ 2 * (R : ℝ) + 1 := by exact_mod_cast (Finset.card_le_card hsub).trans hcard_Icc
      linarith
    have h2n : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num) _
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hsqn : 1 ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    nlinarith
  have hA_le : ∑ k ∈ A, p k ≤ (A.card : ℝ) * p t := by
    calc ∑ k ∈ A, p k ≤ ∑ _k ∈ A, p t := Finset.sum_le_sum fun k hk => hp_max k (Finset.filter_subset _ _ hk)
      _ = (A.card : ℝ) * p t := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [div_le_iff₀ (by positivity)]
  have hpt_nn : 0 ≤ p t := hp_nn t
  nlinarith

/-- Sharp Hamming ball lower bound for the Interior/Plotkin regime (`θ₀ ≤ t/n < 1/2`):
`|K| ≥ c_{θ₀} * exp(n H_e(θ)) / (1 + u √n)` where `u = 1/2 - θ`. -/
lemma card_binHammingBall_ge_plotkin (θ₀ : ℝ) (hθ₀ : 0 < θ₀) (hθ₀' : θ₀ < 1 / 2) :
    ∃ c₀ > 0, ∃ N₀ : ℕ, ∀ n t : ℕ, N₀ ≤ n →
      let θ : ℝ := (t : ℝ) / (n : ℝ)
      let u : ℝ := 1 / 2 - θ
      θ₀ ≤ θ → θ < 1 / 2 →
      c₀ * Real.exp ((n : ℝ) * binEntNat θ) / (1 + u * Real.sqrt (n : ℝ)) ≤
        ((hammingBall (ZMod 2) n t).card : ℝ) := by
  -- Choose `c₁ = exp(-12 / θ₀)` and `c₀ = c₁ / 5`; works for all `n` with `√n ≥ 10 / θ₀`!
  refine ⟨Real.exp (-12 / θ₀) / 5, by positivity, Nat.ceil (100 / θ₀ ^ 2) + 10, ?_⟩
  intro n t hn θ u hθ_lb hθ_ub
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hsq_ge : 10 / θ₀ ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h1 : 100 / θ₀ ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (100 / θ₀ ^ 2) ≤ n))
    rw [div_pow]; norm_num; linarith
  have ht0 : 0 < t := by
    by_contra h0; push_neg at h0
    have : t = 0 := by omega
    dsimp [θ] at hθ_lb; rw [this] at hθ_lb; simp at hθ_lb; linarith
  have htn : t < n := by
    have : θ < 1 := by linarith
    dsimp [θ] at this; rw [div_lt_one hn_pos] at this; exact_mod_cast this
  have h2t : 2 * t < n := by
    dsimp [θ] at hθ_ub; rw [div_lt_iff₀ hn_pos] at hθ_ub
    exact_mod_cast (show (2 : ℝ) * (t : ℝ) < (n : ℝ) by linarith)
  -- Set `J = ⌊√n / (1 + u √n)⌋`. Note `J ≤ √n ≤ θ₀ n / 10 ≤ t / 10`!
  let J : ℕ := Nat.floor (Real.sqrt (n : ℝ) / (1 + u * Real.sqrt (n : ℝ)))
  have hJ_le_sq : (J : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 : (J : ℝ) ≤ Real.sqrt (n : ℝ) / (1 + u * Real.sqrt (n : ℝ)) := Nat.floor_le (by positivity)
    have h2 : Real.sqrt (n : ℝ) / (1 + u * Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
      div_le_self (le_of_lt hsq_pos) (by nlinarith)
    linarith
  have hJ_le_u : u * (J : ℝ) ≤ 1 := by
    have h1 : (J : ℝ) ≤ Real.sqrt (n : ℝ) / (1 + u * Real.sqrt (n : ℝ)) := Nat.floor_le (by positivity)
    have h2 : u * (Real.sqrt (n : ℝ) / (1 + u * Real.sqrt (n : ℝ))) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (by positivity)]; linarith
    nlinarith
  have ht_ge : θ₀ * (n : ℝ) ≤ (t : ℝ) := by dsimp [θ] at hθ_lb; rwa [le_div_iff₀ hn_pos] at hθ_lb
  have hsq_le_θn : 10 * Real.sqrt (n : ℝ) ≤ θ₀ * (n : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left hsq_ge (le_of_lt hsq_pos)
    rw [Real.mul_self_sqrt (le_of_lt hn_pos)] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hθ₀)
    field_simp [ne_of_gt hθ₀] at h3; linarith
  have hJ_le_t : J ≤ t := by
    have : (J : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  -- For every `r ≤ J`, `C(n, t - r) ≥ exp(-12 / θ₀) * C(n, t)` via `log((n-t+i+1)/(t-i)) ≤ (n-2t+2i+1)/(t-i)`!
  have hratio : ∀ r ≤ J, Real.exp (-12 / θ₀) * (n.choose t : ℝ) ≤ (n.choose (t - r) : ℝ) := by
    have hstep : ∀ i < J,
        Real.exp (-(4 / θ₀) * (u + ((i : ℝ) + 1) / (n : ℝ))) * (n.choose (t - i) : ℝ) ≤
        (n.choose (t - (i + 1)) : ℝ) := by
      intro i hi
      have hch : ((n - t + i + 1 : ℕ) : ℝ) * (n.choose (t - (i + 1)) : ℝ) =
          ((t - i : ℕ) : ℝ) * (n.choose (t - i) : ℝ) := by
        have hnat : (n - t + i + 1) * n.choose (t - (i + 1)) = (t - i) * n.choose (t - i) := by
          have h1 := Nat.choose_succ_right_eq n (t - (i + 1))
          have h2 : t - (i + 1) + 1 = t - i := by omega
          have h3 : n - (t - (i + 1)) = n - t + i + 1 := by omega
          rw [h2, h3] at h1; linarith
        exact_mod_cast hnat
      have hti_ge : θ₀ * (n : ℝ) / 2 ≤ ((t - i : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : i ≤ t)]
        have hi_le : (i : ℝ) ≤ (J : ℝ) := by exact_mod_cast le_of_lt hi
        linarith
      have hti_pos : (0 : ℝ) < ((t - i : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hti_ge
      have hlog_le : Real.log (((n - t + i + 1 : ℕ) : ℝ) / ((t - i : ℕ) : ℝ)) ≤
          (4 / θ₀) * (u + ((i : ℝ) + 1) / (n : ℝ)) := by
        have h1 : Real.log (((n - t + i + 1 : ℕ) : ℝ) / ((t - i : ℕ) : ℝ)) ≤
            ((n - t + i + 1 : ℕ) : ℝ) / ((t - i : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have hnum : ((n - t + i + 1 : ℕ) : ℝ) - ((t - i : ℕ) : ℝ) =
            2 * u * (n : ℝ) + 2 * (i : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (le_of_lt htn), Nat.cast_sub (by omega : i ≤ t), Nat.cast_one]
          have ht_eq : (t : ℝ) = (n : ℝ) * (1 / 2 - u) := by dsimp [u, θ]; field_simp [ne_of_gt hn_pos]; ring
          rw [ht_eq]; ring
        have h2 : ((n - t + i + 1 : ℕ) : ℝ) / ((t - i : ℕ) : ℝ) - 1 =
            (2 * u * (n : ℝ) + 2 * (i : ℝ) + 1) / ((t - i : ℕ) : ℝ) := by
          rw [div_sub_one (ne_of_gt hti_pos), hnum]
        have h3 : (2 * u * (n : ℝ) + 2 * (i : ℝ) + 1) / ((t - i : ℕ) : ℝ) ≤
            (2 * u * (n : ℝ) + 2 * ((i : ℝ) + 1)) / (θ₀ * (n : ℝ) / 2) := by
          exact div_le_div₀ (by positivity) (by linarith) (by positivity) hti_ge
        have h4 : (2 * u * (n : ℝ) + 2 * ((i : ℝ) + 1)) / (θ₀ * (n : ℝ) / 2) =
            (4 / θ₀) * (u + ((i : ℝ) + 1) / (n : ℝ)) := by
          field_simp [ne_of_gt hθ₀, ne_of_gt hn_pos]; ring
        linarith
      -- Exponentiate: `(t - i) / (n - t + i + 1) ≥ exp(-(4/θ₀)(u + (i+1)/n))`!
      have hrat_ge : Real.exp (-(4 / θ₀) * (u + ((i : ℝ) + 1) / (n : ℝ))) ≤
          ((t - i : ℕ) : ℝ) / ((n - t + i + 1 : ℕ) : ℝ) := by
        have h1 : ((n - t + i + 1 : ℕ) : ℝ) / ((t - i : ℕ) : ℝ) ≤
            Real.exp ((4 / θ₀) * (u + ((i : ℝ) + 1) / (n : ℝ))) := by
          rw [← Real.exp_log (show (0 : ℝ) < ((n - t + i + 1 : ℕ) : ℝ) / ((t - i : ℕ) : ℝ) by positivity)]
          exact Real.exp_le_exp.mpr hlog_le
        rw [neg_mul, Real.exp_neg]
        have hinv := inv_anti₀ (by positivity) h1
        rwa [inv_div] at hinv
      have hch_div : (n.choose (t - (i + 1)) : ℝ) =
          (((t - i : ℕ) : ℝ) / ((n - t + i + 1 : ℕ) : ℝ)) * (n.choose (t - i) : ℝ) := by
        have hden : (0 : ℝ) < ((n - t + i + 1 : ℕ) : ℝ) := by positivity
        field_simp [ne_of_gt hden]; linarith [hch]
      rw [hch_div]
      exact mul_le_mul_of_nonneg_right hrat_ge (Nat.cast_nonneg _)
    -- Induct on `r ≤ J`:
    have hind : ∀ r ≤ J,
        Real.exp (-(4 / θ₀) * ((r : ℝ) * u + ((r : ℝ) * ((r : ℝ) + 1)) / (2 * (n : ℝ)))) * (n.choose t : ℝ) ≤
        (n.choose (t - r) : ℝ) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have h1 := hstep r (by omega)
        have h2 := ih (by omega)
        have hcomb := (mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _))).trans h1
        rw [← mul_assoc, ← Real.exp_add] at hcomb
        refine le_trans ?_ hcomb
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
        push_cast; field_simp [ne_of_gt hθ₀, ne_of_gt hn_pos]; ring_nf; linarith
    intro r hr
    refine le_trans ?_ (hind r hr)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
    have hrJ : (r : ℝ) ≤ (J : ℝ) := by exact_mod_cast hr
    have hru : (r : ℝ) * u ≤ 1 := by nlinarith
    have hr2 : (r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : (r : ℝ) ^ 2 ≤ (n : ℝ) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg r) (hrJ.trans hJ_le_sq) 2
        rwa [Real.sq_sqrt (le_of_lt hn_pos)] at h1
      have hrn : (r : ℝ) ≤ (n : ℝ) := by
        have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
          rw [Real.sqrt_le_left (le_of_lt hn_pos)]
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          nlinarith
        linarith
      nlinarith
    have h4θ : 0 < 4 / θ₀ := by positivity
    have hsum3 : (r : ℝ) * u + (r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ)) ≤ 3 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum3 h4θ.le
    have h12 : -(4 / θ₀) * ((r : ℝ) * u + (r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ))) =
        -((4 / θ₀) * ((r : ℝ) * u + (r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ)))) := by ring
    have h12' : (4 / θ₀) * 3 = 12 / θ₀ := by ring
    have h12'' : -(12 / θ₀) = -12 / θ₀ := by ring
    linarith
  -- Sum `C(n, t - r)` over `r ∈ range (J + 1)` inside `|K|`!
  have hK_ge_sum : ∑ r ∈ range (J + 1), (n.choose (t - r) : ℝ) ≤ ((hammingBall (ZMod 2) n t).card : ℝ) := by
    have hnat : ∑ r ∈ range (J + 1), n.choose (t - r) ≤ (hammingBall (ZMod 2) n t).card := by
      let W (k : ℕ) := (hammingBall (ZMod 2) n t).filter (fun y => hammingWt y = k)
      have hWcard : ∀ k ≤ t, (W k).card = n.choose k := fun k hk => by
        have hpc : ((Finset.univ : Finset (Fin n)).powersetCard k).card = n.choose k := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [← hpc]
        refine Finset.card_bij (fun y _ => Finset.univ.filter (fun i : Fin n => y i ≠ 0)) ?_ ?_ ?_
        · intro y hy
          refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          have hwt : (Finset.univ.filter (fun i : Fin n => y i ≠ 0)).card = hammingWt y := by
            unfold hammingWt; congr 1; ext i; simp
          rw [hwt]; exact (mem_filter.mp hy).2
        · intro y₁ _ y₂ _ h
          funext i
          have hi : y₁ i ≠ 0 ↔ y₂ i ≠ 0 := by have := Finset.ext_iff.mp h i; simpa using this
          have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases hz2 (y₁ i) with h1 | h1 <;> rcases hz2 (y₂ i) with h2 | h2 <;> simp_all
        · intro S hS
          have hwtS : hammingWt (fun i : Fin n => if i ∈ S then (1 : ZMod 2) else 0) = S.card := by
            unfold hammingWt
            have : Finset.univ.filter (fun i : Fin n => (if i ∈ S then (1 : ZMod 2) else 0) ≠ 0) = S := by
              ext i; simp
            convert congrArg Finset.card this
          refine ⟨fun i => if i ∈ S then 1 else 0,
            mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [hwtS, (Finset.mem_powersetCard.mp hS).2]; exact hk⟩,
              by rw [hwtS, (Finset.mem_powersetCard.mp hS).2]⟩, by ext i; simp⟩
      have hbi : ((range (J + 1)).biUnion (fun r => W (t - r))).card = ∑ r ∈ range (J + 1), (W (t - r)).card := by
        rw [Finset.card_biUnion]
        intro r₁ hr₁ r₂ hr₂ hne
        simp only [Function.onFun, Finset.disjoint_left, W, mem_filter]
        intro y hy1 hy2
        have h1 : r₁ ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hr₁)
        have h2 : r₂ ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hr₂)
        omega
      calc ∑ r ∈ range (J + 1), n.choose (t - r)
          = ∑ r ∈ range (J + 1), (W (t - r)).card := Finset.sum_congr rfl fun r _ => (hWcard (t - r) (Nat.sub_le _ _)).symm
        _ = ((range (J + 1)).biUnion (fun r => W (t - r))).card := hbi.symm
        _ ≤ (hammingBall (ZMod 2) n t).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
    exact_mod_cast hnat
  -- Combine with `binom_peak_sqrt_lower_bound` and `J + 1 ≥ √n / (1 + u √n)`!
  have hpeak := binom_peak_sqrt_lower_bound n t ht0 htn
  have hexp_eq : Real.exp (-(n : ℝ) * binEntNat θ) = θ ^ t * (1 - θ) ^ (n - t) := by
    have hθ0 : 0 < θ := lt_of_lt_of_le hθ₀ hθ_lb
    have h1θ : 0 < 1 - θ := by linarith
    have hpos : 0 < θ ^ t * (1 - θ) ^ (n - t) := by positivity
    rw [← Real.exp_log hpos]; congr 1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_sub (le_of_lt htn)]
    unfold binEntNat
    have ht_eq : (t : ℝ) = (n : ℝ) * θ := by dsimp [θ]; field_simp [ne_of_gt hn_pos]
    rw [ht_eq]; ring
  have hchoose_ge : Real.exp ((n : ℝ) * binEntNat θ) / (5 * Real.sqrt (n : ℝ)) ≤ (n.choose t : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : Real.exp (-(n : ℝ) * binEntNat θ) * Real.exp ((n : ℝ) * binEntNat θ) = 1 := by
      rw [← Real.exp_add]; simp
    have h1 : 1 / (5 * Real.sqrt (n : ℝ)) ≤ (n.choose t : ℝ) * Real.exp (-(n : ℝ) * binEntNat θ) := by
      rw [hexp_eq]; linarith [hpeak]
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos ((n : ℝ) * binEntNat θ)))
    rw [mul_assoc, hmul, mul_one, one_div_mul_eq_div, div_le_iff₀ (by positivity)] at h2
    linarith
  have hJ1_ge : Real.sqrt (n : ℝ) / (1 + u * Real.sqrt (n : ℝ)) ≤ ((J + 1 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (Real.sqrt (n : ℝ) / (1 + u * Real.sqrt (n : ℝ)))
    push_cast; linarith
  have hsum_ge : ((J + 1 : ℕ) : ℝ) * (Real.exp (-12 / θ₀) * (n.choose t : ℝ)) ≤ ((hammingBall (ZMod 2) n t).card : ℝ) := by
    calc ((J + 1 : ℕ) : ℝ) * (Real.exp (-12 / θ₀) * (n.choose t : ℝ))
        = ∑ _r ∈ range (J + 1), (Real.exp (-12 / θ₀) * (n.choose t : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ r ∈ range (J + 1), (n.choose (t - r) : ℝ) :=
          Finset.sum_le_sum fun r hr => hratio r (Nat.lt_succ_iff.mp (mem_range.mp hr))
      _ ≤ ((hammingBall (ZMod 2) n t).card : ℝ) := hK_ge_sum
  calc Real.exp (-12 / θ₀) / 5 * Real.exp ((n : ℝ) * binEntNat θ) / (1 + u * Real.sqrt (n : ℝ))
      = (Real.sqrt (n : ℝ) / (1 + u * Real.sqrt (n : ℝ))) *
          (Real.exp (-12 / θ₀) * (Real.exp ((n : ℝ) * binEntNat θ) / (5 * Real.sqrt (n : ℝ)))) := by
        field_simp [ne_of_gt hsq_pos, ne_of_gt (show 0 < 1 + u * Real.sqrt (n : ℝ) by positivity)]
    _ ≤ ((J + 1 : ℕ) : ℝ) * (Real.exp (-12 / θ₀) * (n.choose t : ℝ)) :=
        mul_le_mul hJ1_ge (mul_le_mul_of_nonneg_left hchoose_ge (le_of_lt (Real.exp_pos _)))
          (by positivity) (by positivity)
    _ ≤ ((hammingBall (ZMod 2) n t).card : ℝ) := hsum_ge

/-- Finite Chernoff bound for `j`-fold binary return probability (and balanced return probability)
under pointwise domination `1 / |K| ≤ L₀ * Q_θ` on `K`:
`P_j ≤ L₀^j * exp(-n * D_e(θ ‖ θ_j))` and `P_j^± ≤ 2 * L₀^j * exp(-n * D_e(θ ‖ θ_j))`,
where `θ_j = (1 - (1 - 2θ)^j) / 2`. -/
lemma binReturnProb_le_chernoff_plotkin (n t j : ℕ) (ht0 : 0 < t) (ht2 : 2 * t < n) (hj : 2 ≤ j)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀)
    (hdom : ∀ x ∈ hammingBall (ZMod 2) n t,
      1 / ((hammingBall (ZMod 2) n t).card : ℝ) ≤ L₀ * prodQ (ZMod 2) n ((t : ℝ) / (n : ℝ)) x) :
    let θ : ℝ := (t : ℝ) / (n : ℝ)
    let θj : ℝ := (1 - (1 - 2 * θ) ^ j) / 2
    binReturnProb n t j ≤ L₀ ^ j * Real.exp (-(n : ℝ) * binKLNat θ θj) ∧
    binBalancedReturnProb n t j ≤ 2 * L₀ ^ j * Real.exp (-(n : ℝ) * binKLNat θ θj) := by
  intro θ θj
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hθ0 : 0 < θ := div_pos (by positivity) hn_pos
  have hθ_half : θ < 1 / 2 := by
    dsimp [θ]; rw [div_lt_iff₀ hn_pos]
    have : (2 : ℝ) * (t : ℝ) < (n : ℝ) := by exact_mod_cast ht2
    linarith
  have h1θ : 0 < 1 - θ := by linarith
  have h12θ_pos : 0 < 1 - 2 * θ := by linarith
  have h12θ_lt1 : 1 - 2 * θ < 1 := by linarith
  have hθj_gt : θ < θj := by
    -- `θ_j - θ = (1 - 2θ) * (1 - (1 - 2θ)^{j - 1}) / 2 > 0`!
    have hpow_lt : (1 - 2 * θ) ^ j < 1 - 2 * θ := by
      have h1 : (1 - 2 * θ) ^ j ≤ (1 - 2 * θ) ^ 2 := pow_le_pow_of_le_one (le_of_lt h12θ_pos) (le_of_lt h12θ_lt1) hj
      nlinarith
    dsimp [θj]; linarith
  have hθj_lt : θj < 1 / 2 := by
    have hpow_pos : 0 < (1 - 2 * θ) ^ j := pow_pos h12θ_pos j
    dsimp [θj]; linarith
  have hθj0 : 0 < θj := lt_trans hθ0 hθj_gt
  have h1θj : 0 < 1 - θj := by linarith
  -- 1D `j`-fold Bernoulli convolution of `q1` has parameter `θj`!
  let q1 : ZMod 2 → ℝ := fun c => if c = 0 then 1 - θ else θ
  have h1D : ∀ (k : ℕ) (c : ZMod 2),
      ∑ u ∈ (Finset.univ : Finset (Fin k → ZMod 2)).filter (fun u => ∑ r, u r = c),
        ∏ r : Fin k, q1 (u r) =
      if c = 0 then (1 + (1 - 2 * θ) ^ k) / 2 else (1 - (1 - 2 * θ) ^ k) / 2 := by
    intro k
    induction k with
    | zero =>
      intro c
      rw [Finset.sum_filter]
      simp only [Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_zero, pow_zero]
      have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hz2 c with rfl | rfl
      · simp
      · have h01 : (0 : ZMod 2) ≠ 1 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp [h01, h10]
    | succ k ih =>
      intro c
      let e : (Fin (k + 1) → ZMod 2) ≃ ZMod 2 × (Fin k → ZMod 2) :=
        { toFun := fun u => (u 0, fun r => u r.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun u => by funext r; refine Fin.cases ?_ ?_ r <;> simp
          right_inv := fun ⟨a, v⟩ => by ext <;> simp }
      rw [Finset.sum_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hterm : ∀ (a : ZMod 2) (v : Fin k → ZMod 2),
          (if (∑ r : Fin (k + 1), e.symm (a, v) r) = c then ∏ r : Fin (k + 1), q1 (e.symm (a, v) r) else 0) =
          q1 a * (if (∑ r : Fin k, v r) = c - a then ∏ r : Fin k, q1 (v r) else 0) := by
        intro a v
        rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
        simp only [e, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ]
        have hiff : a + ∑ r : Fin k, v r = c ↔ ∑ r : Fin k, v r = c - a := by
          constructor
          · intro h; linear_combination h
          · intro h; rw [h]; abel
        by_cases h : ∑ r : Fin k, v r = c - a
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_filter, ih]
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
      have h00 : (0 : ZMod 2) - 0 = 0 := rfl
      have h01 : (0 : ZMod 2) - 1 ≠ 0 := by decide
      have h10 : (1 : ZMod 2) - 0 ≠ 0 := by decide
      have h11 : (1 : ZMod 2) - 1 = 0 := by decide
      have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
      have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hz2 c with rfl | rfl <;> simp [q1, pow_succ, h00, h01, h10, h11, h1ne0] <;> ring
  have hprodQ : ∀ x : Fin n → ZMod 2, prodQ (ZMod 2) n θ x = ∏ i : Fin n, q1 (x i) := by
    intro x
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n)) (fun i => x i ≠ 0)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i => x i ≠ 0), q1 (x i) = θ ^ hammingWt x := by
      rw [Finset.prod_congr rfl (g := fun _ => θ) (fun i hi => by simp [q1, (mem_filter.mp hi).2]), Finset.prod_const]
      congr 1; unfold hammingWt; congr 1; ext i; simp
    have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ x i ≠ 0), q1 (x i) = (1 - θ) ^ (n - hammingWt x) := by
      rw [Finset.prod_congr rfl (g := fun _ => 1 - θ) (fun i hi => by simp [q1, not_not.mp (mem_filter.mp hi).2]), Finset.prod_const]
      congr 1
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => x i ≠ 0)
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      have hw : (Finset.univ.filter (fun i => x i ≠ 0)).card = hammingWt x := by unfold hammingWt; congr 1; ext i; simp
      omega
    rw [h1, h2, mul_comm]; unfold prodQ
    simp only [ZMod.card, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one]
  -- Exact law of `∑_{r : Fin j} U_r` under `Q_θ^{\otimes j}` is `prodQ (ZMod 2) n θj`!
  have hconv_law : ∀ y : Fin n → ZMod 2,
      ∑ U ∈ (Finset.univ : Finset (Fin j → Fin n → ZMod 2)).filter (fun U => ∑ r, U r = y),
        ∏ r : Fin j, prodQ (ZMod 2) n θ (U r) =
      prodQ (ZMod 2) n θj y := by
    intro y
    let swap : (Fin j → Fin n → ZMod 2) ≃ (Fin n → Fin j → ZMod 2) := Equiv.piComm _
    rw [Finset.sum_filter, ← Equiv.sum_comp swap.symm]
    have hrew : ∀ V : Fin n → Fin j → ZMod 2,
        (if (∑ r : Fin j, swap.symm V r) = y then ∏ r : Fin j, prodQ (ZMod 2) n θ (swap.symm V r) else 0) =
        ∏ i : Fin n, (if (∑ r : Fin j, V i r) = y i then ∏ r : Fin j, q1 (V i r) else 0) := by
      intro V
      have hcond : (∑ r : Fin j, swap.symm V r) = y ↔ ∀ i : Fin n, (∑ r : Fin j, V i r) = y i := by
        constructor
        · intro h i; have := congrFun h i; simpa [swap] using this
        · intro h; funext i; simpa [swap] using h i
      by_cases hc : ∀ i : Fin n, (∑ r : Fin j, V i r) = y i
      · rw [if_pos (hcond.mpr hc)]
        simp_rw [hprodQ]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ => by rw [if_pos (hc i)]; rfl
      · rw [if_neg (fun h => hc (hcond.mp h))]
        push_neg at hc
        rcases hc with ⟨i₀, hi₀⟩
        exact (Finset.prod_eq_zero (mem_univ i₀) (if_neg hi₀)).symm
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (i : Fin n) (u : Fin j → ZMod 2) =>
      if (∑ r : Fin j, u r) = y i then ∏ r : Fin j, q1 (u r) else 0)]
    have hq_j : ∀ i : Fin n,
        ∑ u : Fin j → ZMod 2, (if (∑ r : Fin j, u r) = y i then ∏ r : Fin j, q1 (u r) else 0) =
        if y i = 0 then 1 - θj else θj := fun i => by
      rw [← Finset.sum_filter, h1D j (y i)]
      dsimp [θj]; split_ifs <;> ring
    simp_rw [hq_j]
    -- Product of `if y i = 0 then 1 - θj else θj` equals `prodQ (ZMod 2) n θj y`!
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n)) (fun i => y i ≠ 0)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i => y i ≠ 0), (if y i = 0 then 1 - θj else θj) = θj ^ hammingWt y := by
      rw [Finset.prod_congr rfl (g := fun _ => θj) (fun i hi => by simp [(mem_filter.mp hi).2]), Finset.prod_const]
      congr 1; unfold hammingWt; congr 1; ext i; simp
    have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ y i ≠ 0), (if y i = 0 then 1 - θj else θj) = (1 - θj) ^ (n - hammingWt y) := by
      rw [Finset.prod_congr rfl (g := fun _ => 1 - θj) (fun i hi => by simp [not_not.mp (mem_filter.mp hi).2]), Finset.prod_const]
      congr 1
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => y i ≠ 0)
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      have hw : (Finset.univ.filter (fun i => y i ≠ 0)).card = hammingWt y := by unfold hammingWt; congr 1; ext i; simp
      omega
    rw [h1, h2, mul_comm]; unfold prodQ
    simp only [ZMod.card, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one]
  -- Chernoff lower-tail bound for `prodQ (ZMod 2) n θj` on `hammingBall (ZMod 2) n t` (and upper-tail on `1 + K`)!
  have hchernoff_low : ∑ y ∈ hammingBall (ZMod 2) n t, prodQ (ZMod 2) n θj y ≤
      Real.exp (-(n : ℝ) * binKLNat θ θj) := by
    let s : ℝ := θ * (1 - θj) / (θj * (1 - θ))
    have hs0 : 0 < s := by dsimp [s]; positivity
    have hs1 : s < 1 := by dsimp [s]; rw [div_lt_one (by positivity)]; nlinarith
    have hprod_s : ∑ y : Fin n → ZMod 2, prodQ (ZMod 2) n θj y * s ^ hammingWt y = ((1 - θj) + θj * s) ^ n := by
      have hterm : ∀ y : Fin n → ZMod 2,
          prodQ (ZMod 2) n θj y * s ^ hammingWt y = ∏ i : Fin n, (if y i = 0 then 1 - θj else θj * s) := by
        intro y
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n)) (fun i => y i ≠ 0)]
        have h1 : ∏ i ∈ Finset.univ.filter (fun i => y i ≠ 0), (if y i = 0 then 1 - θj else θj * s) = (θj * s) ^ hammingWt y := by
          rw [Finset.prod_congr rfl (g := fun _ => θj * s) (fun i hi => by simp [(mem_filter.mp hi).2]), Finset.prod_const]
          congr 1; unfold hammingWt; congr 1; ext i; simp
        have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ y i ≠ 0), (if y i = 0 then 1 - θj else θj * s) = (1 - θj) ^ (n - hammingWt y) := by
          rw [Finset.prod_congr rfl (g := fun _ => 1 - θj) (fun i hi => by simp [not_not.mp (mem_filter.mp hi).2]), Finset.prod_const]
          congr 1
          have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => y i ≠ 0)
          simp only [Finset.card_univ, Fintype.card_fin] at hc
          have hw : (Finset.univ.filter (fun i => y i ≠ 0)).card = hammingWt y := by unfold hammingWt; congr 1; ext i; simp
          omega
        rw [h1, h2, mul_pow]; unfold prodQ
        simp only [ZMod.card, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one]; ring
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_ : Fin n) (a : ZMod 2) => if a = 0 then 1 - θj else θj * s)]
      have hsum1 : ∑ a : ZMod 2, (if a = 0 then 1 - θj else θj * s) = (1 - θj) + θj * s := by
        have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
        rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]; simp
      simp [hsum1]
    have hle_s : ∑ y ∈ hammingBall (ZMod 2) n t, prodQ (ZMod 2) n θj y ≤
        s ^ (-((t : ℝ))) * ((1 - θj) + θj * s) ^ n := by
      have h1 : s ^ t * ∑ y ∈ hammingBall (ZMod 2) n t, prodQ (ZMod 2) n θj y ≤ ((1 - θj) + θj * s) ^ n := by
        rw [← hprod_s, Finset.mul_sum]
        calc ∑ y ∈ hammingBall (ZMod 2) n t, s ^ t * prodQ (ZMod 2) n θj y
            ≤ ∑ y ∈ hammingBall (ZMod 2) n t, prodQ (ZMod 2) n θj y * s ^ hammingWt y := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hwt : hammingWt y ≤ t := (mem_filter.mp hy).2
              have hsp : s ^ t ≤ s ^ hammingWt y := pow_le_pow_of_le_one (le_of_lt hs0) (le_of_lt hs1) hwt
              have hQnn : 0 ≤ prodQ (ZMod 2) n θj y := by unfold prodQ; simp [ZMod.card]; positivity
              rw [mul_comm (s ^ t)]
              exact mul_le_mul_of_nonneg_left hsp hQnn
          _ ≤ ∑ y : Fin n → ZMod 2, prodQ (ZMod 2) n θj y * s ^ hammingWt y :=
              Finset.sum_le_univ_sum_of_nonneg fun y => by unfold prodQ; simp [ZMod.card]; positivity
      rw [Real.rpow_neg (le_of_lt hs0), Real.rpow_natCast, inv_mul_eq_div, le_div_iff₀' (pow_pos hs0 t)]
      exact h1
    have hexp_eq : s ^ (-((t : ℝ))) * ((1 - θj) + θj * s) ^ n = Real.exp (-(n : ℝ) * binKLNat θ θj) := by
      have hsum_eq : (1 - θj) + θj * s = (1 - θj) / (1 - θ) := by
        dsimp [s]; field_simp [ne_of_gt hθj0, ne_of_gt h1θ]; ring
      rw [hsum_eq]
      have hpos : 0 < s ^ (-((t : ℝ))) * ((1 - θj) / (1 - θ)) ^ n := by positivity
      rw [← Real.exp_log hpos]; congr 1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hs0, Real.log_pow,
        Real.log_div (ne_of_gt h1θj) (ne_of_gt h1θ)]
      have hlogs : Real.log s = Real.log (θ / θj) - Real.log ((1 - θ) / (1 - θj)) := by
        dsimp [s]
        rw [show θ * (1 - θj) / (θj * (1 - θ)) = (θ / θj) / ((1 - θ) / (1 - θj)) by
          field_simp [ne_of_gt hθj0, ne_of_gt h1θ, ne_of_gt h1θj],
          Real.log_div (by positivity) (by positivity)]
      rw [hlogs, Real.log_div (ne_of_gt h1θ) (ne_of_gt h1θj)]
      unfold binKLNat
      have ht_eq : (t : ℝ) = (n : ℝ) * θ := by dsimp [θ]; field_simp [ne_of_gt hn_pos]
      rw [ht_eq, Real.log_div (ne_of_gt h1θ) (ne_of_gt h1θj)]; ring
    linarith
  -- Step 1: Bound `binReturnProb n t j` using `hdom`, `hconv_law`, `hchernoff_low`!
  let K := hammingBall (ZMod 2) n t
  have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast card_hammingBall_pos (F := ZMod 2) n t
  have hP_le : binReturnProb n t j ≤ L₀ ^ j * Real.exp (-(n : ℝ) * binKLNat θ θj) := by
    rw [← subsetReturnProb_hammingBall]
    unfold subsetReturnProb
    have hrew : ((Finset.univ.filter (fun U : Fin j → ↥K => (∑ r : Fin j, (U r).1) ∈ K)).card : ℝ) / (K.card : ℝ) ^ j =
        ∑ U : Fin j → ↥K, if (∑ r : Fin j, (U r).1) ∈ K then ∏ _r : Fin j, (1 / (K.card : ℝ)) else 0 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.card_filter, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun U _ => by split_ifs <;> simp [inv_pow, div_eq_mul_inv]
    change ((Finset.univ.filter (fun U : Fin j → ↥K => (∑ r : Fin j, (U r).1) ∈ K)).card : ℝ) / (K.card : ℝ) ^ j ≤ _
    rw [hrew]
    calc ∑ U : Fin j → ↥K, (if (∑ r : Fin j, (U r).1) ∈ K then ∏ _r : Fin j, (1 / (K.card : ℝ)) else 0)
        ≤ ∑ U : Fin j → ↥K, (if (∑ r : Fin j, (U r).1) ∈ K then
            ∏ r : Fin j, (L₀ * prodQ (ZMod 2) n θ (U r).1) else 0) := by
          refine Finset.sum_le_sum fun U _ => ?_
          split_ifs
          · gcongr; exact hdom (U _).1 (U _).2
          · exact le_rfl
      _ ≤ ∑ U : Fin j → Fin n → ZMod 2, (if (∑ r : Fin j, U r) ∈ K then
            ∏ r : Fin j, (L₀ * prodQ (ZMod 2) n θ (U r)) else 0) := by
          have hinj : Function.Injective (fun U : Fin j → ↥K => fun r : Fin j => (U r).1) :=
            fun U₁ U₂ h => funext fun r => Subtype.ext (congrFun h r)
          rw [← Finset.sum_image (f := fun U : Fin j → Fin n → ZMod 2 =>
            if (∑ r : Fin j, U r) ∈ K then ∏ r : Fin j, (L₀ * prodQ (ZMod 2) n θ (U r)) else 0)
            (g := fun U : Fin j → ↥K => fun r : Fin j => (U r).1) (fun _ _ _ _ h => hinj h)]
          refine Finset.sum_le_univ_sum_of_nonneg fun U => ?_
          split_ifs
          · exact Finset.prod_nonneg fun r _ => by
              have : 0 ≤ prodQ (ZMod 2) n θ (U r) := by unfold prodQ; simp [ZMod.card]; positivity
              positivity
          · exact le_rfl
      _ = L₀ ^ j * ∑ y ∈ K, ∑ U ∈ (Finset.univ : Finset (Fin j → Fin n → ZMod 2)).filter (fun U => ∑ r, U r = y),
            ∏ r : Fin j, prodQ (ZMod 2) n θ (U r) := by
          have hpull : ∀ U : Fin j → Fin n → ZMod 2,
              (if (∑ r : Fin j, U r) ∈ K then ∏ r : Fin j, (L₀ * prodQ (ZMod 2) n θ (U r)) else 0) =
              L₀ ^ j * (if (∑ r : Fin j, U r) ∈ K then ∏ r : Fin j, prodQ (ZMod 2) n θ (U r) else 0) := fun U => by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            split_ifs <;> ring
          simp_rw [hpull, ← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_filter]
          have hpart : (Finset.univ : Finset (Fin j → Fin n → ZMod 2)).filter (fun U => (∑ r, U r) ∈ K) =
              K.biUnion (fun y => Finset.univ.filter (fun U => ∑ r, U r = y)) := by
            ext U; simp
          rw [hpart, Finset.sum_biUnion]
          intro y₁ _ y₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
          intro U h1 h2; exact hne (h1.symm.trans h2)
      _ = L₀ ^ j * ∑ y ∈ K, prodQ (ZMod 2) n θj y := by simp_rw [hconv_law]
      _ ≤ L₀ ^ j * Real.exp (-(n : ℝ) * binKLNat θ θj) :=
          mul_le_mul_of_nonneg_left hchernoff_low (pow_nonneg hL₀ j)
  -- Step 2: Bound `binBalancedReturnProb n t j`!
  -- By Fourier parity: `P_j^± = 2 a ∑_{wt(w) even} Û(w)^{j+1}`, and `1 + K` has `prodQ (1 + y) ≤ prodQ y` (since `θj < 1/2`)!
  -- Directly: for `U_1, ..., U_j ~ Unif(K)` and `J_1, ..., J_j ~ Bern(1/2)`, `(∑ U_r + (∑ J_r) 1) ∈ K_±` iff `∑ U_r ∈ K_±`!
  -- So `P_j^± = Pr_{U ~ Unif(K)^j}[∑ U_r ∈ K] + Pr_{U ~ Unif(K)^j}[∑ U_r ∈ 1 + K]`!
  -- And on `1 + K`, `wt(1 + y) = n - wt(y) ≥ n - t > t ≥ wt(y)` while `θj < 1/2`, so `prodQ θj (1 + y) ≤ prodQ θj y`!
  have hPbal_le : binBalancedReturnProb n t j ≤ 2 * L₀ ^ j * Real.exp (-(n : ℝ) * binKLNat θ θj) := by
    -- Show `P_j^± = Pr_{U ~ Unif(K)^j}[∑ U_r ∈ K_±]` by factoring `K_± ≃ ZMod 2 × K`!
    let Kpm := balancedBall n t
    have hKpm_card : Kpm.card = 2 * K.card := card_balancedBall ht2
    have hbal_eq : binBalancedReturnProb n t j =
        ((Finset.univ.filter (fun U : Fin j → ↥K => (∑ r : Fin j, (U r).1) ∈ Kpm)).card : ℝ) / (K.card : ℝ) ^ j := by
      -- Map `(b, x) : ZMod 2 × ↥K` bijectively to `↥Kpm` via `x + b • 1`!
      let ones : Fin n → ZMod 2 := fun _ => 1
      let φ : ZMod 2 × ↥K → ↥Kpm := fun p =>
        ⟨if p.1 = 0 then p.2.1 else ones + p.2.1, by
          dsimp [Kpm, balancedBall]
          split_ifs
          · exact Finset.mem_union_left _ p.2.2
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.2.1, p.2.2, rfl⟩)⟩
      have hφ_inj : Function.Injective φ := by
        rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h
        have hv := congrArg Subtype.val h
        have hz2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
        rcases hz2 b₁ with rfl | rfl <;> rcases hz2 b₂ with rfl | rfl
        · simp [φ] at hv; exact Prod.ext rfl hv
        · simp only [φ, ↓reduceIte, one_ne_zero] at hv
          exact absurd (Finset.mem_image.mpr ⟨x₂.1, x₂.2, hv.symm⟩)
            (Finset.disjoint_left.mp (balancedBall_disjoint ht2) x₁.2)
        · simp only [φ, ↓reduceIte, one_ne_zero] at hv
          exact absurd (Finset.mem_image.mpr ⟨x₁.1, x₁.2, hv⟩)
            (Finset.disjoint_left.mp (balancedBall_disjoint ht2) x₂.2)
        · simp only [φ, ↓reduceIte, one_ne_zero] at hv
          have hx : x₁.1 = x₂.1 := by
            funext i; have hi := congrFun hv i; simp only [Pi.add_apply, ones] at hi
            exact (by decide : ∀ u v : ZMod 2, 1 + u = 1 + v → u = v) _ _ hi
          exact Prod.ext rfl (Subtype.ext hx)
      have hφ_bij : Function.Bijective φ :=
        (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
          rw [Fintype.card_prod, ZMod.card, Fintype.card_coe, Fintype.card_coe, hKpm_card]⟩
      let eφ : (Fin j → ↥Kpm) ≃ (Fin j → ZMod 2) × (Fin j → ↥K) :=
        (Equiv.piCongrRight (fun _ => (Equiv.ofBijective φ hφ_bij).symm)).trans (Equiv.arrowProdEquivProdArrow _ _ _)
      have hmem_iff : ∀ (B : Fin j → ZMod 2) (U : Fin j → ↥K),
          (∑ r : Fin j, (eφ.symm (B, U) r).1) ∈ Kpm ↔ (∑ r : Fin j, (U r).1) ∈ Kpm := by
        intro B U
        have hsum : (∑ r : Fin j, (eφ.symm (B, U) r).1) = (∑ r : Fin j, (U r).1) + (∑ r : Fin j, B r) • ones := by
          have hterm : ∀ r : Fin j, (eφ.symm (B, U) r).1 = (U r).1 + B r • ones := fun r => by
            change (φ (B r, U r)).1 = _
            have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
            rcases hz2 (B r) with h | h <;> simp [φ, h, add_comm]
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul]
        rw [hsum]
        have hshift : ∀ y : Fin n → ZMod 2, y + ones ∈ Kpm ↔ y ∈ Kpm := fun y => by
          dsimp [Kpm, balancedBall]
          simp only [Finset.mem_union, Finset.mem_image]
          constructor
          · rintro (h | ⟨x, hx, hxy⟩)
            · exact Or.inr ⟨y + ones, h, by funext i; simp only [Pi.add_apply, ones]; exact (by decide : ∀ a : ZMod 2, 1 + (a + 1) = a) _⟩
            · have hyx : y = x := by
                funext i; have hi := congrFun hxy i; simp only [Pi.add_apply, ones] at hi
                exact (by decide : ∀ u v : ZMod 2, 1 + u = v + 1 → v = u) _ _ hi
              exact Or.inl (hyx ▸ hx)
          · rintro (h | ⟨x, hx, rfl⟩)
            · exact Or.inr ⟨y, h, by funext i; simp only [Pi.add_apply, ones]; exact add_comm _ _⟩
            · exact Or.inl (by convert hx using 1; funext i; simp only [Pi.add_apply, ones]; exact (by decide : ∀ a : ZMod 2, 1 + a + 1 = a) _)
        have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        rcases hz2 (∑ r : Fin j, B r) with h | h
        · simp [h]
        · simp [h, hshift]
      unfold binBalancedReturnProb subsetReturnProb
      have hcard_eq : (Finset.univ.filter (fun V : Fin j → ↥Kpm => (∑ r : Fin j, (V r).1) ∈ Kpm)).card =
          2 ^ j * (Finset.univ.filter (fun U : Fin j → ↥K => (∑ r : Fin j, (U r).1) ∈ Kpm)).card := by
        have h1 : (Finset.univ.filter (fun V : Fin j → ↥Kpm => (∑ r : Fin j, (V r).1) ∈ Kpm)).card =
            ((Finset.univ : Finset (Fin j → ZMod 2)) ×ˢ
              (Finset.univ.filter (fun U : Fin j → ↥K => (∑ r : Fin j, (U r).1) ∈ Kpm))).card := by
          refine Finset.card_bij (fun V _ => eφ V) ?_ (fun _ _ _ _ h => eφ.injective h) ?_
          · intro V hV
            refine Finset.mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
            have h := (mem_filter.mp hV).2
            rw [← eφ.symm_apply_apply V] at h
            exact (hmem_iff (eφ V).1 (eφ V).2).mp h
          · rintro ⟨B, U⟩ hBU
            refine ⟨eφ.symm (B, U), mem_filter.mpr ⟨mem_univ _, (hmem_iff B U).mpr (mem_filter.mp (Finset.mem_product.mp hBU).2).2⟩, by simp⟩
        rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [hcard_eq, hKpm_card]
      push_cast; rw [mul_pow]; field_simp [pow_ne_zero j (by norm_num : (2 : ℝ) ≠ 0)]
    -- Now bound `∑ y ∈ Kpm, prodQ θj y ≤ 2 * ∑ y ∈ K, prodQ θj y` (since `θj < 1/2` implies `prodQ θj (1 + y) ≤ prodQ θj y`)!
    have hKpm_Q : ∑ y ∈ Kpm, prodQ (ZMod 2) n θj y ≤ 2 * ∑ y ∈ K, prodQ (ZMod 2) n θj y := by
      dsimp [Kpm, balancedBall]
      rw [Finset.sum_union (balancedBall_disjoint ht2), Finset.sum_image (fun x _ y _ h => by
        funext i; have hi := congrFun h i; simp only [Pi.add_apply] at hi
        exact (by decide : ∀ a b : ZMod 2, 1 + a = 1 + b → a = b) _ _ hi)]
      have hcomp_le : ∑ x ∈ K, prodQ (ZMod 2) n θj ((fun _ => 1) + x) ≤ ∑ x ∈ K, prodQ (ZMod 2) n θj x := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hwx : hammingWt x ≤ t := (mem_filter.mp hx).2
        have hsum_wt : hammingWt ((fun _ : Fin n => (1 : ZMod 2)) + x) = n - hammingWt x := by
          have hadd : hammingWt x + hammingWt ((fun _ : Fin n => (1 : ZMod 2)) + x) = n := by
            unfold hammingWt; simp only [Finset.card_filter, ← Finset.sum_add_distrib]
            refine (Finset.sum_congr rfl fun i _ => ?_).trans (by simp : (∑ _i : Fin n, (1 : ℕ)) = n)
            have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
            rcases hz2 (x i) with h | h <;> simp [Pi.add_apply, h, show (1 : ZMod 2) + 1 = 0 by decide]
          omega
        unfold prodQ
        simp only [ZMod.card, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one, hsum_wt]
        have hwx_le_n : hammingWt x ≤ n := by omega
        rw [Nat.sub_sub_self hwx_le_n]
        have hdiff : n - hammingWt x = hammingWt x + (n - 2 * hammingWt x) := by omega
        rw [hdiff, pow_add θj, pow_add (1 - θj)]
        have hpow : θj ^ (n - 2 * hammingWt x) ≤ (1 - θj) ^ (n - 2 * hammingWt x) :=
          pow_le_pow_left₀ (le_of_lt hθj0) (by linarith) _
        calc (1 - θj) ^ hammingWt x * (θj ^ hammingWt x * θj ^ (n - 2 * hammingWt x))
            = ((1 - θj) ^ hammingWt x * θj ^ hammingWt x) * θj ^ (n - 2 * hammingWt x) := by ring
          _ ≤ ((1 - θj) ^ hammingWt x * θj ^ hammingWt x) * (1 - θj) ^ (n - 2 * hammingWt x) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = (1 - θj) ^ hammingWt x * (1 - θj) ^ (n - 2 * hammingWt x) * θj ^ hammingWt x := by ring
      linarith
    rw [hbal_eq]
    have hrew : ((Finset.univ.filter (fun U : Fin j → ↥K => (∑ r : Fin j, (U r).1) ∈ Kpm)).card : ℝ) / (K.card : ℝ) ^ j =
        ∑ U : Fin j → ↥K, if (∑ r : Fin j, (U r).1) ∈ Kpm then ∏ _r : Fin j, (1 / (K.card : ℝ)) else 0 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.card_filter, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun U _ => by split_ifs <;> simp [inv_pow, div_eq_mul_inv]
    rw [hrew]
    calc ∑ U : Fin j → ↥K, (if (∑ r : Fin j, (U r).1) ∈ Kpm then ∏ _r : Fin j, (1 / (K.card : ℝ)) else 0)
        ≤ ∑ U : Fin j → ↥K, (if (∑ r : Fin j, (U r).1) ∈ Kpm then
            ∏ r : Fin j, (L₀ * prodQ (ZMod 2) n θ (U r).1) else 0) := by
          refine Finset.sum_le_sum fun U _ => ?_
          split_ifs
          · gcongr; exact hdom (U _).1 (U _).2
          · exact le_rfl
      _ ≤ ∑ U : Fin j → Fin n → ZMod 2, (if (∑ r : Fin j, U r) ∈ Kpm then
            ∏ r : Fin j, (L₀ * prodQ (ZMod 2) n θ (U r)) else 0) := by
          have hinj : Function.Injective (fun U : Fin j → ↥K => fun r : Fin j => (U r).1) :=
            fun U₁ U₂ h => funext fun r => Subtype.ext (congrFun h r)
          rw [← Finset.sum_image (f := fun U : Fin j → Fin n → ZMod 2 =>
            if (∑ r : Fin j, U r) ∈ Kpm then ∏ r : Fin j, (L₀ * prodQ (ZMod 2) n θ (U r)) else 0)
            (g := fun U : Fin j → ↥K => fun r : Fin j => (U r).1) (fun _ _ _ _ h => hinj h)]
          refine Finset.sum_le_univ_sum_of_nonneg fun U => ?_
          split_ifs
          · exact Finset.prod_nonneg fun r _ => by
              have : 0 ≤ prodQ (ZMod 2) n θ (U r) := by unfold prodQ; simp [ZMod.card]; positivity
              positivity
          · exact le_rfl
      _ = L₀ ^ j * ∑ y ∈ Kpm, prodQ (ZMod 2) n θj y := by
          have hpull : ∀ U : Fin j → Fin n → ZMod 2,
              (if (∑ r : Fin j, U r) ∈ Kpm then ∏ r : Fin j, (L₀ * prodQ (ZMod 2) n θ (U r)) else 0) =
              L₀ ^ j * (if (∑ r : Fin j, U r) ∈ Kpm then ∏ r : Fin j, prodQ (ZMod 2) n θ (U r) else 0) := fun U => by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            split_ifs <;> ring
          simp_rw [hpull, ← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_filter]
          have hpart : (Finset.univ : Finset (Fin j → Fin n → ZMod 2)).filter (fun U => (∑ r, U r) ∈ Kpm) =
              Kpm.biUnion (fun y => Finset.univ.filter (fun U => ∑ r, U r = y)) := by
            ext U; simp
          rw [hpart, Finset.sum_biUnion]
          · exact Finset.sum_congr rfl fun y _ => hconv_law y
          · intro y₁ _ y₂ _ hne
            simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
            intro U h1 h2; exact hne (h1.symm.trans h2)
      _ ≤ L₀ ^ j * (2 * ∑ y ∈ K, prodQ (ZMod 2) n θj y) := mul_le_mul_of_nonneg_left hKpm_Q (pow_nonneg hL₀ j)
      _ ≤ L₀ ^ j * (2 * Real.exp (-(n : ℝ) * binKLNat θ θj)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hchernoff_low (by norm_num)) (pow_nonneg hL₀ j)
      _ = 2 * L₀ ^ j * Real.exp (-(n : ℝ) * binKLNat θ θj) := by ring
  exact ⟨hP_le, hPbal_le⟩

set_option maxHeartbeats 4000000 in
/-- **Lemma 4(a) + 4(c) (Interior and Plotkin moderate-deviation regime):**
Fix `θ₀ ∈ (0, 1/2)`, suppose eventually `θ₀ ≤ t_n / n < 1/2` and `n (1/2 - t_n/n)^2 → ∞`.
Then `B_n = Θ_{θ₀}(n u_n^2)` and there exist `c₀, C₀ > 0` depending only on `θ₀` such that
eventually there is an odd integer `j₀ ≤ C₀ * log B_n` with:
- for `2 ≤ j < j₀`: `P_j ≤ exp(-c₀ B + C₀ (log B)^2)` and `P_j^± ≤ 2 exp(-c₀ B + C₀ (log B)^2)`;
- for `j ≥ j₀`: `P_j ≤ exp(-B + C₀ (log B)^2)` and `P_j^± ≤ exp(-(B - log 2) + C₀ (log B)^2)`. -/
theorem app_returns_interior_plotkin_kl (θ₀ : ℝ) (hθ₀ : 0 < θ₀) (hθ₀' : θ₀ < 1 / 2)
    (t : ℕ → ℕ)
    (ht_range : ∀ᶠ n : ℕ in atTop, θ₀ ≤ (t n : ℝ) / (n : ℝ) ∧ (t n : ℝ) / (n : ℝ) < 1 / 2)
    (hnu2 : Tendsto (fun n : ℕ => (n : ℝ) * (1 / 2 - (t n : ℝ) / (n : ℝ)) ^ 2) atTop atTop) :
    ∃ c₀ > 0, ∃ C₀ > 0, ∀ᶠ n : ℕ in atTop,
      let a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
      let B : ℝ := -Real.log a
      let u : ℝ := 1 / 2 - (t n : ℝ) / (n : ℝ)
      let KL := binKLNat ((t n : ℝ) / (n : ℝ)) (1 / 2)
      (n : ℝ) * KL ≤ B ∧ B ≤ (n : ℝ) * KL + C₀ * Real.log B ∧
      2 * (n : ℝ) * u ^ 2 ≤ B ∧ B ≤ 5 * (n : ℝ) * u ^ 2 ∧
      ∃ j₀ : ℕ, Odd j₀ ∧ (j₀ : ℝ) ≤ C₀ * Real.log B ∧
        (∀ j, 2 ≤ j → j < j₀ →
          binReturnProb n (t n) j ≤ Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2) ∧
          binBalancedReturnProb n (t n) j ≤ 2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2)) ∧
        (∀ j, j₀ ≤ j →
          binReturnProb n (t n) j ≤ Real.exp (-B + C₀ * (Real.log B) ^ 2) ∧
          binBalancedReturnProb n (t n) j ≤ Real.exp (-(B - Real.log 2) + C₀ * (Real.log B) ^ 2)) := by
  obtain ⟨cK, hcK_pos, N₀, hK_plotkin⟩ := card_binHammingBall_ge_plotkin θ₀ hθ₀ hθ₀'
  have h12θ₀_pos : 0 < 1 - 2 * θ₀ := by linarith
  have h12θ₀_lt1 : 1 - 2 * θ₀ < 1 := by linarith
  have hlog_neg : Real.log (1 - 2 * θ₀) < 0 := Real.log_neg h12θ₀_pos h12θ₀_lt1
  let C₁ : ℝ := 1 / (-Real.log (1 - 2 * θ₀))
  have hC₁_pos : 0 < C₁ := div_pos one_pos (by linarith)
  let c₀ : ℝ := (8 / 5) * θ₀ ^ 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  -- Choose `C₀` large enough to absorb `C₁ + 5` and `(C₁ + 5) * (|log(2/cK)| + 2) + 5`!
  let C_L : ℝ := |Real.log (2 / cK)| + 2
  let C₀ : ℝ := (C₁ + 6) * (C_L + 2) + 10
  have hC₀_pos : 0 < C₀ := by dsimp [C₀, C_L]; positivity
  refine ⟨c₀, hc₀_pos, C₀, hC₀_pos, ?_⟩
  -- For sufficiently large `n`: `N₀ ≤ n`, `n * u^2 ≥ max(100, 10 / cK^2)`, `θ₀ ≤ θ < 1/2`!
  have hM : Tendsto (fun n : ℕ => (n : ℝ) * (1 / 2 - (t n : ℝ) / (n : ℝ)) ^ 2) atTop atTop := hnu2
  let M : ℝ := max 100 (Real.exp (2 * C_L + 10))
  filter_upwards [ht_range, eventually_ge_atTop (max N₀ 4), hM.eventually (Filter.eventually_ge_atTop M)] with n htn hn hnu2_ge
  intro a B u
  have hN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set θ : ℝ := (t n : ℝ) / (n : ℝ)
  have hθ_lb : θ₀ ≤ θ := htn.1
  have hθ_ub : θ < 1 / 2 := htn.2
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have ht0 : 0 < t n := by
    by_contra h0; push_neg at h0
    have : t n = 0 := by omega
    dsimp [θ] at hθ_lb; rw [this] at hθ_lb; simp at hθ_lb; linarith
  have ht2 : 2 * t n < n := by
    dsimp [θ] at hθ_ub; rw [div_lt_iff₀ hn_pos] at hθ_ub
    exact_mod_cast (show (2 : ℝ) * (t n : ℝ) < (n : ℝ) by linarith)
  have hnu2_100 : 100 ≤ (n : ℝ) * u ^ 2 := le_trans (le_max_left _ _) hnu2_ge
  have hnu2_exp : Real.exp (2 * C_L + 10) ≤ (n : ℝ) * u ^ 2 := le_trans (le_max_right _ _) hnu2_ge
  -- KL bounds: `2 u^2 ≤ binKLNat θ (1/2) ≤ 4 u^2` and `binKLNat θ (1/2) = log 2 - binEntNat θ`!
  have hKL_eq : binKLNat θ (1 / 2) = Real.log 2 - binEntNat θ := by
    have hθ0 : 0 < θ := by linarith
    have h1θ : 0 < 1 - θ := by linarith
    unfold binKLNat binEntNat
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
      Real.log_div hθ0.ne' (by norm_num : (1 / 2 : ℝ) ≠ 0),
      Real.log_div h1θ.ne' (by norm_num : (1 / 2 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
    ring
  have hKL_lb : 2 * u ^ 2 ≤ binKLNat θ (1 / 2) := by
    have hθ0 : 0 < θ := by linarith
    have h : 2 * (θ - 1 / 2) ^ 2 ≤ binKLNat θ (1 / 2) :=
      binKLNat_ge_two_sq hθ0 (by linarith) (by norm_num) (by norm_num)
    have hsq : (θ - 1 / 2) ^ 2 = u ^ 2 := by dsimp [u]; ring
    linarith
  have hKL_ub : binKLNat θ (1 / 2) ≤ 4 * u ^ 2 := by
    unfold binKLNat
    have h1 : θ / (1 / 2 : ℝ) = 1 - 2 * u := by dsimp [u]; ring
    have h2 : (1 - θ) / (1 - (1 / 2 : ℝ)) = 1 + 2 * u := by dsimp [u]; ring
    rw [h1, h2]
    have hlog1 : Real.log (1 - 2 * u) ≤ -2 * u := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 - 2 * u by dsimp [u]; linarith); linarith
    have hlog2 : Real.log (1 + 2 * u) ≤ 2 * u := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * u by linarith); linarith
    have hθ_eq : θ = 1 / 2 - u := by dsimp [u]; ring
    have h1θ_eq : 1 - θ = 1 / 2 + u := by dsimp [u]; ring
    have hθ_nn : 0 ≤ θ := by linarith
    have h1θ_nn : 0 ≤ 1 - θ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hlog1 hθ_nn, mul_le_mul_of_nonneg_left hlog2 h1θ_nn]
  -- Relate `B` to `n * binKLNat θ (1/2)`:
  have hK_pos : (0 : ℝ) < (hammingBall (ZMod 2) n (t n)).card := by
    exact_mod_cast card_hammingBall_pos (F := ZMod 2) n (t n)
  have hK_ub := card_binHammingBall_le_exp_ent n (t n) ht0 (by omega)
  have hK_lb := hK_plotkin n (t n) hN₀ hθ_lb hθ_ub
  have hB_ge_KL : (n : ℝ) * binKLNat θ (1 / 2) ≤ B := by
    have hlogK : Real.log ((hammingBall (ZMod 2) n (t n)).card : ℝ) ≤ (n : ℝ) * binEntNat θ := by
      have := Real.log_le_log hK_pos hK_ub; rwa [Real.log_exp] at this
    dsimp [B, a]
    rw [Real.log_div (ne_of_gt hK_pos) (by positivity), Real.log_pow, hKL_eq]
    linarith
  have hB_lb : 2 * (n : ℝ) * u ^ 2 ≤ B := by nlinarith
  have hB_ge_200 : 200 ≤ B := by linarith
  have hlogB_ge1 : 1 ≤ Real.log B := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_of_lt (lt_trans Real.exp_one_lt_d9 (by linarith))
  -- Pointwise domination constant `L₀ = (1 + u √n) / cK`:
  let L₀ : ℝ := (1 + u * Real.sqrt (n : ℝ)) / cK
  have hL₀_pos : 0 < L₀ := by dsimp [L₀]; positivity
  have hL₀_le : L₀ ≤ (2 / cK) * Real.sqrt B := by
    have hu_sq : u * Real.sqrt (n : ℝ) ≤ Real.sqrt B := by
      rw [← Real.sqrt_sq (le_of_lt hu_pos), ← Real.sqrt_mul (sq_nonneg u)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h1_le : 1 ≤ Real.sqrt B := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    dsimp [L₀]
    rw [div_le_iff₀ hcK_pos]
    have : 2 / cK * Real.sqrt B * cK = 2 * Real.sqrt B := by field_simp [ne_of_gt hcK_pos]
    rw [this]; linarith
  have hlogL₀_le : Real.log L₀ ≤ C_L * Real.log B := by
    have h1 : Real.log L₀ ≤ Real.log (2 / cK) + (1 / 2) * Real.log B := by
      have h := Real.log_le_log hL₀_pos hL₀_le
      rw [Real.log_mul (by positivity) (ne_of_gt (Real.sqrt_pos.mpr (by linarith))), Real.log_sqrt (by linarith)] at h
      linarith
    have h2 : Real.log (2 / cK) ≤ |Real.log (2 / cK)| := le_abs_self _
    have h3 : |Real.log (2 / cK)| ≤ |Real.log (2 / cK)| * Real.log B := by nlinarith [abs_nonneg (Real.log (2 / cK)), hlogB_ge1]
    dsimp [C_L]; linarith
  have hB_le_KL : B ≤ (n : ℝ) * binKLNat θ (1 / 2) + Real.log L₀ := by
    have hK_lb' : Real.exp ((n : ℝ) * binEntNat θ) / L₀ ≤ ((hammingBall (ZMod 2) n (t n)).card : ℝ) := by
      dsimp [L₀] at *; rw [div_div_eq_mul_div, mul_comm _ cK]; exact hK_lb
    have hlogK := Real.log_le_log (by positivity) hK_lb'
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hL₀_pos), Real.log_exp] at hlogK
    dsimp [B, a]
    rw [Real.log_div (ne_of_gt hK_pos) (by positivity), Real.log_pow, hKL_eq]
    linarith
  have hB_ub : B ≤ 5 * (n : ℝ) * u ^ 2 := by
    -- `log L₀ ≤ C_L * log B`; since `B ≥ exp(2 C_L + 10)`, wait: `log L₀ ≤ log(2/cK) + (1/2) log(1 + u √n)` directly:
    -- Even simpler: `1 + u √n ≤ 2 u √n` (since `u √n ≥ 10`), so `L₀ ≤ (2/cK) * √(n u^2)`,
    -- and `log L₀ ≤ C_L + (1/2) log(n u^2) ≤ (n u^2)`!
    have hnu2_pos : 0 < (n : ℝ) * u ^ 2 := by linarith [hnu2_100]
    have hlog_nu2 : Real.log ((n : ℝ) * u ^ 2) ≤ (n : ℝ) * u ^ 2 :=
      le_trans (Real.log_le_sub_one_of_pos hnu2_pos) (by linarith)
    have hL₀_nu2 : L₀ ≤ (2 / cK) * Real.sqrt ((n : ℝ) * u ^ 2) := by
      have h1 : u * Real.sqrt (n : ℝ) = Real.sqrt ((n : ℝ) * u ^ 2) := by
        rw [Real.sqrt_mul (le_of_lt hn_pos), Real.sqrt_sq (le_of_lt hu_pos), mul_comm]
      have h2 : 1 ≤ Real.sqrt ((n : ℝ) * u ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      dsimp [L₀]; rw [div_le_iff₀ hcK_pos, h1]
      have : 2 / cK * Real.sqrt ((n : ℝ) * u ^ 2) * cK = 2 * Real.sqrt ((n : ℝ) * u ^ 2) := by
        field_simp [ne_of_gt hcK_pos]
      rw [this]; linarith
    have hlogL₀_nu2 : Real.log L₀ ≤ C_L + (1 / 2) * Real.log ((n : ℝ) * u ^ 2) := by
      have h := Real.log_le_log hL₀_pos hL₀_nu2
      rw [Real.log_mul (by positivity) (ne_of_gt (Real.sqrt_pos.mpr (by linarith))),
        Real.log_sqrt (by linarith)] at h
      have h2 : Real.log (2 / cK) ≤ C_L := by dsimp [C_L]; linarith [le_abs_self (Real.log (2 / cK))]
      linarith
    have hCL_le : C_L ≤ (1 / 2) * ((n : ℝ) * u ^ 2) := by
      have h1 : 2 * C_L + 10 ≤ Real.exp (2 * C_L + 10) := by
        have := Real.add_one_le_exp (2 * C_L + 10); linarith
      linarith
    nlinarith
  -- Pointwise domination `1 / |K| ≤ L₀ * prodQ (ZMod 2) n θ x` for all `x ∈ K`:
  have hdom : ∀ x ∈ hammingBall (ZMod 2) n (t n),
      1 / ((hammingBall (ZMod 2) n (t n)).card : ℝ) ≤ L₀ * prodQ (ZMod 2) n θ x := by
    intro x hx
    have hwt : hammingWt x ≤ t n := (mem_filter.mp hx).2
    have hQ_ge : Real.exp (-(n : ℝ) * binEntNat θ) ≤ prodQ (ZMod 2) n θ x := by
      have h1 : (1 - θ) ^ (n - t n) * θ ^ (t n) ≤ prodQ (ZMod 2) n θ x := by
        unfold prodQ; simp only [ZMod.card, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one]
        have ha : n - hammingWt x = (n - t n) + (t n - hammingWt x) := by omega
        have hpow_t : θ ^ (t n) = θ ^ hammingWt x * θ ^ (t n - hammingWt x) := by
          rw [← pow_add, Nat.add_sub_cancel' hwt]
        rw [ha, pow_add (1 - θ), hpow_t]
        have hpow : θ ^ (t n - hammingWt x) ≤ (1 - θ) ^ (t n - hammingWt x) :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
        have hθ0' : 0 < θ := by linarith
        have h1θ' : 0 < 1 - θ := by linarith
        calc (1 - θ) ^ (n - t n) * (θ ^ hammingWt x * θ ^ (t n - hammingWt x))
            = ((1 - θ) ^ (n - t n) * θ ^ hammingWt x) * θ ^ (t n - hammingWt x) := by ring
          _ ≤ ((1 - θ) ^ (n - t n) * θ ^ hammingWt x) * (1 - θ) ^ (t n - hammingWt x) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = (1 - θ) ^ (n - t n) * (1 - θ) ^ (t n - hammingWt x) * θ ^ hammingWt x := by ring
      have hexp : Real.exp (-(n : ℝ) * binEntNat θ) = (1 - θ) ^ (n - t n) * θ ^ (t n) := by
        have hθ0' : 0 < θ := by linarith
        have h1θ' : 0 < 1 - θ := by linarith
        have hpos : 0 < (1 - θ) ^ (n - t n) * θ ^ (t n) := by positivity
        rw [← Real.exp_log hpos]; congr 1
        rw [Real.log_mul (pow_ne_zero _ h1θ'.ne') (pow_ne_zero _ hθ0'.ne'), Real.log_pow, Real.log_pow,
          Nat.cast_sub (by omega : t n ≤ n)]
        unfold binEntNat
        have ht_eq : (t n : ℝ) = (n : ℝ) * θ := by dsimp [θ]; field_simp [ne_of_gt hn_pos]
        rw [ht_eq]; ring
      linarith
    have hK_lb' : Real.exp ((n : ℝ) * binEntNat θ) / L₀ ≤ ((hammingBall (ZMod 2) n (t n)).card : ℝ) := by
      dsimp [L₀] at *; rw [div_div_eq_mul_div, mul_comm _ cK]; exact hK_lb
    rw [div_le_iff₀ hK_pos]
    have hmul : Real.exp (-(n : ℝ) * binEntNat θ) * Real.exp ((n : ℝ) * binEntNat θ) = 1 := by
      rw [← Real.exp_add]; simp
    have h1 : 1 ≤ L₀ * ((hammingBall (ZMod 2) n (t n)).card : ℝ) * Real.exp (-(n : ℝ) * binEntNat θ) := by
      rw [div_le_iff₀ hL₀_pos] at hK_lb'
      nlinarith [Real.exp_pos (-(n : ℝ) * binEntNat θ)]
    nlinarith [mul_pos hL₀_pos hK_pos]
  -- Choose odd `j₀ = 2 * ⌈(C₁ * log B + 1) / 2⌉ + 1`!
  let k₀ : ℕ := Nat.ceil ((C₁ * Real.log B + 1) / 2)
  let j₀ : ℕ := 2 * k₀ + 1
  have hj₀_odd : Odd j₀ := ⟨k₀, rfl⟩
  have hj₀_ge : C₁ * Real.log B + 1 ≤ (j₀ : ℝ) := by
    have hk : (C₁ * Real.log B + 1) / 2 ≤ (k₀ : ℝ) := Nat.le_ceil _
    dsimp [j₀]; push_cast; linarith
  have hj₀_le : (j₀ : ℝ) ≤ (C₁ + 5) * Real.log B := by
    have hk : (k₀ : ℝ) < (C₁ * Real.log B + 1) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp [j₀]; push_cast; nlinarith [hlogB_ge1]
  have hj₀_le_C₀ : (j₀ : ℝ) ≤ C₀ * Real.log B := by
    dsimp [C₀]; nlinarith [hlogB_ge1, hC₁_pos, show 0 ≤ C_L by dsimp [C_L]; positivity]
  have hj₀_ge2 : 2 ≤ j₀ := by
    have hk_pos : 0 < k₀ := by
      by_contra h0; push_neg at h0; have hk0 : k₀ = 0 := by omega
      have hk := Nat.le_ceil ((C₁ * Real.log B + 1) / 2)
      have hpos : (1 : ℝ) / 2 < (C₁ * Real.log B + 1) / 2 := by nlinarith [hC₁_pos, hlogB_ge1]
      have hk0r : (k₀ : ℝ) = 0 := by exact_mod_cast hk0
      linarith
    dsimp [j₀]; omega
  have hCL_le_C₀ : C_L ≤ C₀ := by
    have hCL_nonneg : 0 ≤ C_L := by dsimp [C_L]; positivity
    dsimp [C₀]
    nlinarith [mul_nonneg hC₁_pos.le (show 0 ≤ C_L + 2 by positivity)]
  have hB_le_KL_log : B ≤ (n : ℝ) * binKLNat θ (1 / 2) + C₀ * Real.log B := by
    linarith [mul_le_mul_of_nonneg_right hCL_le_C₀ (by linarith : 0 ≤ Real.log B)]
  refine ⟨hB_ge_KL, hB_le_KL_log, hB_lb, hB_ub, j₀, hj₀_odd, hj₀_le_C₀, ?_, ?_⟩
  · -- Short range `2 ≤ j < j₀`: `P_j ≤ L₀^j * exp(-n * binKLNat θ θ_j) ≤ exp(-c₀ B + C₀ (log B)^2)`!
    intro j hj2 hj_lt
    have hch := binReturnProb_le_chernoff_plotkin n (t n) j ht0 ht2 hj2 L₀ (le_of_lt hL₀_pos) hdom
    set θj : ℝ := (1 - (1 - 2 * θ) ^ j) / 2
    have hθj_diff : 2 * θ₀ * u ≤ θj - θ := by
      have h12θ : 1 - 2 * θ = 2 * u := by dsimp [u]; ring
      have h2u_le : 2 * u ≤ 1 - 2 * θ₀ := by dsimp [u]; linarith
      have hpow_le : (2 * u) ^ j ≤ 2 * u * (1 - 2 * θ₀) := by
        have h1 : (2 * u) ^ j ≤ (2 * u) ^ 2 := pow_le_pow_of_le_one (by linarith) (by linarith) hj2
        nlinarith
      dsimp [θj]; rw [h12θ]; linarith
    have hKL_j : 8 * θ₀ ^ 2 * u ^ 2 ≤ binKLNat θ θj := by
      have h12θ_pos : 0 < 1 - 2 * θ := by linarith
      have hθj0 : 0 < θj := by dsimp [θj]; linarith [pow_lt_one₀ (le_of_lt h12θ_pos) (by linarith : 1 - 2 * θ < 1) (by omega : j ≠ 0)]
      have hθj1 : θj < 1 := by dsimp [θj]; linarith [pow_pos h12θ_pos j]
      have h : 2 * (θ - θj) ^ 2 ≤ binKLNat θ θj :=
        binKLNat_ge_two_sq (by linarith) (by linarith) hθj0 hθj1
      have hsq : (2 * θ₀ * u) ^ 2 ≤ (θj - θ) ^ 2 := by nlinarith [hθj_diff, mul_pos hθ₀ hu_pos]
      have hsq2 : (θ - θj) ^ 2 = (θj - θ) ^ 2 := by ring
      nlinarith
    have hL₀j_le : L₀ ^ j ≤ Real.exp (C₀ * (Real.log B) ^ 2) := by
      rw [← Real.exp_log (pow_pos hL₀_pos j), Real.log_pow]
      apply Real.exp_le_exp.mpr
      have h1 : Real.log L₀ ≤ C_L * Real.log B := hlogL₀_le
      have hj_r : (j : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast le_of_lt hj_lt
      have hCL_nn : 0 ≤ C_L := by dsimp [C_L]; positivity
      have hC₀_ge : (C₁ + 5) * C_L ≤ C₀ := by
        have h1' : (C₁ + 5) * C_L ≤ (C₁ + 5) * (C_L + 2) := by nlinarith [hC₁_pos]
        dsimp [C₀]; linarith
      calc (j : ℝ) * Real.log L₀ ≤ (j : ℝ) * (C_L * Real.log B) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j)
        _ ≤ (j₀ : ℝ) * (C_L * Real.log B) :=
            mul_le_mul_of_nonneg_right hj_r (by positivity)
        _ ≤ ((C₁ + 5) * Real.log B) * (C_L * Real.log B) :=
            mul_le_mul_of_nonneg_right hj₀_le (by positivity)
        _ = ((C₁ + 5) * C_L) * (Real.log B) ^ 2 := by ring
        _ ≤ C₀ * (Real.log B) ^ 2 := mul_le_mul_of_nonneg_right hC₀_ge (sq_nonneg _)
    have hexp_j : Real.exp (-(n : ℝ) * binKLNat θ θj) ≤ Real.exp (-c₀ * B) := by
      apply Real.exp_le_exp.mpr
      have h1 : (n : ℝ) * (8 * θ₀ ^ 2 * u ^ 2) ≤ (n : ℝ) * binKLNat θ θj :=
        mul_le_mul_of_nonneg_left hKL_j hn_pos.le
      have h2 : c₀ * B ≤ c₀ * (5 * (n : ℝ) * u ^ 2) :=
        mul_le_mul_of_nonneg_left hB_ub hc₀_pos.le
      have h3 : c₀ * (5 * (n : ℝ) * u ^ 2) = (n : ℝ) * (8 * θ₀ ^ 2 * u ^ 2) := by
        dsimp [c₀]; ring
      linarith
    have hcomb : L₀ ^ j * Real.exp (-(n : ℝ) * binKLNat θ θj) ≤ Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2) := by
      calc L₀ ^ j * Real.exp (-(n : ℝ) * binKLNat θ θj)
          ≤ Real.exp (C₀ * (Real.log B) ^ 2) * Real.exp (-c₀ * B) :=
            mul_le_mul hL₀j_le hexp_j (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    exact ⟨hch.1.trans hcomb, hch.2.trans (by linarith)⟩
  · -- Long range `j ≥ j₀`: evaluate at odd `j₀`, then apply Fourier monotonicity `subsetReturnProb_le_of_odd`!
    have hch₀ := binReturnProb_le_chernoff_plotkin n (t n) j₀ ht0 ht2 hj₀_ge2 L₀ (le_of_lt hL₀_pos) hdom
    set θj₀ : ℝ := (1 - (1 - 2 * θ) ^ j₀) / 2
    -- `binKLNat θ (1/2) - binKLNat θ θj₀ ≤ 4 u^2 * (1 - 2 θ₀)^{j₀ - 1} ≤ 4 u^2 / B`!
    have hKL_diff : binKLNat θ (1 / 2) - binKLNat θ θj₀ ≤ 4 * u ^ 2 / B := by
      set x : ℝ := (1 - 2 * θ) ^ j₀
      have hx_pos : 0 < x := pow_pos (by linarith) j₀
      have hx_lt1 : x < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
      have hdiff_eq : binKLNat θ (1 / 2) - binKLNat θ θj₀ =
          θ * Real.log (1 - x) + (1 - θ) * Real.log (1 + x) := by
        unfold binKLNat
        have h1 : 2 * θj₀ = 1 - x := by dsimp [θj₀, x]; ring
        have h2 : 2 * (1 - θj₀) = 1 + x := by dsimp [θj₀, x]; ring
        have hθ0 : 0 < θ := by linarith
        have h1θ : 0 < 1 - θ := by linarith
        have hθj₀_pos : 0 < θj₀ := by linarith
        have h1θj₀_pos : 0 < 1 - θj₀ := by linarith
        rw [Real.log_div (ne_of_gt hθ0) (by norm_num), Real.log_div (ne_of_gt h1θ) (by norm_num),
          Real.log_div (ne_of_gt hθ0) (ne_of_gt hθj₀_pos), Real.log_div (ne_of_gt h1θ) (ne_of_gt h1θj₀_pos)]
        have hl1 : Real.log θj₀ - Real.log (1 / 2 : ℝ) = Real.log (1 - x) := by
          rw [← Real.log_div (ne_of_gt hθj₀_pos) (by norm_num), show θj₀ / (1 / 2 : ℝ) = 2 * θj₀ by ring, h1]
        have hl2 : Real.log (1 - θj₀) - Real.log (1 - (1 / 2 : ℝ)) = Real.log (1 + x) := by
          rw [← Real.log_div (ne_of_gt h1θj₀_pos) (by norm_num), show (1 - θj₀) / (1 - (1 / 2 : ℝ)) = 2 * (1 - θj₀) by ring, h2]
        rw [← hl1, ← hl2]; ring
      rw [hdiff_eq]
      have hl1 : Real.log (1 - x) ≤ -x := by have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - x); linarith
      have hl2 : Real.log (1 + x) ≤ x := by have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x); linarith
      have h1 : θ * Real.log (1 - x) + (1 - θ) * Real.log (1 + x) ≤ 2 * u * x := by
        have hθ_nn : 0 ≤ θ := by linarith
        have h1θ_nn : 0 ≤ 1 - θ := by linarith
        have h12 : 1 - 2 * θ = 2 * u := by dsimp [u]; ring
        nlinarith [mul_le_mul_of_nonneg_left hl1 hθ_nn, mul_le_mul_of_nonneg_left hl2 h1θ_nn]
      -- `x = (2 u)^{j₀} = 2 u * (2 u)^{j₀ - 1} ≤ 2 u * (1 - 2 θ₀)^{j₀ - 1} ≤ 2 u / B`!
      have hx_le : x ≤ 2 * u / B := by
        have h2u_le : 1 - 2 * θ ≤ 1 - 2 * θ₀ := by linarith
        have hpow_le : (1 - 2 * θ) ^ (j₀ - 1) ≤ (1 - 2 * θ₀) ^ (j₀ - 1) :=
          pow_le_pow_left₀ (by linarith) h2u_le (j₀ - 1)
        have hpow_B : (1 - 2 * θ₀) ^ (j₀ - 1) ≤ 1 / B := by
          rw [show (1 - 2 * θ₀) ^ (j₀ - 1) = Real.exp (((j₀ - 1 : ℕ) : ℝ) * Real.log (1 - 2 * θ₀)) by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos h12θ₀_pos, mul_comm]]
          rw [one_div, ← Real.exp_log (show 0 < B by linarith), ← Real.exp_neg]
          apply Real.exp_le_exp.mpr
          have hj1 : C₁ * Real.log B ≤ ((j₀ - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ j₀), Nat.cast_one]; linarith
          have hmul : C₁ * Real.log B * (-Real.log (1 - 2 * θ₀)) = Real.log B := by
            dsimp [C₁]; field_simp [ne_of_lt hlog_neg]
          nlinarith [hlog_neg]
        have hx_split : x = (2 * u) * (1 - 2 * θ) ^ (j₀ - 1) := by
          have h2u : 1 - 2 * θ = 2 * u := by dsimp [u]; ring
          calc x = (1 - 2 * θ) * (1 - 2 * θ) ^ (j₀ - 1) := by
                dsimp [x]; rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j₀)]
            _ = (2 * u) * (1 - 2 * θ) ^ (j₀ - 1) := by rw [h2u]
        calc x = 2 * u * (1 - 2 * θ) ^ (j₀ - 1) := hx_split
          _ ≤ 2 * u * (1 / B) := mul_le_mul_of_nonneg_left (hpow_le.trans hpow_B) (by linarith)
          _ = 2 * u / B := by ring
      calc θ * Real.log (1 - x) + (1 - θ) * Real.log (1 + x) ≤ 2 * u * x := h1
        _ ≤ 2 * u * (2 * u / B) := mul_le_mul_of_nonneg_left hx_le (by linarith)
        _ = 4 * u ^ 2 / B := by ring
    have hP₀_bound : L₀ ^ j₀ * Real.exp (-(n : ℝ) * binKLNat θ θj₀) ≤
        Real.exp (-B + C₀ * (Real.log B) ^ 2) := by
      have hpos : 0 < L₀ ^ j₀ * Real.exp (-(n : ℝ) * binKLNat θ θj₀) := by positivity
      rw [← Real.exp_log hpos]
      apply Real.exp_le_exp.mpr
      rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_pow, Real.log_exp]
      have hndiff : (n : ℝ) * (binKLNat θ (1 / 2) - binKLNat θ θj₀) ≤ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hKL_diff (le_of_lt hn_pos)
        have h2 : (n : ℝ) * (4 * u ^ 2 / B) ≤ 2 := by
          rw [mul_div_assoc', div_le_iff₀ (show 0 < B by linarith)]; linarith
        linarith
      have hlogL₀_j₀ : (j₀ : ℝ) * Real.log L₀ + Real.log L₀ ≤ ((C₁ + 5) * C_L + C_L) * (Real.log B) ^ 2 := by
        have hsq : Real.log B ≤ (Real.log B) ^ 2 := by nlinarith
        have hCL_nn : 0 ≤ C_L := by dsimp [C_L]; positivity
        have h1 : (j₀ : ℝ) * Real.log L₀ ≤ ((C₁ + 5) * Real.log B) * (C_L * Real.log B) := by
          by_cases hL : 0 ≤ Real.log L₀
          · exact mul_le_mul hj₀_le hlogL₀_le hL (by positivity)
          · push Not at hL
            exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_lt hL)).trans (by positivity)
        have h2 : Real.log L₀ ≤ C_L * (Real.log B) ^ 2 :=
          hlogL₀_le.trans (mul_le_mul_of_nonneg_left hsq hCL_nn)
        linarith
      have hsq1 : 1 ≤ (Real.log B) ^ 2 := by nlinarith
      have hCL_nn : 0 ≤ C_L := by dsimp [C_L]; positivity
      have hC0_ge : ((C₁ + 5) * C_L + C_L) * (Real.log B) ^ 2 + 2 ≤ C₀ * (Real.log B) ^ 2 := by
        have hcoeff : (C₁ + 5) * C_L + C_L + 2 ≤ C₀ := by dsimp [C₀]; linarith
        have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (Real.log B))
        linarith
      linarith [hB_le_KL, hndiff, hlogL₀_j₀, hC0_ge]
    have hP₀_bal_bound : 2 * L₀ ^ j₀ * Real.exp (-(n : ℝ) * binKLNat θ θj₀) ≤
        Real.exp (-(B - Real.log 2) + C₀ * (Real.log B) ^ 2) := by
      rw [show -(B - Real.log 2) + C₀ * (Real.log B) ^ 2 = Real.log 2 + (-B + C₀ * (Real.log B) ^ 2) by ring,
        Real.exp_add, Real.exp_log (by norm_num), mul_assoc]
      exact mul_le_mul_of_nonneg_left hP₀_bound (by norm_num)
    intro j hj
    have hK_ne : (hammingBall (ZMod 2) n (t n)).Nonempty :=
      Finset.card_pos.mp (card_hammingBall_pos n (t n))
    have hKpm_ne : (balancedBall n (t n)).Nonempty := by
      have hpos : 0 < (hammingBall (ZMod 2) n (t n)).card := card_hammingBall_pos n (t n)
      exact Finset.card_pos.mp (by rw [card_balancedBall ht2]; omega)
    have h1 : binReturnProb n (t n) j ≤ binReturnProb n (t n) j₀ := by
      rw [← subsetReturnProb_hammingBall, ← subsetReturnProb_hammingBall]
      exact subsetReturnProb_le_of_odd hK_ne hj₀_odd hj
    have h2 : binBalancedReturnProb n (t n) j ≤ binBalancedReturnProb n (t n) j₀ :=
      subsetReturnProb_le_of_odd hKpm_ne hj₀_odd hj
    exact ⟨h1.trans (hch₀.1.trans hP₀_bound), h2.trans (hch₀.2.trans hP₀_bal_bound)⟩

/-- The growth and return bounds from Lemma 4(a), used in the finite-cutoff estimates. -/
theorem app_returns_interior_plotkin (θ₀ : ℝ) (hθ₀ : 0 < θ₀) (hθ₀' : θ₀ < 1 / 2)
    (t : ℕ → ℕ)
    (ht_range : ∀ᶠ n : ℕ in atTop, θ₀ ≤ (t n : ℝ) / (n : ℝ) ∧ (t n : ℝ) / (n : ℝ) < 1 / 2)
    (hnu2 : Tendsto (fun n : ℕ => (n : ℝ) * (1 / 2 - (t n : ℝ) / (n : ℝ)) ^ 2) atTop atTop) :
    ∃ c₀ > 0, ∃ C₀ > 0, ∀ᶠ n : ℕ in atTop,
      let a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
      let B : ℝ := -Real.log a
      let u : ℝ := 1 / 2 - (t n : ℝ) / (n : ℝ)
      2 * (n : ℝ) * u ^ 2 ≤ B ∧ B ≤ 5 * (n : ℝ) * u ^ 2 ∧
      ∃ j₀ : ℕ, Odd j₀ ∧ (j₀ : ℝ) ≤ C₀ * Real.log B ∧
        (∀ j, 2 ≤ j → j < j₀ →
          binReturnProb n (t n) j ≤ Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2) ∧
          binBalancedReturnProb n (t n) j ≤ 2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2)) ∧
        (∀ j, j₀ ≤ j →
          binReturnProb n (t n) j ≤ Real.exp (-B + C₀ * (Real.log B) ^ 2) ∧
          binBalancedReturnProb n (t n) j ≤ Real.exp (-(B - Real.log 2) + C₀ * (Real.log B) ^ 2)) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, h⟩ := app_returns_interior_plotkin_kl θ₀ hθ₀ hθ₀' t ht_range hnu2
  exact ⟨c₀, hc₀, C₀, hC₀, h.mono fun _ hn => hn.2.2⟩

end InteriorPlotkinRegime

section SublinearRegime

/-- Vandermonde identity over `range (s + 1)`: `∑ r ∈ range (s + 1), C(a, r) * C(b, s - r) = C(a + b, s)`. -/
private lemma vandermonde_sum (a b s : ℕ) :
    ∑ r ∈ range (s + 1), (a.choose r) * (b.choose (s - r)) = (a + b).choose s := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Binomial pairing inequality:
(a) for `1 ≤ k < m`, `2 * C(m, k) ≤ C(2m, 2k)`;
(b) for `4 * k ≤ m`, `2^k * C(m, k) ≤ C(2m, 2k)`. -/
private lemma choose_double_ge {m k : ℕ} :
    (1 ≤ k → k < m → 2 * m.choose k ≤ (2 * m).choose (2 * k)) ∧
    (4 * k ≤ m → 2 ^ k * m.choose k ≤ (2 * m).choose (2 * k)) := by
  -- Helper identity: `(2k + 2)(2k + 1) * C(2m, 2k + 2) = (2m - 2k)(2m - 2k - 1) * C(2m, 2k)`
  -- and `(k + 1) * C(m, k + 1) = (m - k) * C(m, k)`!
  have hstep : ∀ i, i < m →
      (2 * i + 1) * (m.choose i) * ((2 * m).choose (2 * i + 2)) =
      (2 * m - 2 * i - 1) * (m.choose (i + 1)) * ((2 * m).choose (2 * i)) := by
    intro i hi
    have h1 : (i + 1) * m.choose (i + 1) = (m - i) * m.choose i := by
      linarith [Nat.choose_succ_right_eq m i]
    have h2 : (2 * i + 1) * (2 * m).choose (2 * i + 1) = (2 * m - 2 * i) * (2 * m).choose (2 * i) := by
      linarith [Nat.choose_succ_right_eq (2 * m) (2 * i)]
    have h3 : (2 * i + 2) * (2 * m).choose (2 * i + 2) = (2 * m - (2 * i + 1)) * (2 * m).choose (2 * i + 1) := by
      linarith [Nat.choose_succ_right_eq (2 * m) (2 * i + 1)]
    have h2m : 2 * m - 2 * i = 2 * (m - i) := by omega
    have h2m1 : 2 * m - (2 * i + 1) = 2 * m - 2 * i - 1 := by omega
    rw [h2m] at h2; rw [h2m1] at h3
    -- Multiply `h3` by `(2 * i + 1) * m.choose i`:
    have h4 : 2 * (i + 1) * (2 * i + 1) * m.choose i * (2 * m).choose (2 * i + 2) =
        (2 * m - 2 * i - 1) * (2 * ((m - i) * m.choose i)) * (2 * m).choose (2 * i) := by
      calc 2 * (i + 1) * (2 * i + 1) * m.choose i * (2 * m).choose (2 * i + 2)
          = (2 * i + 1) * m.choose i * ((2 * i + 2) * (2 * m).choose (2 * i + 2)) := by ring
        _ = (2 * i + 1) * m.choose i * ((2 * m - 2 * i - 1) * (2 * m).choose (2 * i + 1)) := by rw [h3]
        _ = (2 * m - 2 * i - 1) * m.choose i * ((2 * i + 1) * (2 * m).choose (2 * i + 1)) := by ring
        _ = (2 * m - 2 * i - 1) * m.choose i * (2 * (m - i) * (2 * m).choose (2 * i)) := by rw [h2]
        _ = _ := by ring
    rw [← h1] at h4
    have h5 : 2 * (i + 1) * ((2 * i + 1) * m.choose i * (2 * m).choose (2 * i + 2)) =
        2 * (i + 1) * ((2 * m - 2 * i - 1) * m.choose (i + 1) * (2 * m).choose (2 * i)) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * (i + 1)) h5
  constructor
  · intro hk1 hkm
    -- `C(m, k) ≤ C(2m, 2k)` by induction, and `2 * C(m, 1) = 2m ≤ m(2m - 1) = C(2m, 2)` for `m ≥ 2`!
    -- Even better: by symmetry `k ↔ m - k`, WLOG `2 * k ≤ m`!
    suffices hhalf : ∀ r, 1 ≤ r → 2 * r ≤ m → 2 * m.choose r ≤ (2 * m).choose (2 * r) by
      by_cases h2k : 2 * k ≤ m
      · exact hhalf k hk1 h2k
      · have hsym1 : m.choose (m - k) = m.choose k := Nat.choose_symm (le_of_lt hkm)
        have hsym2 : (2 * m).choose (2 * (m - k)) = (2 * m).choose (2 * k) := by
          rw [show 2 * (m - k) = 2 * m - 2 * k by omega]
          exact Nat.choose_symm (by omega)
        rw [← hsym1, ← hsym2]
        exact hhalf (m - k) (by omega) (by omega)
    intro r hr1 h2r
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        have hm2 : 2 ≤ m := by omega
        have h1 : (2 * m).choose 2 = m * (2 * m - 1) := by
          rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_right _ (by norm_num)]
        rw [Nat.choose_one_right, h1]
        have : 2 ≤ 2 * m - 1 := by omega
        nlinarith
      · have hprev := ih (by omega) (by omega)
        have hst := hstep r (by omega)
        have hge : 2 * r + 1 ≤ 2 * m - 2 * r - 1 := by omega
        have hch_pos : 0 < m.choose r := Nat.choose_pos (by omega)
        have h1 : (2 * r + 1) * m.choose r * (2 * m.choose (r + 1)) ≤
            (2 * r + 1) * m.choose r * (2 * m).choose (2 * (r + 1)) := by
          calc (2 * r + 1) * m.choose r * (2 * m.choose (r + 1))
              = (2 * r + 1) * m.choose (r + 1) * (2 * m.choose r) := by ring
            _ ≤ (2 * m - 2 * r - 1) * m.choose (r + 1) * (2 * m).choose (2 * r) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ hge) hprev
            _ = (2 * r + 1) * m.choose r * (2 * m).choose (2 * r + 2) := hst.symm
        exact Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos (by omega) hch_pos)
  · intro h4k
    induction k with
    | zero => simp
    | succ k ih =>
      have hprev := ih (by omega)
      have hst := hstep k (by omega)
      have hge : 2 * (2 * k + 1) ≤ 2 * m - 2 * k - 1 := by omega
      have hch_pos : 0 < m.choose k := Nat.choose_pos (by omega)
      have h1 : (2 * k + 1) * m.choose k * (2 ^ (k + 1) * m.choose (k + 1)) ≤
          (2 * k + 1) * m.choose k * (2 * m).choose (2 * (k + 1)) := by
        calc (2 * k + 1) * m.choose k * (2 ^ (k + 1) * m.choose (k + 1))
            = (2 * (2 * k + 1)) * m.choose (k + 1) * (2 ^ k * m.choose k) := by rw [pow_succ]; ring
          _ ≤ (2 * m - 2 * k - 1) * m.choose (k + 1) * (2 * m).choose (2 * k) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hge) hprev
          _ = (2 * k + 1) * m.choose k * (2 * m).choose (2 * k + 2) := hst.symm
      exact Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos (by omega) hch_pos)

set_option maxHeartbeats 800000 in
/-- Self-contained hypergeometric unmixed-pairs ratio bound (Harrow–Kolla–Schulman core):
for `1 ≤ m`, `2 * m ≤ n`, `1 ≤ s`, `256 * s ≤ n`,
`(∑_{k : 2k ≤ s} C(m, k) * C(n - 2m, s - 2k)) / C(n, s) ≤ exp(-(1/640) * m * s / n)`. -/
private lemma unmixed_hypergeom_ratio {n s m : ℕ}
    (hm1 : 1 ≤ m) (h2m : 2 * m ≤ n) (hs1 : 1 ≤ s) (hs_small : 256 * s ≤ n) :
    (∑ k ∈ range (m + 1), if 2 * k ≤ s then (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ) else 0) /
      (n.choose s : ℝ) ≤
    Real.exp (-(1 / 640 : ℝ) * (m : ℝ) * (s : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hns_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : s ≤ n)
  let a : ℕ → ℝ := fun r => ((2 * m).choose r : ℝ) * ((n - 2 * m).choose (s - r) : ℝ)
  have ha_nn : ∀ r, 0 ≤ a r := fun r => by dsimp [a]; positivity
  have ha_sum : ∑ r ∈ range (s + 1), a r = (n.choose s : ℝ) := by
    have h := vandermonde_sum (2 * m) (n - 2 * m) s
    rw [Nat.add_sub_of_le h2m] at h
    simp only [a, ← Nat.cast_mul, ← Nat.cast_sum]
    exact_mod_cast h
  -- Zero-hit bound `a 0 / C(n, s) ≤ exp(-2 m s / n)`:
  have ha0_le : a 0 / (n.choose s : ℝ) ≤ Real.exp (-2 * (m : ℝ) * (s : ℝ) / (n : ℝ)) := by
    have hnat : ∀ r ≤ s, ((n - 2 * m).choose r : ℝ) / (n.choose r : ℝ) ≤ (1 - 2 * (m : ℝ) / (n : ℝ)) ^ r := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hnr_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : r ≤ n)
        have hnr1_pos : (0 : ℝ) < (n.choose (r + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : r + 1 ≤ n)
        have hch1 : ((r + 1 : ℕ) : ℝ) * ((n - 2 * m).choose (r + 1) : ℝ) =
            ((n - 2 * m - r : ℕ) : ℝ) * ((n - 2 * m).choose r : ℝ) := by
          exact_mod_cast (by linarith [Nat.choose_succ_right_eq (n - 2 * m) r] :
            (r + 1) * (n - 2 * m).choose (r + 1) = (n - 2 * m - r) * (n - 2 * m).choose r)
        have hch2 : ((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ) =
            ((n - r : ℕ) : ℝ) * (n.choose r : ℝ) := by
          exact_mod_cast (by linarith [Nat.choose_succ_right_eq n r] :
            (r + 1) * n.choose (r + 1) = (n - r) * n.choose r)
        have hrat : ((n - 2 * m - r : ℕ) : ℝ) / ((n - r : ℕ) : ℝ) ≤ 1 - 2 * (m : ℝ) / (n : ℝ) := by
          have hnr' : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - r)
          rw [div_le_iff₀ hnr']
          by_cases hle : 2 * m + r ≤ n
          · rw [Nat.cast_sub (by omega : r ≤ n - 2 * m), Nat.cast_sub h2m, Nat.cast_sub (by omega : r ≤ n)]
            push_cast; field_simp [ne_of_gt hn_pos]; nlinarith
          · have h0 : n - 2 * m - r = 0 := by omega
            rw [h0, Nat.cast_zero]
            have h1 : 0 ≤ 1 - 2 * (m : ℝ) / (n : ℝ) := by
              rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast h2m
            exact mul_nonneg h1 (le_of_lt hnr')
        have heq : ((n - 2 * m).choose (r + 1) : ℝ) / (n.choose (r + 1) : ℝ) =
            (((n - 2 * m - r : ℕ) : ℝ) / ((n - r : ℕ) : ℝ)) * (((n - 2 * m).choose r : ℝ) / (n.choose r : ℝ)) := by
          have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
          have hnr' : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - r)
          field_simp [ne_of_gt hnr1_pos, ne_of_gt hnr_pos, ne_of_gt hnr']
          calc ((n - 2 * m).choose (r + 1) : ℝ) * ((n - r : ℕ) : ℝ) * (n.choose r : ℝ)
              = ((n - 2 * m).choose (r + 1) : ℝ) * (((n - r : ℕ) : ℝ) * (n.choose r : ℝ)) := by ring
            _ = ((n - 2 * m).choose (r + 1) : ℝ) * (((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ)) := by rw [← hch2]
            _ = (((r + 1 : ℕ) : ℝ) * ((n - 2 * m).choose (r + 1) : ℝ)) * (n.choose (r + 1) : ℝ) := by ring
            _ = (((n - 2 * m - r : ℕ) : ℝ) * ((n - 2 * m).choose r : ℝ)) * (n.choose (r + 1) : ℝ) := by rw [hch1]
            _ = _ := by ring
        rw [heq, pow_succ']
        exact mul_le_mul hrat (ih (by omega)) (by positivity) (by
          rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast h2m)
    have h1 : a 0 / (n.choose s : ℝ) ≤ (1 - 2 * (m : ℝ) / (n : ℝ)) ^ s := by
      dsimp [a]; simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]; exact hnat s le_rfl
    have h2 : 1 - 2 * (m : ℝ) / (n : ℝ) ≤ Real.exp (-2 * (m : ℝ) / (n : ℝ)) := by
      have h := Real.add_one_le_exp (-2 * (m : ℝ) / (n : ℝ))
      have heq : -2 * (m : ℝ) / (n : ℝ) + 1 = 1 - 2 * (m : ℝ) / (n : ℝ) := by ring
      linarith
    have h1_nn : 0 ≤ 1 - 2 * (m : ℝ) / (n : ℝ) := by rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast h2m
    calc a 0 / (n.choose s : ℝ) ≤ (1 - 2 * (m : ℝ) / (n : ℝ)) ^ s := h1
      _ ≤ (Real.exp (-2 * (m : ℝ) / (n : ℝ))) ^ s := pow_le_pow_left₀ h1_nn h2 s
      _ = Real.exp (-2 * (m : ℝ) * (s : ℝ) / (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  -- Split into Case 1 (`m * s / n ≤ 80`) and Case 2 (`m * s / n > 80`)!
  by_cases hcase : (m : ℝ) * (s : ℝ) / (n : ℝ) ≤ 80
  · -- Case 1: show `LHS ≤ (1 + a 0 / C(n, s)) / 2 ≤ (1 + exp(-2 m s / n)) / 2 ≤ exp(-(1/640) m s / n)`!
    -- Bound each term `k`: `k = 0` gives `a 0`, `1 ≤ k < m` gives `≤ (1/2) * a (2k)`, `k = m` (if `2m ≤ s`) gives `≤ (1/2) * a (2m - 1)`!
    have hkm_le : 2 * m ≤ s → ((n - 2 * m).choose (s - 2 * m) : ℝ) ≤ (1 / 2) * a (2 * m - 1) := by
      intro h2ms
      dsimp [a]
      have hch1 : (2 * m).choose (2 * m - 1) = 2 * m := by
        rw [show 2 * m - 1 = (2 * m - 1) by rfl, Nat.choose_symm_of_eq_add (by omega : 2 * m = (2 * m - 1) + 1),
          Nat.choose_one_right]
      have hch2 : (s - 2 * m + 1) * (n - 2 * m).choose (s - 2 * m + 1) =
          (n - s) * (n - 2 * m).choose (s - 2 * m) := by
        have h := Nat.choose_succ_right_eq (n - 2 * m) (s - 2 * m)
        have hsub : n - 2 * m - (s - 2 * m) = n - s := by omega
        rw [hsub] at h; linarith
      rw [hch1, show s - (2 * m - 1) = s - 2 * m + 1 by omega]
      have hch2_r : ((s - 2 * m + 1 : ℕ) : ℝ) * ((n - 2 * m).choose (s - 2 * m + 1) : ℝ) =
          ((n - s : ℕ) : ℝ) * ((n - 2 * m).choose (s - 2 * m) : ℝ) := by exact_mod_cast hch2
      have hns_ge : 2 * ((s - 2 * m + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) := by
        have : 2 * (s - 2 * m + 1) ≤ (2 * m) * (n - s) := by
          have h1 : 2 * (s - 2 * m + 1) ≤ 2 * s := by omega
          have h2 : 2 * s ≤ 2 * (n - s) := by omega
          have h3 : 2 * (n - s) ≤ (2 * m) * (n - s) := Nat.mul_le_mul_right _ (by omega)
          omega
        exact_mod_cast this
      have hden_pos : (0 : ℝ) < ((s - 2 * m + 1 : ℕ) : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hns_ge (show (0 : ℝ) ≤ ((n - 2 * m).choose (s - 2 * m) : ℝ) by positivity)
      have hRHS_eq : ((2 * m : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) * ((n - 2 * m).choose (s - 2 * m) : ℝ) =
          ((s - 2 * m + 1 : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) * ((n - 2 * m).choose (s - 2 * m + 1) : ℝ)) := by
        calc _ = ((2 * m : ℕ) : ℝ) * (((n - s : ℕ) : ℝ) * ((n - 2 * m).choose (s - 2 * m) : ℝ)) := by ring
          _ = ((2 * m : ℕ) : ℝ) * (((s - 2 * m + 1 : ℕ) : ℝ) * ((n - 2 * m).choose (s - 2 * m + 1) : ℝ)) := by rw [← hch2_r]
          _ = _ := by ring
      rw [hRHS_eq] at hmul
      have hcancel := le_of_mul_le_mul_left (show ((s - 2 * m + 1 : ℕ) : ℝ) * (2 * ((n - 2 * m).choose (s - 2 * m) : ℝ)) ≤
        ((s - 2 * m + 1 : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) * ((n - 2 * m).choose (s - 2 * m + 1) : ℝ)) by linarith) hden_pos
      push_cast at hcancel ⊢; linarith
    have hsum_le : ∑ k ∈ range (m + 1), (if 2 * k ≤ s then (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ) else 0) ≤
        a 0 + (1 / 2) * ∑ r ∈ (range (s + 1)).erase 0, a r := by
      -- Map `k = 0 ↦ 0`, `1 ≤ k < m` (with `2k ≤ s`) `↦ 2k`, and `k = m` (if `2m ≤ s`) `↦ 2m - 1` (all distinct in `(range (s+1)).erase 0`)!
      rw [Finset.sum_range_succ']
      simp only [mul_zero, Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      have ha0_eq : ((n - 2 * m).choose s : ℝ) = a 0 := by dsimp [a]; simp
      rw [ha0_eq, add_comm]
      gcongr
      -- Split `range m` into `range (m - 1)` (corresponding to `1 ≤ k + 1 < m`) and `k = m - 1` (corresponding to `k + 1 = m`)!
      have hm_split : range m = range ((m - 1) + 1) := by congr 1; omega
      rw [hm_split, Finset.sum_range_succ]
      let EvenSet := (range (m - 1)).filter (fun k => 2 * (k + 1) ≤ s)
      have h1 : ∑ k ∈ range (m - 1), (if 2 * (k + 1) ≤ s then (m.choose (k + 1) : ℝ) * ((n - 2 * m).choose (s - 2 * (k + 1)) : ℝ) else 0) ≤
          (1 / 2) * ∑ r ∈ EvenSet.image (fun k => 2 * (k + 1)), a r := by
        rw [← Finset.sum_filter, Finset.sum_image (fun k₁ _ k₂ _ h => by omega), Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hkm : k + 1 < m := by have := mem_range.mp (mem_filter.mp hk).1; omega
        have hch : 2 * (m.choose (k + 1) : ℝ) ≤ ((2 * m).choose (2 * (k + 1)) : ℝ) := by
          exact_mod_cast choose_double_ge.1 (by omega) hkm
        dsimp [a]; nlinarith [show (0 : ℝ) ≤ ((n - 2 * m).choose (s - 2 * (k + 1)) : ℝ) by positivity]
      have h2 : (if 2 * (m - 1 + 1) ≤ s then (m.choose (m - 1 + 1) : ℝ) * ((n - 2 * m).choose (s - 2 * (m - 1 + 1)) : ℝ) else 0) ≤
          (1 / 2) * (if 2 * m ≤ s then a (2 * m - 1) else 0) := by
        rw [Nat.sub_add_cancel hm1]
        by_cases h2ms : 2 * m ≤ s
        · rw [if_pos h2ms, if_pos h2ms, Nat.choose_self, Nat.cast_one, one_mul]
          exact hkm_le h2ms
        · simp [h2ms]
      have hdisj : (2 * m - 1) ∉ EvenSet.image (fun k => 2 * (k + 1)) := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩; omega
      have hsub : EvenSet.image (fun k => 2 * (k + 1)) ⊆ (range (s + 1)).erase 0 := by
        intro r hr; rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
        exact Finset.mem_erase.mpr ⟨by omega, mem_range.mpr (by have := (mem_filter.mp hk).2; omega)⟩
      have hsum_comb : (∑ r ∈ EvenSet.image (fun k => 2 * (k + 1)), a r) + (if 2 * m ≤ s then a (2 * m - 1) else 0) ≤
          ∑ r ∈ (range (s + 1)).erase 0, a r := by
        by_cases h2ms : 2 * m ≤ s
        · rw [if_pos h2ms, add_comm, ← Finset.sum_insert hdisj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => ha_nn r)
          refine Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩, hsub⟩
        · rw [if_neg h2ms, add_zero]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => ha_nn r)
      linarith
    have herase : ∑ r ∈ (range (s + 1)).erase 0, a r = (n.choose s : ℝ) - a 0 := by
      have h0 : 0 ∈ range (s + 1) := mem_range.mpr (by omega)
      have := Finset.add_sum_erase (range (s + 1)) a h0
      linarith [ha_sum]
    rw [herase] at hsum_le
    have hhalf_le : (∑ k ∈ range (m + 1), if 2 * k ≤ s then (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ) else 0) /
        (n.choose s : ℝ) ≤ (1 + Real.exp (-2 * (m : ℝ) * (s : ℝ) / (n : ℝ))) / 2 := by
      have h1 := div_le_div_of_nonneg_right hsum_le (le_of_lt hns_pos)
      have h2 : (a 0 + (1 / 2) * ((n.choose s : ℝ) - a 0)) / (n.choose s : ℝ) = (1 + a 0 / (n.choose s : ℝ)) / 2 := by
        field_simp [ne_of_gt hns_pos]; ring
      have h3 : (1 + a 0 / (n.choose s : ℝ)) / 2 ≤ (1 + Real.exp (-2 * (m : ℝ) * (s : ℝ) / (n : ℝ))) / 2 := by
        linarith [ha0_le]
      linarith [h1, h2, h3]
    -- Elementary inequality: for `0 ≤ x ≤ 160`, `(1 + exp(-x)) / 2 ≤ exp(-x / 1280)`!
    set x : ℝ := 2 * (m : ℝ) * (s : ℝ) / (n : ℝ)
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx160 : x ≤ 160 := by
      have : x = 2 * ((m : ℝ) * (s : ℝ) / (n : ℝ)) := by dsimp [x]; ring
      linarith
    have hexp_half : (1 + Real.exp (-x)) / 2 ≤ Real.exp (-x / 1280) := by
      by_cases hx1 : x ≤ 1
      · -- `exp(-x) ≤ 1 - x / 2` on `[0, 1]` (since `exp(x) ≥ 1 + x`, so `exp(-x) ≤ 1/(1 + x) ≤ 1 - x/2`)!
        have hexp_x : Real.exp (-x) ≤ 1 - x / 2 := by
          have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
          have h2 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
            rw [Real.exp_neg]; exact inv_anti₀ (by linarith) h1
          have h3 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
            rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
          linarith
        have h4 : (1 + Real.exp (-x)) / 2 ≤ 1 - x / 4 := by linarith
        have h5 : 1 - x / 4 ≤ Real.exp (-x / 4) := by have := Real.add_one_le_exp (-x / 4); linarith
        have h6 : Real.exp (-x / 4) ≤ Real.exp (-x / 1280) := Real.exp_le_exp.mpr (by linarith)
        linarith
      · push_neg at hx1
        have hexp_1 : Real.exp (-x) ≤ 1 / 2 := by
          have h1 : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
          have h2 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
          have h3 : Real.exp (-1) ≤ 1 / 2 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2
          linarith
        have h4 : (1 + Real.exp (-x)) / 2 ≤ 3 / 4 := by linarith
        have h5 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 8) := by
          have h := Real.add_one_le_exp (1 / 8 : ℝ)
          have hinv : Real.exp (-1 / 8) = (Real.exp (1 / 8))⁻¹ := by rw [← Real.exp_neg]; ring_nf
          -- Actually `exp(-1/8) ≥ 1 - 1/8 = 7/8 > 3/4`!!
          have := Real.add_one_le_exp (-1 / 8 : ℝ); linarith
        have h6 : Real.exp (-1 / 8) ≤ Real.exp (-x / 1280) := Real.exp_le_exp.mpr (by linarith)
        linarith
    have heq : -x / 1280 = -(1 / 640 : ℝ) * (m : ℝ) * (s : ℝ) / (n : ℝ) := by dsimp [x]; ring
    have hxneg : -2 * (m : ℝ) * (s : ℝ) / (n : ℝ) = -x := by dsimp [x]; ring
    rw [hxneg] at hhalf_le
    rw [← heq]
    exact hhalf_le.trans hexp_half
  · -- Case 2: `m * s / n > 80`! Split into 3 subranges: `2k ≤ r₀`, `r₀ < 2k ≤ m/2`, `2k > m/2`!
    push_neg at hcase
    let r₀ : ℕ := Nat.floor ((m : ℝ) * (s : ℝ) / (2 * (n : ℝ)))
    let r₁ : ℕ := Nat.floor (3 * (m : ℝ) * (s : ℝ) / (4 * (n : ℝ)))
    -- Lower-tail ratio: for `1 ≤ r ≤ r₁`, `a (r - 1) ≤ (3 / 4) * a r`!
    have hlow_step : ∀ r, 1 ≤ r → r ≤ r₁ → a (r - 1) ≤ (3 / 4) * a r := by
      intro r hr1 hrr1
      have hr_le : (r : ℝ) ≤ 3 * (m : ℝ) * (s : ℝ) / (4 * (n : ℝ)) :=
        le_trans (show (r : ℝ) ≤ (r₁ : ℝ) by exact_mod_cast hrr1) (Nat.floor_le (by positivity))
      have hr_le_m : 4 * r ≤ m := by
        have : (r : ℝ) ≤ (m : ℝ) / 4 := by
          have hs_small' : (256 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_small
          have hs_le : (s : ℝ) ≤ (n : ℝ) / 256 := by rw [le_div_iff₀ (by norm_num)]; linarith
          have : 3 * (m : ℝ) * (s : ℝ) / (4 * (n : ℝ)) ≤ (m : ℝ) / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          linarith
        exact_mod_cast (show 4 * (r : ℝ) ≤ (m : ℝ) by linarith)
      have hr_le_s : 8 * r ≤ 3 * s := by
        have h2mn : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2m
        have : (r : ℝ) ≤ 3 * (s : ℝ) / 8 := by
          have : 3 * (m : ℝ) * (s : ℝ) / (4 * (n : ℝ)) ≤ 3 * (s : ℝ) / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          linarith
        exact_mod_cast (show 8 * (r : ℝ) ≤ 3 * (s : ℝ) by linarith)
      by_cases hnm : s - r + 1 ≤ n - 2 * m
      swap
      · have hzero : (n - 2 * m).choose (s - (r - 1)) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        have ha0 : a (r - 1) = 0 := by dsimp [a]; rw [hzero]; simp
        rw [ha0]; linarith [ha_nn r]
      -- Exact identity: `(2m - r + 1) * (s - r + 1) * a (r - 1) = r * (n - 2m - (s - r)) * a r`!
      have hid : ((2 * m - r + 1 : ℕ) : ℝ) * ((s - r + 1 : ℕ) : ℝ) * a (r - 1) =
          (r : ℝ) * ((n - 2 * m - (s - r) : ℕ) : ℝ) * a r := by
        dsimp [a]
        have h1 : r * (2 * m).choose r = (2 * m - r + 1) * (2 * m).choose (r - 1) := by
          have h := Nat.choose_succ_right_eq (2 * m) (r - 1)
          rw [Nat.sub_add_cancel hr1, show 2 * m - (r - 1) = 2 * m - r + 1 by omega] at h; linarith
        have h2 : (s - r + 1) * (n - 2 * m).choose (s - r + 1) = (n - 2 * m - (s - r)) * (n - 2 * m).choose (s - r) := by
          have h := Nat.choose_succ_right_eq (n - 2 * m) (s - r); linarith
        rw [show s - (r - 1) = s - r + 1 by omega]
        have h1r : (r : ℝ) * ((2 * m).choose r : ℝ) = ((2 * m - r + 1 : ℕ) : ℝ) * ((2 * m).choose (r - 1) : ℝ) := by
          exact_mod_cast h1
        have h2r : ((s - r + 1 : ℕ) : ℝ) * ((n - 2 * m).choose (s - r + 1) : ℝ) =
            ((n - 2 * m - (s - r) : ℕ) : ℝ) * ((n - 2 * m).choose (s - r) : ℝ) := by exact_mod_cast h2
        calc ((2 * m - r + 1 : ℕ) : ℝ) * ((s - r + 1 : ℕ) : ℝ) * (((2 * m).choose (r - 1) : ℝ) * ((n - 2 * m).choose (s - r + 1) : ℝ))
            = (((2 * m - r + 1 : ℕ) : ℝ) * ((2 * m).choose (r - 1) : ℝ)) * (((s - r + 1 : ℕ) : ℝ) * ((n - 2 * m).choose (s - r + 1) : ℝ)) := by ring
          _ = ((r : ℝ) * ((2 * m).choose r : ℝ)) * (((n - 2 * m - (s - r) : ℕ) : ℝ) * ((n - 2 * m).choose (s - r) : ℝ)) := by rw [← h1r, h2r]
          _ = _ := by ring
      have hcoef : (r : ℝ) * ((n - 2 * m - (s - r) : ℕ) : ℝ) ≤ (3 / 4) * (((2 * m - r + 1 : ℕ) : ℝ) * ((s - r + 1 : ℕ) : ℝ)) := by
        have hnum : (r : ℝ) * ((n - 2 * m - (s - r) : ℕ) : ℝ) ≤ (3 / 4) * (m : ℝ) * (s : ℝ) := by
          have hle_n : ((n - 2 * m - (s - r) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 2 * m - (s - r) ≤ n)
          have h1 := mul_le_mul hr_le hle_n (Nat.cast_nonneg _) (by positivity)
          have h2 : 3 * (m : ℝ) * (s : ℝ) / (4 * (n : ℝ)) * (n : ℝ) = (3 / 4) * (m : ℝ) * (s : ℝ) := by
            field_simp [ne_of_gt hn_pos]
          linarith
        have hden1 : (7 / 4) * (m : ℝ) ≤ ((2 * m - r + 1 : ℕ) : ℝ) := by
          have h7 : 7 * m ≤ 4 * (2 * m - r + 1) := by omega
          have h7r : (7 : ℝ) * (m : ℝ) ≤ 4 * ((2 * m - r + 1 : ℕ) : ℝ) := by exact_mod_cast h7
          linarith
        have hden2 : (5 / 8) * (s : ℝ) ≤ ((s - r + 1 : ℕ) : ℝ) := by
          have h5 : 5 * s ≤ 8 * (s - r + 1) := by omega
          have h5r : (5 : ℝ) * (s : ℝ) ≤ 8 * ((s - r + 1 : ℕ) : ℝ) := by exact_mod_cast h5
          linarith
        have hprod : (m : ℝ) * (s : ℝ) ≤ ((2 * m - r + 1 : ℕ) : ℝ) * ((s - r + 1 : ℕ) : ℝ) := by
          nlinarith [mul_le_mul hden1 hden2 (by positivity) (by positivity)]
        linarith
      have hden_pos : 0 < ((2 * m - r + 1 : ℕ) : ℝ) * ((s - r + 1 : ℕ) : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hcoef (ha_nn r)
      have h1 : ((2 * m - r + 1 : ℕ) : ℝ) * ((s - r + 1 : ℕ) : ℝ) * a (r - 1) ≤
          ((2 * m - r + 1 : ℕ) : ℝ) * ((s - r + 1 : ℕ) : ℝ) * ((3 / 4) * a r) := by linarith [hid, hmul]
      exact le_of_mul_le_mul_left h1 hden_pos
    -- Upper-tail ratio: for `r ≥ m / 4` and `r < s`, `a (r + 1) ≤ (1 / 2) * a r`!
    have hhigh_step : ∀ r, m / 4 ≤ r → r < s → a (r + 1) ≤ (1 / 2) * a r := by
      intro r hrm hrs
      by_cases hr2m : 2 * m ≤ r + 1
      · by_cases heq : 2 * m = r + 1
        · -- `r = 2m - 1`, handle uniformly via the exact identity below!
          have hr_lt_2m : r < 2 * m := by omega
          have hid : ((r + 1 : ℕ) : ℝ) * ((n - 2 * m - s + r + 1 : ℕ) : ℝ) * a (r + 1) =
              ((2 * m - r : ℕ) : ℝ) * ((s - r : ℕ) : ℝ) * a r := by
            dsimp [a]
            have h1 : (r + 1) * (2 * m).choose (r + 1) = (2 * m - r) * (2 * m).choose r := by
              linarith [Nat.choose_succ_right_eq (2 * m) r]
            have h2 : (s - r) * (n - 2 * m).choose (s - r) = (n - 2 * m - s + r + 1) * (n - 2 * m).choose (s - (r + 1)) := by
              have h := Nat.choose_succ_right_eq (n - 2 * m) (s - (r + 1))
              rw [show s - (r + 1) + 1 = s - r by omega, show n - 2 * m - (s - (r + 1)) = n - 2 * m - s + r + 1 by omega] at h
              linarith
            have h1r : ((r + 1 : ℕ) : ℝ) * ((2 * m).choose (r + 1) : ℝ) = ((2 * m - r : ℕ) : ℝ) * ((2 * m).choose r : ℝ) := by
              exact_mod_cast h1
            have h2r : ((s - r : ℕ) : ℝ) * ((n - 2 * m).choose (s - r) : ℝ) =
                ((n - 2 * m - s + r + 1 : ℕ) : ℝ) * ((n - 2 * m).choose (s - (r + 1)) : ℝ) := by exact_mod_cast h2
            calc ((r + 1 : ℕ) : ℝ) * ((n - 2 * m - s + r + 1 : ℕ) : ℝ) * (((2 * m).choose (r + 1) : ℝ) * ((n - 2 * m).choose (s - (r + 1)) : ℝ))
                = (((r + 1 : ℕ) : ℝ) * ((2 * m).choose (r + 1) : ℝ)) * (((n - 2 * m - s + r + 1 : ℕ) : ℝ) * ((n - 2 * m).choose (s - (r + 1)) : ℝ)) := by ring
              _ = (((2 * m - r : ℕ) : ℝ) * ((2 * m).choose r : ℝ)) * (((s - r : ℕ) : ℝ) * ((n - 2 * m).choose (s - r) : ℝ)) := by rw [h1r, ← h2r]
              _ = _ := by ring
          have hcoef : ((2 * m - r : ℕ) : ℝ) * ((s - r : ℕ) : ℝ) ≤
              (1 / 2) * (((r + 1 : ℕ) : ℝ) * ((n - 2 * m - s + r + 1 : ℕ) : ℝ)) := by
            have h1 : 2 * (2 * m - r) * (s - r) ≤ (r + 1) * (n - 2 * m - s + r + 1) := by
              have ha1 : 2 * m - r ≤ 2 * m := by omega
              have ha2 : s - r ≤ s := by omega
              have hb1 : m ≤ 4 * (r + 1) := by omega
              have hb2 : 3 * n ≤ 32 * (n - 2 * m - s + r + 1) := by omega
              nlinarith
            have h1r : (2 : ℝ) * ((2 * m - r : ℕ) : ℝ) * ((s - r : ℕ) : ℝ) ≤
                ((r + 1 : ℕ) : ℝ) * ((n - 2 * m - s + r + 1 : ℕ) : ℝ) := by exact_mod_cast h1
            linarith
          have hden_pos : 0 < ((r + 1 : ℕ) : ℝ) * ((n - 2 * m - s + r + 1 : ℕ) : ℝ) := by
            have : 0 < n - 2 * m - s + r + 1 := by omega
            positivity
          have hmul := mul_le_mul_of_nonneg_right hcoef (ha_nn r)
          exact le_of_mul_le_mul_left (by linarith [hid, hmul]) hden_pos
        · have h0 : (2 * m).choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          dsimp [a]; rw [h0, Nat.cast_zero, zero_mul]; exact mul_nonneg (by norm_num) (ha_nn r)
      · have hid : ((r + 1 : ℕ) : ℝ) * ((n - 2 * m - s + r + 1 : ℕ) : ℝ) * a (r + 1) =
            ((2 * m - r : ℕ) : ℝ) * ((s - r : ℕ) : ℝ) * a r := by
          dsimp [a]
          have h1 : (r + 1) * (2 * m).choose (r + 1) = (2 * m - r) * (2 * m).choose r := by
            linarith [Nat.choose_succ_right_eq (2 * m) r]
          have h2 : (s - r) * (n - 2 * m).choose (s - r) = (n - 2 * m - s + r + 1) * (n - 2 * m).choose (s - (r + 1)) := by
            have h := Nat.choose_succ_right_eq (n - 2 * m) (s - (r + 1))
            rw [show s - (r + 1) + 1 = s - r by omega, show n - 2 * m - (s - (r + 1)) = n - 2 * m - s + r + 1 by omega] at h
            linarith
          have h1r : ((r + 1 : ℕ) : ℝ) * ((2 * m).choose (r + 1) : ℝ) = ((2 * m - r : ℕ) : ℝ) * ((2 * m).choose r : ℝ) := by
            exact_mod_cast h1
          have h2r : ((s - r : ℕ) : ℝ) * ((n - 2 * m).choose (s - r) : ℝ) =
              ((n - 2 * m - s + r + 1 : ℕ) : ℝ) * ((n - 2 * m).choose (s - (r + 1)) : ℝ) := by exact_mod_cast h2
          calc ((r + 1 : ℕ) : ℝ) * ((n - 2 * m - s + r + 1 : ℕ) : ℝ) * (((2 * m).choose (r + 1) : ℝ) * ((n - 2 * m).choose (s - (r + 1)) : ℝ))
              = (((r + 1 : ℕ) : ℝ) * ((2 * m).choose (r + 1) : ℝ)) * (((n - 2 * m - s + r + 1 : ℕ) : ℝ) * ((n - 2 * m).choose (s - (r + 1)) : ℝ)) := by ring
            _ = (((2 * m - r : ℕ) : ℝ) * ((2 * m).choose r : ℝ)) * (((s - r : ℕ) : ℝ) * ((n - 2 * m).choose (s - r) : ℝ)) := by rw [h1r, ← h2r]
            _ = _ := by ring
        have hcoef : ((2 * m - r : ℕ) : ℝ) * ((s - r : ℕ) : ℝ) ≤
            (1 / 2) * (((r + 1 : ℕ) : ℝ) * ((n - 2 * m - s + r + 1 : ℕ) : ℝ)) := by
          have h1 : 2 * (2 * m - r) * (s - r) ≤ (r + 1) * (n - 2 * m - s + r + 1) := by
            have ha1 : 2 * m - r ≤ 2 * m := by omega
            have ha2 : s - r ≤ s := by omega
            have hb1 : m ≤ 4 * (r + 1) := by omega
            have hb2 : 3 * n ≤ 32 * (n - 2 * m - s + r + 1) := by omega
            nlinarith
          have h1r : (2 : ℝ) * ((2 * m - r : ℕ) : ℝ) * ((s - r : ℕ) : ℝ) ≤
              ((r + 1 : ℕ) : ℝ) * ((n - 2 * m - s + r + 1 : ℕ) : ℝ) := by exact_mod_cast h1
          linarith
        have hden_pos : 0 < ((r + 1 : ℕ) : ℝ) * ((n - 2 * m - s + r + 1 : ℕ) : ℝ) := by
          have : 0 < n - 2 * m - s + r + 1 := by omega
          positivity
        have hmul := mul_le_mul_of_nonneg_right hcoef (ha_nn r)
        exact le_of_mul_le_mul_left (by linarith [hid, hmul]) hden_pos
    -- Sum the 3 pieces of `∑ k ∈ range (m + 1), if 2k ≤ s then C(m, k) C(n-2m, s-2k) else 0`:
    -- Piece 1 (`2k ≤ r₀`): `≤ ∑_{r ≤ r₀} a r ≤ 4 * (3/4)^{r₁ - r₀} * C(n, s) ≤ 6 * exp(-m s / (16 n)) * C(n, s)`
    -- Piece 2 (`r₀ < 2k ≤ m / 2`): `≤ (1/2)^{r₀ / 2} * C(n, s) ≤ exp(-m s / (8 n)) * C(n, s)`
    -- Piece 3 (`2k > m / 2`): `≤ ∑_{r > m/2} a r ≤ 2 * (1/2)^{m / 4} * C(n, s) ≤ 2 * exp(-m s / (8 n)) * C(n, s)`!
    have hm_ge : 20480 ≤ m := by
      have hs_small' : (256 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_small
      have hs_le : (s : ℝ) ≤ (n : ℝ) / 256 := by rw [le_div_iff₀ (by norm_num)]; linarith
      have : (20480 : ℝ) < (m : ℝ) := by
        have h1 : (m : ℝ) * (s : ℝ) / (n : ℝ) ≤ (m : ℝ) / 256 := by
          rw [div_le_div_iff₀ hn_pos (by norm_num)]; nlinarith
        linarith
      exact_mod_cast le_of_lt this
    have hr1_le_s : r₁ ≤ s := by
      have h1 : (r₁ : ℝ) ≤ 3 * (m : ℝ) * (s : ℝ) / (4 * (n : ℝ)) := Nat.floor_le (by positivity)
      have h2mn : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2m
      have h2 : (r₁ : ℝ) ≤ (s : ℝ) := by
        have : 3 * (m : ℝ) * (s : ℝ) / (4 * (n : ℝ)) ≤ (s : ℝ) := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        linarith
      exact_mod_cast h2
    have hlow_pow : ∀ r ≤ r₁, a r ≤ (3 / 4 : ℝ) ^ (r₁ - r) * a r₁ := by
      intro r hr
      have hind : ∀ d, d ≤ r₁ → a (r₁ - d) ≤ (3 / 4 : ℝ) ^ d * a r₁ := fun d => by
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have h1 := hlow_step (r₁ - d) (by omega) (by omega)
          rw [show r₁ - d - 1 = r₁ - (d + 1) by omega] at h1
          have h2 := ih (by omega)
          calc a (r₁ - (d + 1)) ≤ (3 / 4) * a (r₁ - d) := h1
            _ ≤ (3 / 4) * ((3 / 4) ^ d * a r₁) := mul_le_mul_of_nonneg_left h2 (by norm_num)
            _ = (3 / 4) ^ (d + 1) * a r₁ := by rw [pow_succ']; ring
      have h := hind (r₁ - r) (by omega)
      rwa [Nat.sub_sub_self hr] at h
    have hr1_ge_r0 : r₀ ≤ r₁ := Nat.floor_mono (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hms_nn : 0 ≤ (m : ℝ) * (s : ℝ) := by positivity
      nlinarith)
    have hP1 : ∑ r ∈ range (r₀ + 1), a r ≤ 6 * Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) * (n.choose s : ℝ) := by
      have har1_le : a r₁ ≤ (n.choose s : ℝ) := by
        rw [← ha_sum]
        exact Finset.single_le_sum (fun r _ => ha_nn r) (mem_range.mpr (by omega))
      have hgeom : ∑ r ∈ range (r₀ + 1), (3 / 4 : ℝ) ^ (r₁ - r) ≤ 4 * (3 / 4 : ℝ) ^ (r₁ - r₀) := by
        have hrew : ∑ r ∈ range (r₀ + 1), (3 / 4 : ℝ) ^ (r₁ - r) =
            (3 / 4 : ℝ) ^ (r₁ - r₀) * ∑ d ∈ range (r₀ + 1), (3 / 4 : ℝ) ^ d := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun r _ => r₀ - r)
            (fun r hr => mem_range.mpr (by have := mem_range.mp hr; omega))
            (fun r₁' hr₁' r₂' hr₂' h => by have := mem_range.mp hr₁'; have := mem_range.mp hr₂'; omega)
            (fun d hd => ⟨r₀ - d, mem_range.mpr (by have := mem_range.mp hd; omega), by have := mem_range.mp hd; omega⟩)
            (fun r hr => by
              have hle : r ≤ r₀ := Nat.lt_succ_iff.mp (mem_range.mp hr)
              rw [← pow_add, show r₁ - r₀ + (r₀ - r) = r₁ - r by omega])
        rw [hrew]
        have hsum_le4 : ∑ d ∈ range (r₀ + 1), (3 / 4 : ℝ) ^ d ≤ 4 := by
          rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
          have hnn : 0 ≤ (3 / 4 : ℝ) ^ (r₀ + 1) := by positivity
          have heq4 : ((3 / 4 : ℝ) ^ (r₀ + 1) - 1) / (3 / 4 - 1) = 4 * (1 - (3 / 4 : ℝ) ^ (r₀ + 1)) := by ring
          linarith
        exact mul_le_mul_of_nonneg_left hsum_le4 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) _) |>.trans_eq (mul_comm _ 4)
      have h34_le : 4 * (3 / 4 : ℝ) ^ (r₁ - r₀) ≤ 6 * Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) := by
        have hdiff : (m : ℝ) * (s : ℝ) / (4 * (n : ℝ)) - 1 ≤ ((r₁ - r₀ : ℕ) : ℝ) := by
          rw [Nat.cast_sub hr1_ge_r0]
          have h1 := Nat.lt_floor_add_one (3 * (m : ℝ) * (s : ℝ) / (4 * (n : ℝ)))
          have h2 := Nat.floor_le (show 0 ≤ (m : ℝ) * (s : ℝ) / (2 * (n : ℝ)) by positivity)
          have h3 : 3 * (m : ℝ) * (s : ℝ) / (4 * (n : ℝ)) - (m : ℝ) * (s : ℝ) / (2 * (n : ℝ)) =
              (m : ℝ) * (s : ℝ) / (4 * (n : ℝ)) := by ring
          dsimp [r₀, r₁]; linarith
        have h34_exp : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
          have := Real.add_one_le_exp (-1 / 4 : ℝ); linarith
        -- Wait: `3/4 = 1 - 1/4 ≤ exp(-1/4)` directly!
        have hpow : (3 / 4 : ℝ) ^ (r₁ - r₀) ≤ Real.exp (-((r₁ - r₀ : ℕ) : ℝ) / 4) := by
          calc (3 / 4 : ℝ) ^ (r₁ - r₀) ≤ (Real.exp (-1 / 4)) ^ (r₁ - r₀) := pow_le_pow_left₀ (by norm_num) h34_exp _
            _ = Real.exp (-((r₁ - r₀ : ℕ) : ℝ) / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring
        have hexp_14 : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
          -- `exp(1/4) = (exp 1)^(1/4) ≤ 3^(1/4) ≤ 3/2` since `(3/2)^4 = 81/16 > 3 > exp 1`!
          have h1 : Real.exp 1 < (3 / 2 : ℝ) ^ 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have h2 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          by_contra hgt; push_neg at hgt
          have h3 : (3 / 2 : ℝ) ^ 4 < (Real.exp (1 / 4 : ℝ)) ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
          linarith
        calc 4 * (3 / 4 : ℝ) ^ (r₁ - r₀)
            ≤ 4 * Real.exp (-((r₁ - r₀ : ℕ) : ℝ) / 4) := mul_le_mul_of_nonneg_left hpow (by norm_num)
          _ ≤ 4 * Real.exp (1 / 4 - (m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
              have h4 : -((m : ℝ) * (s : ℝ) / (4 * (n : ℝ)) - 1) / 4 = 1 / 4 - (m : ℝ) * (s : ℝ) / (16 * (n : ℝ)) := by ring
              linarith
          _ = 4 * Real.exp (1 / 4) * Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) := by
              rw [sub_eq_add_neg, Real.exp_add]; ring
          _ ≤ 6 * Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) :=
              mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))
      calc ∑ r ∈ range (r₀ + 1), a r
          ≤ ∑ r ∈ range (r₀ + 1), (3 / 4 : ℝ) ^ (r₁ - r) * a r₁ :=
            Finset.sum_le_sum fun r hr => hlow_pow r (by have := mem_range.mp hr; omega)
        _ = (∑ r ∈ range (r₀ + 1), (3 / 4 : ℝ) ^ (r₁ - r)) * a r₁ := (Finset.sum_mul _ _ _).symm
        _ ≤ (4 * (3 / 4 : ℝ) ^ (r₁ - r₀)) * (n.choose s : ℝ) :=
            mul_le_mul hgeom har1_le (ha_nn r₁) (by positivity)
        _ ≤ 6 * Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) * (n.choose s : ℝ) :=
            mul_le_mul_of_nonneg_right h34_le (le_of_lt hns_pos)
    have hP3 : ∑ r ∈ (range (s + 1)).filter (fun r => m / 2 < r), a r ≤
        2 * Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) * (n.choose s : ℝ) := by
      -- For `r > m / 2`, `r ≥ m / 4 + m / 4`, so `a r ≤ (1/2)^{r - m/4} * a (m/4) ≤ (1/2)^{r - m/4} * C(n, s)`!
      let m4 := m / 4
      have hhigh_pow : ∀ r, m4 ≤ r → r ≤ s → a r ≤ (1 / 2 : ℝ) ^ (r - m4) * a m4 := by
        intro r hrm hrs
        have hind : ∀ d, m4 + d ≤ s → a (m4 + d) ≤ (1 / 2 : ℝ) ^ d * a m4 := fun d => by
          induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro hd
            have h1 := hhigh_step (m4 + d) (by omega) (by omega)
            have h2 := ih (by omega)
            calc a (m4 + d + 1) ≤ (1 / 2) * a (m4 + d) := h1
              _ ≤ (1 / 2) * ((1 / 2) ^ d * a m4) := mul_le_mul_of_nonneg_left h2 (by norm_num)
              _ = (1 / 2) ^ (d + 1) * a m4 := by rw [pow_succ']; ring
        have h := hind (r - m4) (by omega)
        rwa [Nat.add_sub_cancel' hrm] at h
      by_cases hs_le_m2 : s ≤ m / 2
      · have hemp : (range (s + 1)).filter (fun r => m / 2 < r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro r hr; have := mem_range.mp hr; omega
        rw [hemp, Finset.sum_empty]; positivity
      · push_neg at hs_le_m2
        have ham4_le : a m4 ≤ (n.choose s : ℝ) := by
          rw [← ha_sum]; exact Finset.single_le_sum (fun r _ => ha_nn r) (mem_range.mpr (by omega))
        have hgeom : ∑ r ∈ (range (s + 1)).filter (fun r => m / 2 < r), (1 / 2 : ℝ) ^ (r - m4) ≤
            2 * (1 / 2 : ℝ) ^ (m / 2 - m4 + 1) := by
          have hrew : ∑ r ∈ (range (s + 1)).filter (fun r => m / 2 < r), (1 / 2 : ℝ) ^ (r - m4) =
              (1 / 2 : ℝ) ^ (m / 2 - m4 + 1) * ∑ d ∈ range (s - m / 2), (1 / 2 : ℝ) ^ d := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun r _ => r - (m / 2 + 1))
              (fun r hr => mem_range.mpr (by have := mem_range.mp (mem_filter.mp hr).1; have := (mem_filter.mp hr).2; omega))
              (fun r₁' hr₁' r₂' hr₂' h => by have := (mem_filter.mp hr₁').2; have := (mem_filter.mp hr₂').2; omega)
              (fun d hd => ⟨m / 2 + 1 + d, mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hd; omega), by omega⟩, by omega⟩)
              (fun r hr => by
                have hgt := (mem_filter.mp hr).2
                rw [← pow_add, show m / 2 - m4 + 1 + (r - (m / 2 + 1)) = r - m4 by omega])
          rw [hrew]
          have hsum2 : ∑ d ∈ range (s - m / 2), (1 / 2 : ℝ) ^ d ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hnn : 0 ≤ (1 / 2 : ℝ) ^ (s - m / 2) := by positivity
            have heq2 : ((1 / 2 : ℝ) ^ (s - m / 2) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (s - m / 2)) := by ring
            linarith
          exact mul_le_mul_of_nonneg_left hsum2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _) |>.trans_eq (mul_comm _ 2)
        have hpow_exp : (1 / 2 : ℝ) ^ (m / 2 - m4 + 1) ≤ Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) := by
          have h12 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
            have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
          calc (1 / 2 : ℝ) ^ (m / 2 - m4 + 1)
              ≤ (Real.exp (-1 / 2)) ^ (m / 2 - m4 + 1) := pow_le_pow_left₀ (by norm_num) h12 _
            _ = Real.exp (-((m / 2 - m4 + 1 : ℕ) : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) := by
                apply Real.exp_le_exp.mpr
                have hm_lb : (m : ℝ) / 4 ≤ ((m / 2 - m4 + 1 : ℕ) : ℝ) := by
                  have h4 : m ≤ 4 * (m / 2 - m4 + 1) := by omega
                  have h4r : (m : ℝ) ≤ 4 * ((m / 2 - m4 + 1 : ℕ) : ℝ) := by exact_mod_cast h4
                  linarith
                have hs_small' : (256 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_small
                have hs_le : (s : ℝ) ≤ (n : ℝ) / 256 := by rw [le_div_iff₀ (by norm_num)]; linarith
                have hms_le : (m : ℝ) * (s : ℝ) / (16 * (n : ℝ)) ≤ (m : ℝ) / 8 := by
                  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
                have hneg : -(m : ℝ) * (s : ℝ) / (16 * (n : ℝ)) = -((m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) := by ring
                linarith
        calc ∑ r ∈ (range (s + 1)).filter (fun r => m / 2 < r), a r
            ≤ ∑ r ∈ (range (s + 1)).filter (fun r => m / 2 < r), (1 / 2 : ℝ) ^ (r - m4) * a m4 :=
              Finset.sum_le_sum fun r hr => hhigh_pow r (by have := (mem_filter.mp hr).2; omega)
                (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hr).1))
          _ = (∑ r ∈ (range (s + 1)).filter (fun r => m / 2 < r), (1 / 2 : ℝ) ^ (r - m4)) * a m4 :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (2 * (1 / 2 : ℝ) ^ (m / 2 - m4 + 1)) * (n.choose s : ℝ) :=
              mul_le_mul hgeom ham4_le (ha_nn m4) (by positivity)
          _ ≤ 2 * Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) * (n.choose s : ℝ) := by
              nlinarith [hpow_exp, hns_pos]
    -- Piece 2 (`r₀ < 2k ≤ m / 2`): for each such `k`, `4k ≤ m`, so `m.choose k ≤ (1/2)^k * (2m).choose (2k) ≤ exp(-m s / (16 n)) * (2m).choose (2k)`!
    have hP2 : ∑ k ∈ (range (m + 1)).filter (fun k => 2 * k ≤ s ∧ r₀ < 2 * k ∧ 2 * k ≤ m / 2),
        (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ) ≤
        Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) * (n.choose s : ℝ) := by
      have hterm : ∀ k ∈ (range (m + 1)).filter (fun k => 2 * k ≤ s ∧ r₀ < 2 * k ∧ 2 * k ≤ m / 2),
          (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ) ≤
          Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) * a (2 * k) := by
        intro k hk
        have h4k : 4 * k ≤ m := by have := (mem_filter.mp hk).2.2.2; omega
        have hk_gt : (m : ℝ) * (s : ℝ) / (4 * (n : ℝ)) - 1 / 2 < (k : ℝ) := by
          have h1 : (r₀ : ℝ) < 2 * (k : ℝ) := by exact_mod_cast (mem_filter.mp hk).2.2.1
          have h2 := Nat.lt_floor_add_one ((m : ℝ) * (s : ℝ) / (2 * (n : ℝ)))
          have h3 : ((m : ℝ) * (s : ℝ) / (2 * (n : ℝ)) - 1) / 2 = (m : ℝ) * (s : ℝ) / (4 * (n : ℝ)) - 1 / 2 := by ring
          dsimp [r₀] at h1; linarith
        have hch : (2 : ℝ) ^ k * (m.choose k : ℝ) ≤ ((2 * m).choose (2 * k) : ℝ) := by
          exact_mod_cast choose_double_ge.2 h4k
        have h12k : (1 / 2 : ℝ) ^ k ≤ Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) := by
          have h12 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
          calc (1 / 2 : ℝ) ^ k ≤ (Real.exp (-1 / 2)) ^ k := pow_le_pow_left₀ (by norm_num) h12 k
            _ = Real.exp (-(k : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) := by
                apply Real.exp_le_exp.mpr
                have h4 : (m : ℝ) * (s : ℝ) / (16 * (n : ℝ)) = ((m : ℝ) * (s : ℝ) / (n : ℝ)) / 16 := by ring
                have h5 : (m : ℝ) * (s : ℝ) / (4 * (n : ℝ)) = ((m : ℝ) * (s : ℝ) / (n : ℝ)) / 4 := by ring
                have h6 : -(m : ℝ) * (s : ℝ) / (16 * (n : ℝ)) = -((m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) := by ring
                linarith
        have hmk : (m.choose k : ℝ) ≤ (1 / 2 : ℝ) ^ k * ((2 * m).choose (2 * k) : ℝ) := by
          rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀' (by positivity)]; exact hch
        dsimp [a]
        calc (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ)
            ≤ ((1 / 2 : ℝ) ^ k * ((2 * m).choose (2 * k) : ℝ)) * ((n - 2 * m).choose (s - 2 * k) : ℝ) :=
              mul_le_mul_of_nonneg_right hmk (Nat.cast_nonneg _)
          _ ≤ Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) * (((2 * m).choose (2 * k) : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ)) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h12k (by positivity)
      calc _ ≤ ∑ k ∈ (range (m + 1)).filter (fun k => 2 * k ≤ s ∧ r₀ < 2 * k ∧ 2 * k ≤ m / 2),
              Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) * a (2 * k) := Finset.sum_le_sum hterm
        _ = Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) *
              ∑ r ∈ ((range (m + 1)).filter (fun k => 2 * k ≤ s ∧ r₀ < 2 * k ∧ 2 * k ≤ m / 2)).image (fun k => 2 * k), a r := by
            rw [← Finset.mul_sum, Finset.sum_image (fun k₁ _ k₂ _ h => by omega)]
        _ ≤ Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) * (n.choose s : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
            rw [← ha_sum]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => ha_nn r)
            intro r hr; rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
            exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).2.1)
    -- Combine Pieces 1, 2, 3: total `≤ 9 * exp(-m s / (16 n)) * C(n, s) ≤ exp(-(1/640) m s / n) * C(n, s)`!
    have htot : ∑ k ∈ range (m + 1), (if 2 * k ≤ s then (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ) else 0) ≤
        9 * Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) * (n.choose s : ℝ) := by
      let S_all := (range (m + 1)).filter (fun k => 2 * k ≤ s)
      let S1 := S_all.filter (fun k => 2 * k ≤ r₀)
      let S2 := S_all.filter (fun k => r₀ < 2 * k ∧ 2 * k ≤ m / 2)
      let S3 := S_all.filter (fun k => m / 2 < 2 * k)
      have hS_sub : S_all ⊆ S1 ∪ S2 ∪ S3 := by
        intro k hk
        by_cases h1 : 2 * k ≤ r₀
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_filter.mpr ⟨hk, h1⟩))
        · by_cases h2 : 2 * k ≤ m / 2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_filter.mpr ⟨hk, by omega, h2⟩))
          · exact Finset.mem_union_right _ (mem_filter.mpr ⟨hk, by omega⟩)
      have h1_le : ∑ k ∈ S1, (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ) ≤ ∑ r ∈ range (r₀ + 1), a r := by
        calc ∑ k ∈ S1, (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ)
            ≤ ∑ k ∈ S1, a (2 * k) := Finset.sum_le_sum fun k hk => by
              dsimp [a]
              have hch : m.choose k ≤ (2 * m).choose (2 * k) := by
                by_cases hk0 : k = 0
                · subst hk0; simp
                · by_cases hkm : k = m
                  · subst hkm; simp
                  · have hlt : k < m := by have := mem_range.mp (mem_filter.mp (mem_filter.mp hk).1).1; omega
                    exact le_trans (by omega : m.choose k ≤ 2 * m.choose k) (choose_double_ge.1 (by omega) hlt)
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch) (Nat.cast_nonneg _)
          _ = ∑ r ∈ S1.image (fun k => 2 * k), a r := (Finset.sum_image (fun k₁ _ k₂ _ h => by omega)).symm
          _ ≤ ∑ r ∈ range (r₀ + 1), a r := Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
              rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
              exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).2)) (fun r _ _ => ha_nn r)
      have h3_le : ∑ k ∈ S3, (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ) ≤
          ∑ r ∈ (range (s + 1)).filter (fun r => m / 2 < r), a r := by
        calc ∑ k ∈ S3, (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ)
            ≤ ∑ k ∈ S3, a (2 * k) := Finset.sum_le_sum fun k hk => by
              dsimp [a]
              have hch : m.choose k ≤ (2 * m).choose (2 * k) := by
                by_cases hk0 : k = 0
                · subst hk0; simp
                · by_cases hkm : k = m
                  · subst hkm; simp
                  · have hlt : k < m := by have := mem_range.mp (mem_filter.mp (mem_filter.mp hk).1).1; omega
                    exact le_trans (by omega : m.choose k ≤ 2 * m.choose k) (choose_double_ge.1 (by omega) hlt)
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch) (Nat.cast_nonneg _)
          _ = ∑ r ∈ S3.image (fun k => 2 * k), a r := (Finset.sum_image (fun k₁ _ k₂ _ h => by omega)).symm
          _ ≤ ∑ r ∈ (range (s + 1)).filter (fun r => m / 2 < r), a r := Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
              rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
              exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp (mem_filter.mp hk).1).2),
                (mem_filter.mp hk).2⟩) (fun r _ _ => ha_nn r)
      have hS2_eq : S2 = (range (m + 1)).filter (fun k => 2 * k ≤ s ∧ r₀ < 2 * k ∧ 2 * k ≤ m / 2) := by
        ext k; simp [S2, S_all, and_assoc]
      rw [← Finset.sum_filter]
      calc ∑ k ∈ S_all, (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ)
          ≤ ∑ k ∈ S1 ∪ S2 ∪ S3, (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
        _ ≤ (∑ k ∈ S1, (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ)) +
            (∑ k ∈ S2, (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ)) +
            (∑ k ∈ S3, (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ)) := by
            have h12 := Finset.sum_union_inter (f := fun k => (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ))
              (s₁ := S1 ∪ S2) (s₂ := S3)
            have h11 := Finset.sum_union_inter (f := fun k => (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ))
              (s₁ := S1) (s₂ := S2)
            have hnn12 : 0 ≤ ∑ k ∈ (S1 ∪ S2) ∩ S3, (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ) :=
              Finset.sum_nonneg fun _ _ => by positivity
            have hnn11 : 0 ≤ ∑ k ∈ S1 ∩ S2, (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ) :=
              Finset.sum_nonneg fun _ _ => by positivity
            linarith
        _ ≤ 9 * Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) * (n.choose s : ℝ) := by
            rw [hS2_eq] at *; linarith [h1_le, hP1, hP2, h3_le, hP3]
    rw [div_le_iff₀ hns_pos]
    refine htot.trans (mul_le_mul_of_nonneg_right ?_ (le_of_lt hns_pos))
    -- `9 * exp(-z / 16) ≤ exp(-z / 640)` for `z = m * s / n > 80` (since `9 < exp(3)` and `z/16 - z/640 > 4.8`)!
    have h9 : (9 : ℝ) ≤ Real.exp 3 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
    calc 9 * Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ)))
        ≤ Real.exp 3 * Real.exp (-(m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right h9 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (3 - (m : ℝ) * (s : ℝ) / (16 * (n : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 / 640 : ℝ) * (m : ℝ) * (s : ℝ) / (n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have h1 : (m : ℝ) * (s : ℝ) / (16 * (n : ℝ)) = ((m : ℝ) * (s : ℝ) / (n : ℝ)) / 16 := by ring
          have h2 : -(1 / 640 : ℝ) * (m : ℝ) * (s : ℝ) / (n : ℝ) = -((m : ℝ) * (s : ℝ) / (n : ℝ)) / 640 := by ring
          linarith

set_option maxHeartbeats 800000 in
/-- **Self-contained Harrow–Kolla–Schulman Fourier decay (`lem:app-returns`(b)):**
For `10 ≤ t`, `256 * t ≤ n`, and any nonzero `w : Fin n → ZMod 2` of weight `h = hammingWt w ≥ 1`,
`|Û_K(w)| ≤ exp(-(1/10240) * t * min(h, n + 1 - h) / n)`. -/
theorem subsetFourier_hammingBall_decay {n t : ℕ} (ht10 : 10 ≤ t) (ht_small : 256 * t ≤ n)
    (w : Fin n → ZMod 2) (hw : w ≠ 0) :
    let h := hammingWt w
    |subsetFourier (hammingBall (ZMod 2) n t) w| ≤
      Real.exp (-(1 / 10240 : ℝ) * (t : ℝ) * ((min h (n + 1 - h) : ℕ) : ℝ) / (n : ℝ)) := by
  intro h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let K := hammingBall (ZMod 2) n t
  have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast card_hammingBall_pos (F := ZMod 2) n t
  have hh1 : 1 ≤ h := by
    by_contra h0; push_neg at h0
    have hwt0 : hammingWt w = 0 := by omega
    apply hw; funext i
    by_contra hi
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n => w j ≠ 0) := mem_filter.mpr ⟨mem_univ _, hi⟩
    have hpos : 0 < hammingWt w := Finset.card_pos.mpr ⟨i, by convert hmem⟩
    omega
  have hh_le_n : h ≤ n := by
    unfold h hammingWt
    exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
  -- Helper: number of vectors in `Fin n → ZMod 2` of exact weight `s` is `n.choose s`.
  have hWt_card : ∀ s : ℕ, (Finset.univ.filter (fun x : Fin n → ZMod 2 => hammingWt x = s)).card = n.choose s := by
    intro s
    have hpc : ((Finset.univ : Finset (Fin n)).powersetCard s).card = n.choose s := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hpc]
    refine Finset.card_bij (fun x _ => Finset.univ.filter (fun i : Fin n => x i ≠ 0)) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      have hwt : (Finset.univ.filter (fun i : Fin n => x i ≠ 0)).card = hammingWt x := by unfold hammingWt; congr 1; ext i; simp
      rw [hwt]; exact (mem_filter.mp hx).2
    · intro x₁ _ x₂ _ heq
      funext i
      have hi : x₁ i ≠ 0 ↔ x₂ i ≠ 0 := by have := Finset.ext_iff.mp heq i; simpa using this
      have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hz2 (x₁ i) with h1 | h1 <;> rcases hz2 (x₂ i) with h2 | h2 <;> simp_all
    · intro S hS
      have hwtS : hammingWt (fun i : Fin n => if i ∈ S then (1 : ZMod 2) else 0) = S.card := by
        unfold hammingWt
        have : Finset.univ.filter (fun i : Fin n => (if i ∈ S then (1 : ZMod 2) else 0) ≠ 0) = S := by ext i; simp
        convert congrArg Finset.card this
      refine ⟨fun i => if i ∈ S then 1 else 0, mem_filter.mpr ⟨mem_univ _, by rw [hwtS, (Finset.mem_powersetCard.mp hS).2]⟩,
        by ext i; simp⟩
  have hK_part : K.card = ∑ s ∈ range (t + 1), n.choose s := by
    have hbi : K = (range (t + 1)).biUnion (fun s => Finset.univ.filter (fun x : Fin n → ZMod 2 => hammingWt x = s)) := by
      ext x; simp [K, hammingBall, mem_range, Nat.lt_succ_iff]
    rw [hbi, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun s _ => hWt_card s
    · intro s₁ _ s₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
      intro x h1 h2; exact hne (h1.symm.trans h2)
  -- Case 1: `h = n` (all-ones vector `w = 1`): alternating sum telescopes to `(-1)^t * C(n - 1, t)`!
  by_cases hhn : h = n
  · have hw1 : w = fun _ => 1 := by
      funext i
      by_contra hi
      have h0 : w i = 0 := by
        have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        exact (hz2 (w i)).resolve_right hi
      have hlt : hammingWt w < n := by
        unfold hammingWt
        have hssub : Finset.univ.filter (fun j : Fin n => w j ≠ 0) ⊂ Finset.univ :=
          Finset.ssubset_univ_iff.mpr fun heq => by
            have hmem : i ∈ Finset.univ.filter (fun j : Fin n => w j ≠ 0) := by rw [heq]; exact mem_univ i
            exact (Finset.mem_filter.mp hmem).2 h0
        have hlt_card : (Finset.univ.filter (fun j : Fin n => w j ≠ 0)).card < n :=
          (Finset.card_lt_card hssub).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
        convert hlt_card
      omega
    have hchar1 : ∀ x : Fin n → ZMod 2, binChar w x = (-1 : ℝ) ^ hammingWt x := by
      intro x; rw [hw1]; unfold binChar
      have hsum : (∑ i : Fin n, (1 : ZMod 2) * x i) = (hammingWt x : ZMod 2) := by
        simp only [one_mul]; unfold hammingWt; rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        rcases hz2 (x i) with h | h <;> simp [h]
      rw [hsum]
      have hev : ((hammingWt x : ZMod 2) = 0) ↔ Even (hammingWt x) := by
        rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
      by_cases he : Even (hammingWt x)
      · rw [if_pos (hev.mpr he), he.neg_one_pow]
      · rw [if_neg (fun h => he (hev.mp h)), (Nat.not_even_iff_odd.mp he).neg_one_pow]
    have hsum_alt : ∑ x ∈ K, binChar w x = (-1 : ℝ) ^ t * ((n - 1).choose t : ℝ) := by
      have hbi : K = (range (t + 1)).biUnion (fun s => Finset.univ.filter (fun x : Fin n → ZMod 2 => hammingWt x = s)) := by
        ext x; simp [K, hammingBall, mem_range, Nat.lt_succ_iff]
      rw [hbi, Finset.sum_biUnion]
      · have hterm : ∀ s ∈ range (t + 1),
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => hammingWt x = s), binChar w x =
            (-1 : ℝ) ^ s * (n.choose s : ℝ) := fun s _ => by
          rw [Finset.sum_congr rfl (fun x hx => by rw [hchar1 x, (mem_filter.mp hx).2]),
            Finset.sum_const, hWt_card s, nsmul_eq_mul, mul_comm]
        rw [Finset.sum_congr rfl hterm]
        -- Telescoping Pascal identity by induction on `k ≤ t`:
        have htel : ∀ k : ℕ, ∑ s ∈ range (k + 1), (-1 : ℝ) ^ s * (n.choose s : ℝ) =
            (-1 : ℝ) ^ k * ((n - 1).choose k : ℝ) := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            have hpas : (n.choose (k + 1) : ℝ) = ((n - 1).choose k : ℝ) + ((n - 1).choose (k + 1) : ℝ) := by
              have hnat : n.choose (k + 1) = (n - 1).choose k + (n - 1).choose (k + 1) := by
                cases n with
                | zero => omega
                | succ m => simp [Nat.choose_succ_succ]
              exact_mod_cast hnat
            rw [hpas, pow_succ (-1 : ℝ) k]; ring
        exact htel t
      · intro s₁ _ s₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
        intro x h1 h2; exact hne (h1.symm.trans h2)
    unfold subsetFourier
    rw [hsum_alt, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hK_pos]
    have hK_ge : (n.choose t : ℝ) ≤ (K.card : ℝ) := by
      have h1 : n.choose t ≤ K.card := by
        rw [hK_part]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self t))
      exact_mod_cast h1
    have hrat : ((n - 1).choose t : ℝ) / (n.choose t : ℝ) = 1 - (t : ℝ) / (n : ℝ) := by
      have hnt_pos : (0 : ℝ) < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : t ≤ n)
      have hch : n * (n - 1).choose t = (n - t) * n.choose t := by
        have h1 := Nat.choose_mul_succ_eq (n - 1) t
        -- Use `Nat.choose_succ_left_eq`: `(n - t) * n.choose t = n * (n - 1).choose t`!
        have h2 : (n - t) * n.choose t = n * (n - 1).choose t := by
          cases n with
          | zero => omega
          | succ m =>
            simp only [Nat.add_sub_cancel]
            have h3 := Nat.choose_succ_right_eq (m + 1) t
            have h4 : (t + 1) * (m + 1).choose (t + 1) = (m + 1) * m.choose t := by
              linarith [Nat.add_one_mul_choose_eq m t]
            have h5 : m + 1 - t = (m + 1) - t := rfl
            -- `(m + 1 - t) * (m + 1).choose t = (t + 1) * (m + 1).choose (t + 1) = (m + 1) * m.choose t`!
            linarith
        exact h2.symm
      have hch_r : (n : ℝ) * ((n - 1).choose t : ℝ) = ((n : ℝ) - (t : ℝ)) * (n.choose t : ℝ) := by
        have : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub (by omega)
        rw [← this]; exact_mod_cast hch
      field_simp [ne_of_gt hnt_pos, ne_of_gt hn_pos]; linarith
    have hmin : min h (n + 1 - h) = 1 := by omega
    rw [hmin, Nat.cast_one, mul_one]
    calc ((n - 1).choose t : ℝ) / (K.card : ℝ)
        ≤ ((n - 1).choose t : ℝ) / (n.choose t : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast Nat.choose_pos (by omega : t ≤ n)) hK_ge
      _ = 1 - (t : ℝ) / (n : ℝ) := hrat
      _ ≤ Real.exp (-(t : ℝ) / (n : ℝ)) := by
          have h := Real.add_one_le_exp (-(t : ℝ) / (n : ℝ))
          have heq : -(t : ℝ) / (n : ℝ) + 1 = 1 - (t : ℝ) / (n : ℝ) := by ring
          linarith
      _ ≤ Real.exp (-(1 / 10240 : ℝ) * (t : ℝ) / (n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have htn0 : 0 ≤ (t : ℝ) / (n : ℝ) := by positivity
          have h1 : -(t : ℝ) / (n : ℝ) = -((t : ℝ) / (n : ℝ)) := by ring
          have h2 : -(1 / 10240 : ℝ) * (t : ℝ) / (n : ℝ) = -(1 / 10240 : ℝ) * ((t : ℝ) / (n : ℝ)) := by ring
          linarith
  -- Case 2: `1 ≤ h ≤ n - 1`! Set `m = min h (n - h) ≥ 1`, so `2m ≤ n` and `min h (n + 1 - h) ≤ 2m`!
  · set m : ℕ := min h (n - h)
    have hm1 : 1 ≤ m := by omega
    have h2m : 2 * m ≤ n := by omega
    have hmin_le : min h (n + 1 - h) ≤ 2 * m := by omega
    let S₁ : Finset (Fin n) := Finset.univ.filter (fun i => w i ≠ 0)
    let S₀ : Finset (Fin n) := Finset.univ.filter (fun i => w i = 0)
    have hS₁_card : S₁.card = h := by unfold S₁ h hammingWt; congr 1; ext i; simp
    have hS₀_card : S₀.card = n - h := by
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => w i ≠ 0)
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      have h0eq : S₀ = Finset.univ.filter (fun i : Fin n => ¬ w i ≠ 0) := by ext i; simp [S₀]
      have h1eq : (Finset.univ.filter (fun i : Fin n => w i ≠ 0)).card = h := hS₁_card
      rw [h0eq]; omega
    -- Choose `m` disjoint pairs `(f₁ r, f₀ r)` with `f₁ r ∈ S₁` (`w = 1`) and `f₀ r ∈ S₀` (`w = 0`)!
    let e₁ : Fin h ≃ ↥S₁ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS₁_card])).symm
    let e₀ : Fin (n - h) ≃ ↥S₀ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS₀_card])).symm
    let f₁ : Fin m → Fin n := fun r => (e₁ ⟨r.1, by omega⟩).1
    let f₀ : Fin m → Fin n := fun r => (e₀ ⟨r.1, by omega⟩).1
    have hf₁_inj : Function.Injective f₁ := fun r₁ r₂ heq => by
      have h1 : e₁ ⟨r₁.1, by omega⟩ = e₁ ⟨r₂.1, by omega⟩ := Subtype.ext heq
      have h2 := e₁.injective h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    have hf₀_inj : Function.Injective f₀ := fun r₁ r₂ heq => by
      have h1 : e₀ ⟨r₁.1, by omega⟩ = e₀ ⟨r₂.1, by omega⟩ := Subtype.ext heq
      have h2 := e₀.injective h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    have hf₁_w : ∀ r : Fin m, w (f₁ r) = 1 := fun r => by
      have hne : w (f₁ r) ≠ 0 := (mem_filter.mp (e₁ ⟨r.1, by omega⟩).2).2
      have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      exact (hz2 (w (f₁ r))).resolve_left hne
    have hf₀_w : ∀ r : Fin m, w (f₀ r) = 0 := fun r => (mem_filter.mp (e₀ ⟨r.1, by omega⟩).2).2
    have hf_disj : ∀ r₁ r₂ : Fin m, f₁ r₁ ≠ f₀ r₂ := fun r₁ r₂ heq => by
      have h1 := hf₁_w r₁; rw [heq, hf₀_w r₂] at h1; exact (by decide : (0 : ZMod 2) ≠ 1) h1
    -- Split `K` into `Mixed` and `Unmixed`:
    let Mixed := K.filter (fun x => ∃ r : Fin m, x (f₁ r) ≠ x (f₀ r))
    let Unmixed := K.filter (fun x => ∀ r : Fin m, x (f₁ r) = x (f₀ r))
    -- Involution on `Mixed`: swap the first mixed pair `(f₁ r₀, f₀ r₀)` -> cancels `∑_{Mixed} binChar w x = 0`!
    have hMixed_zero : ∑ x ∈ Mixed, binChar w x = 0 := by
      let σ : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x =>
        if h : ∃ r : Fin m, x (f₁ r) ≠ x (f₀ r) then
          let r₀ : Fin m := (Finset.univ.filter (fun r : Fin m => x (f₁ r) ≠ x (f₀ r))).min'
            (by rcases h with ⟨r, hr⟩; exact ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩⟩)
          Function.update (Function.update x (f₁ r₀) (x (f₀ r₀))) (f₀ r₀) (x (f₁ r₀))
        else x
      have hσ_props : ∀ x ∈ Mixed, σ x ∈ Mixed ∧ σ (σ x) = x ∧ binChar w (σ x) = -binChar w x := by
        intro x hx
        have hmix : ∃ r : Fin m, x (f₁ r) ≠ x (f₀ r) := (mem_filter.mp hx).2
        let Sx := Finset.univ.filter (fun r : Fin m => x (f₁ r) ≠ x (f₀ r))
        have hSx : Sx.Nonempty := by rcases hmix with ⟨r, hr⟩; exact ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩⟩
        let r₀ : Fin m := Sx.min' hSx
        have hr₀_ne : x (f₁ r₀) ≠ x (f₀ r₀) := (mem_filter.mp (Finset.min'_mem Sx hSx)).2
        have hσx : σ x = Function.update (Function.update x (f₁ r₀) (x (f₀ r₀))) (f₀ r₀) (x (f₁ r₀)) := by
          dsimp [σ]; rw [dif_pos hmix]
        have hne10 : f₁ r₀ ≠ f₀ r₀ := hf_disj r₀ r₀
        have hσ_at : (∀ i, i ≠ f₁ r₀ → i ≠ f₀ r₀ → σ x i = x i) ∧
            σ x (f₁ r₀) = x (f₀ r₀) ∧ σ x (f₀ r₀) = x (f₁ r₀) := by
          rw [hσx]
          refine ⟨fun i h1 h2 => by simp [Function.update_of_ne, h1, h2],
            by simp [Function.update_of_ne hne10], by simp⟩
        -- `σ x` has the EXACT same mixed-index set `Sx`!
        have hS_eq : Finset.univ.filter (fun r : Fin m => σ x (f₁ r) ≠ σ x (f₀ r)) = Sx := by
          ext r; simp only [Sx, mem_filter, mem_univ, true_and]
          by_cases hr : r = r₀
          · subst hr; rw [hσ_at.2.1, hσ_at.2.2]; exact ne_comm
          · rw [hσ_at.1 (f₁ r) (fun h => hr (hf₁_inj h)) (hf_disj r r₀),
              hσ_at.1 (f₀ r) (fun h => (hf_disj r₀ r) h.symm) (fun h => hr (hf₀_inj h))]
        -- `σ x` has the same Hamming weight as `x` (swapping two coordinates via `Equiv.swap`)!
        have hwt_eq : hammingWt (σ x) = hammingWt x := by
          have hcomp : σ x = x ∘ Equiv.swap (f₁ r₀) (f₀ r₀) := by
            funext i
            by_cases h1 : i = f₁ r₀
            · subst h1; simp [hσ_at.2.1]
            · by_cases h2 : i = f₀ r₀
              · subst h2; simp [hσ_at.2.2]
              · simp [hσ_at.1 i h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
          rw [hcomp]; unfold hammingWt
          refine Finset.card_bij (fun i _ => Equiv.swap (f₁ r₀) (f₀ r₀) i)
            (fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
            (fun _ _ _ _ h => (Equiv.swap _ _).injective h)
            (fun j hj => ⟨Equiv.swap (f₁ r₀) (f₀ r₀) j, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; simpa using hj, by simp⟩)
        have hσ_mem : σ x ∈ Mixed := by
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [hwt_eq]; exact (mem_filter.mp (mem_filter.mp hx).1).2⟩,
            ⟨r₀, by rw [hσ_at.2.1, hσ_at.2.2]; exact hr₀_ne.symm⟩⟩
        have hσ_inv : σ (σ x) = x := by
          have hmix' : ∃ r : Fin m, σ x (f₁ r) ≠ σ x (f₀ r) := (mem_filter.mp hσ_mem).2
          have hr₀_eq : (Finset.univ.filter (fun r : Fin m => σ x (f₁ r) ≠ σ x (f₀ r))).min'
              (by rcases hmix' with ⟨r, hr⟩; exact ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩⟩) = r₀ := by
            simp only [hS_eq]; rfl
          have hσ2 : σ (σ x) = Function.update (Function.update (σ x) (f₁ r₀) (σ x (f₀ r₀))) (f₀ r₀) (σ x (f₁ r₀)) := by
            let y := σ x
            change σ y = Function.update (Function.update y (f₁ r₀) (y (f₀ r₀))) (f₀ r₀) (y (f₁ r₀))
            dsimp only [σ]
            rw [dif_pos hmix', hr₀_eq]
          rw [hσ2]
          funext i
          by_cases h1 : i = f₁ r₀
          · subst h1; rw [Function.update_of_ne hne10, Function.update_self, hσ_at.2.2]
          · by_cases h2 : i = f₀ r₀
            · subst h2; rw [Function.update_self, hσ_at.2.1]
            · rw [Function.update_of_ne h2, Function.update_of_ne h1, hσ_at.1 i h1 h2]
        have hσ_char : binChar w (σ x) = -binChar w x := by
          -- `∑ i, w i * σ x i = (∑ i, w i * x i) + 1` (since `w (f₁ r₀) = 1`, `w (f₀ r₀) = 0`, `x (f₁ r₀) ≠ x (f₀ r₀)`)!
          have hdiff : (∑ i : Fin n, w i * σ x i) = (∑ i : Fin n, w i * x i) + 1 := by
            have hadd : (∑ i : Fin n, w i * σ x i) + (∑ i : Fin n, w i * x i) = 1 := by
              rw [← Finset.sum_add_distrib, Finset.sum_eq_single (f₁ r₀)]
              · rw [hf₁_w r₀, one_mul, one_mul, hσ_at.2.1]
                have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
                rcases hz2 (x (f₀ r₀)) with h0 | h0 <;> rcases hz2 (x (f₁ r₀)) with h1 | h1
                · exact absurd (h0.trans h1.symm) hr₀_ne.symm
                · rw [h0, h1]; decide
                · rw [h0, h1]; decide
                · exact absurd (h0.trans h1.symm) hr₀_ne.symm
              · intro i _ hi
                by_cases h2 : i = f₀ r₀
                · subst h2; simp [hf₀_w r₀]
                · rw [hσ_at.1 i hi h2]
                  exact (by decide : ∀ a : ZMod 2, a + a = 0) _
              · intro h; exact absurd (mem_univ _) h
            have hz2 : ∀ a b : ZMod 2, a + b = 1 → a = b + 1 := by decide
            exact hz2 _ _ hadd
          unfold binChar; rw [hdiff]
          have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases hz2 (∑ i : Fin n, w i * x i) with h0 | h0 <;> simp [h0, show (1 : ZMod 2) + 1 = 0 by decide]
        exact ⟨hσ_mem, hσ_inv, hσ_char⟩
      have hneg : ∑ x ∈ Mixed, binChar w x = -(∑ x ∈ Mixed, binChar w x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun x _ => σ x)
          (fun x hx => (hσ_props x hx).1)
          (fun x₁ hx₁ x₂ hx₂ heq => by
            have h1 := congrArg σ heq
            rwa [(hσ_props x₁ hx₁).2.1, (hσ_props x₂ hx₂).2.1] at h1)
          (fun y hy => ⟨σ y, (hσ_props y hy).1, (hσ_props y hy).2.1⟩)
          (fun x hx => by rw [(hσ_props x hx).2.2]; ring)
      linarith
    -- Hence `|subsetFourier K w| ≤ Unmixed.card / K.card`!
    have hUnmixed_bound : |subsetFourier K w| ≤ (Unmixed.card : ℝ) / (K.card : ℝ) := by
      have hpart : ∑ x ∈ K, binChar w x = (∑ x ∈ Mixed, binChar w x) + (∑ x ∈ Unmixed, binChar w x) := by
        have h1 := (Finset.sum_filter_add_sum_filter_not K (fun x => ∃ r : Fin m, x (f₁ r) ≠ x (f₀ r)) (fun x => binChar w x)).symm
        have hU_eq : K.filter (fun x => ¬ ∃ r : Fin m, x (f₁ r) ≠ x (f₀ r)) = Unmixed := by
          ext x; simp [Unmixed]
        rw [hU_eq] at h1; exact h1
      unfold subsetFourier
      rw [hpart, hMixed_zero, zero_add, abs_div, abs_of_pos hK_pos]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hK_pos)
      calc |∑ x ∈ Unmixed, binChar w x| ≤ ∑ x ∈ Unmixed, |binChar w x| := Finset.abs_sum_le_sum_abs _ _
        _ = (Unmixed.card : ℝ) := by simp [binChar_abs]
    -- Count `Unmixed` by weight `s ∈ {0, ..., t}`:
    have hUnmixed_s : ∀ s ≤ t,
        ((Unmixed.filter (fun x => hammingWt x = s)).card : ℝ) =
        ∑ k ∈ range (m + 1), if 2 * k ≤ s then (m.choose k : ℝ) * ((n - 2 * m).choose (s - 2 * k) : ℝ) else 0 := by
      intro s hs
      -- Partition `Unmixed_s` by `k = #{r : Fin m | x (f₁ r) = 1}`!
      let U_s := Unmixed.filter (fun x => hammingWt x = s)
      let Pairs : Finset (Fin n) := (Finset.univ.image f₁) ∪ (Finset.univ.image f₀)
      have hPairs_disj : Disjoint (Finset.univ.image f₁) (Finset.univ.image f₀) := by
        rw [Finset.disjoint_left]; intro i hi1 hi0
        rcases Finset.mem_image.mp hi1 with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hi0 with ⟨r₂, _, heq⟩
        exact hf_disj r₁ r₂ heq.symm
      have hPairs_card : Pairs.card = 2 * m := by
        dsimp [Pairs]
        rw [Finset.card_union_of_disjoint hPairs_disj, Finset.card_image_of_injective _ hf₁_inj,
          Finset.card_image_of_injective _ hf₀_inj, Finset.card_univ, Fintype.card_fin]; omega
      let Rest : Finset (Fin n) := Finset.univ \ Pairs
      have hRest_card : Rest.card = n - 2 * m := by
        simp [Rest, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin, hPairs_card]
      have hnat : U_s.card = ∑ k ∈ range (m + 1), if 2 * k ≤ s then m.choose k * (n - 2 * m).choose (s - 2 * k) else 0 := by
        -- Biject `U_s` with `Σ (k : ℕ) ∈ (range (m+1)).filter (2*k ≤ s), (univ.powersetCard k) ×ˢ (Rest.powersetCard (s - 2*k))`!
        let P (k : ℕ) := (Finset.univ : Finset (Fin m)).powersetCard k ×ˢ Rest.powersetCard (s - 2 * k)
        have hPcard : ∀ k, (P k).card = m.choose k * (n - 2 * m).choose (s - 2 * k) := fun k => by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, hRest_card]
        rw [← Finset.sum_filter]
        have hsig_card : (((range (m + 1)).filter (fun k => 2 * k ≤ s)).sigma P).card =
            ∑ k ∈ (range (m + 1)).filter (fun k => 2 * k ≤ s), m.choose k * (n - 2 * m).choose (s - 2 * k) := by
          rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun k _ => hPcard k
        rw [← hsig_card]
        refine Finset.card_bij
          (fun x _ => ⟨(Finset.univ.filter (fun r : Fin m => x (f₁ r) ≠ 0)).card,
            (Finset.univ.filter (fun r : Fin m => x (f₁ r) ≠ 0), Rest.filter (fun i => x i ≠ 0))⟩)
          ?_ ?_ ?_
        · intro x hx
          have hxU : x ∈ Unmixed := (mem_filter.mp hx).1
          have hxs : hammingWt x = s := (mem_filter.mp hx).2
          have hunmix : ∀ r : Fin m, x (f₁ r) = x (f₀ r) := (mem_filter.mp hxU).2
          let A := Finset.univ.filter (fun r : Fin m => x (f₁ r) ≠ 0)
          let B := Rest.filter (fun i => x i ≠ 0)
          -- `hammingWt x = 2 * A.card + B.card`!
          have hwt_split : hammingWt x = 2 * A.card + B.card := by
            unfold hammingWt
            have hU : Finset.univ.filter (fun i : Fin n => x i ≠ 0) =
                (A.image f₁) ∪ (A.image f₀) ∪ B := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_image, A, B, Rest, Pairs, Finset.mem_sdiff]
              constructor
              · intro hi
                by_cases h1 : ∃ r : Fin m, f₁ r = i
                · rcases h1 with ⟨r, rfl⟩; exact Or.inl (Or.inl ⟨r, hi, rfl⟩)
                · by_cases h0 : ∃ r : Fin m, f₀ r = i
                  · rcases h0 with ⟨r, rfl⟩; exact Or.inl (Or.inr ⟨r, by rwa [hunmix r], rfl⟩)
                  · exact Or.inr ⟨by tauto, hi⟩
              · rintro ((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨_, hi⟩)
                · exact hr
                · rwa [← hunmix r]
                · exact hi
            have hd1 : Disjoint (A.image f₁) (A.image f₀) :=
              Finset.disjoint_left.mpr fun i h1 h0 => by
                rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
                rcases Finset.mem_image.mp h0 with ⟨r₂, _, heq⟩
                exact hf_disj r₁ r₂ heq.symm
            have hd2 : Disjoint ((A.image f₁) ∪ (A.image f₀)) B :=
              Finset.disjoint_left.mpr fun i h12 hB => by
                have hnotP : i ∉ Pairs := (Finset.mem_sdiff.mp (mem_filter.mp hB).1).2
                rcases Finset.mem_union.mp h12 with h1 | h0
                · rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
                  exact hnotP (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, mem_univ _, rfl⟩))
                · rcases Finset.mem_image.mp h0 with ⟨r, _, rfl⟩
                  exact hnotP (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, mem_univ _, rfl⟩))
            have hcard_eq : (Finset.univ.filter (fun i : Fin n => x i ≠ 0)).card = 2 * A.card + B.card := by
              rw [hU, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
                Finset.card_image_of_injective _ hf₁_inj, Finset.card_image_of_injective _ hf₀_inj]
              omega
            convert hcard_eq
          refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
            change A.card < m + 1
            have : A.card ≤ m := (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]); omega), by
            change 2 * A.card ≤ s; omega⟩,
            Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
              Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, by change B.card = s - 2 * A.card; omega⟩⟩⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          have hunm1 : ∀ r, x₁ (f₁ r) = x₁ (f₀ r) := (mem_filter.mp (mem_filter.mp hx₁).1).2
          have hunm2 : ∀ r, x₂ (f₁ r) = x₂ (f₀ r) := (mem_filter.mp (mem_filter.mp hx₂).1).2
          have hpair : (Finset.univ.filter (fun r : Fin m => x₁ (f₁ r) ≠ 0), Rest.filter (fun i => x₁ i ≠ 0)) =
              (Finset.univ.filter (fun r : Fin m => x₂ (f₁ r) ≠ 0), Rest.filter (fun i => x₂ i ≠ 0)) :=
            eq_of_heq (Sigma.ext_iff.mp heq).2
          have hAeq := congrArg Prod.fst hpair
          have hBeq := congrArg Prod.snd hpair
          funext i
          have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          by_cases h1 : ∃ r : Fin m, f₁ r = i
          · rcases h1 with ⟨r, rfl⟩
            have hiff : x₁ (f₁ r) ≠ 0 ↔ x₂ (f₁ r) ≠ 0 := by have := Finset.ext_iff.mp hAeq r; simpa using this
            rcases hz2 (x₁ (f₁ r)) with ha | ha <;> rcases hz2 (x₂ (f₁ r)) with hb | hb <;> simp_all
          · by_cases h0 : ∃ r : Fin m, f₀ r = i
            · rcases h0 with ⟨r, rfl⟩
              rw [← hunm1 r, ← hunm2 r]
              have hiff : x₁ (f₁ r) ≠ 0 ↔ x₂ (f₁ r) ≠ 0 := by have := Finset.ext_iff.mp hAeq r; simpa using this
              rcases hz2 (x₁ (f₁ r)) with ha | ha <;> rcases hz2 (x₂ (f₁ r)) with hb | hb <;> simp_all
            · have hiR : i ∈ Rest := Finset.mem_sdiff.mpr ⟨mem_univ _, by simp [Pairs]; tauto⟩
              have hiff : x₁ i ≠ 0 ↔ x₂ i ≠ 0 := by have := Finset.ext_iff.mp hBeq i; simpa [hiR] using this
              rcases hz2 (x₁ i) with ha | ha <;> rcases hz2 (x₂ i) with hb | hb <;> simp_all
        · rintro ⟨k, ⟨A, B⟩⟩ hmem
          have hk := mem_filter.mp (Finset.mem_sigma.mp hmem).1
          have hAB := Finset.mem_product.mp (Finset.mem_sigma.mp hmem).2
          have hAcard : A.card = k := (Finset.mem_powersetCard.mp hAB.1).2
          have hBsub : B ⊆ Rest := (Finset.mem_powersetCard.mp hAB.2).1
          have hBcard : B.card = s - 2 * k := (Finset.mem_powersetCard.mp hAB.2).2
          let Supp : Finset (Fin n) := (A.image f₁) ∪ (A.image f₀) ∪ B
          let x : Fin n → ZMod 2 := fun i => if i ∈ Supp then 1 else 0
          have hx_at : (∀ r : Fin m, x (f₁ r) ≠ 0 ↔ r ∈ A) ∧ (∀ r : Fin m, x (f₀ r) ≠ 0 ↔ r ∈ A) ∧
              (∀ i ∈ Rest, x i ≠ 0 ↔ i ∈ B) := by
            refine ⟨fun r => ?_, fun r => ?_, fun i hi => ?_⟩
            · dsimp [x, Supp]; simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not]
              simp only [mem_union, mem_image]
              constructor
              · rintro ((⟨r', hr', heq⟩ | ⟨r', _, heq⟩) | hB)
                · rwa [hf₁_inj heq] at hr'
                · exact absurd heq.symm (hf_disj r r')
                · exact absurd (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, mem_univ _, rfl⟩))
                    (Finset.mem_sdiff.mp (hBsub hB)).2
              · intro hr; exact Or.inl (Or.inl ⟨r, hr, rfl⟩)
            · dsimp [x, Supp]; simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not]
              simp only [mem_union, mem_image]
              constructor
              · rintro ((⟨r', _, heq⟩ | ⟨r', hr', heq⟩) | hB)
                · exact absurd heq (hf_disj r' r)
                · rwa [hf₀_inj heq] at hr'
                · exact absurd (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, mem_univ _, rfl⟩))
                    (Finset.mem_sdiff.mp (hBsub hB)).2
              · intro hr; exact Or.inl (Or.inr ⟨r, hr, rfl⟩)
            · dsimp [x, Supp]; simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not]
              simp only [mem_union, mem_image]
              have hnotP : i ∉ Pairs := (Finset.mem_sdiff.mp hi).2
              constructor
              · rintro ((⟨r, _, rfl⟩ | ⟨r, _, rfl⟩) | hB)
                · exact absurd (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, mem_univ _, rfl⟩)) hnotP
                · exact absurd (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, mem_univ _, rfl⟩)) hnotP
                · exact hB
              · intro hB; exact Or.inr hB
          have hwt_x : hammingWt x = s := by
            have h1 : Finset.univ.filter (fun i : Fin n => x i ≠ 0) = Supp := by ext i; simp [x]
            have hd1 : Disjoint (A.image f₁) (A.image f₀) :=
              Finset.disjoint_left.mpr fun i h1 h0 => by
                rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
                rcases Finset.mem_image.mp h0 with ⟨r₂, _, heq⟩
                exact hf_disj r₁ r₂ heq.symm
            have hd2 : Disjoint ((A.image f₁) ∪ (A.image f₀)) B :=
              Finset.disjoint_left.mpr fun i h12 hB => by
                have hnotP : i ∉ Pairs := (Finset.mem_sdiff.mp (hBsub hB)).2
                rcases Finset.mem_union.mp h12 with h1 | h0
                · rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩
                  exact hnotP (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, mem_univ _, rfl⟩))
                · rcases Finset.mem_image.mp h0 with ⟨r, _, rfl⟩
                  exact hnotP (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, mem_univ _, rfl⟩))
            have hcard_eq : (Finset.univ.filter (fun i : Fin n => x i ≠ 0)).card = s := by
              rw [h1]; dsimp [Supp]
              rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
                Finset.card_image_of_injective _ hf₁_inj, Finset.card_image_of_injective _ hf₀_inj, hAcard, hBcard]
              have h2k : 2 * k ≤ s := by simpa using hk.2
              omega
            unfold hammingWt; convert hcard_eq
          have hx_unm : ∀ r : Fin m, x (f₁ r) = x (f₀ r) := fun r => by
            have h1 := hx_at.1 r; have h2 := hx_at.2.1 r
            have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
            rcases hz2 (x (f₁ r)) with ha | ha <;> rcases hz2 (x (f₀ r)) with hb | hb <;> simp_all
          refine ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, hx_unm⟩, hwt_x⟩, ?_⟩
          have hAf : Finset.univ.filter (fun r : Fin m => x (f₁ r) ≠ 0) = A := by ext r; simp [hx_at.1 r]
          have hBf : Rest.filter (fun i => x i ≠ 0) = B := by
            ext i; simp only [mem_filter]
            exact ⟨fun ⟨hi, hne⟩ => (hx_at.2.2 i hi).mp hne, fun hB => ⟨hBsub hB, (hx_at.2.2 i (hBsub hB)).mpr hB⟩⟩
          simp only [hAf, hBf, hAcard]
      exact_mod_cast hnat
    -- Split `Unmixed.card / K.card` into `s < t / 2` (tail `p ≤ 2 * (2t/n)^5 ≤ 10^{-9} * t/n` and `≤ (1/2) exp(-t)`)
    -- and `t / 2 ≤ s ≤ t` (where `unmixed_hypergeom_ratio` gives `≤ exp(-(1/1280) m t / n)`)!
    have hUnmixed_part : (Unmixed.card : ℝ) = ∑ s ∈ range (t + 1), ((Unmixed.filter (fun x => hammingWt x = s)).card : ℝ) := by
      have hbi : Unmixed = (range (t + 1)).biUnion (fun s => Unmixed.filter (fun x => hammingWt x = s)) := by
        ext x; simp only [Unmixed, K, hammingBall, mem_filter, mem_univ, true_and, mem_biUnion, mem_range, Nat.lt_succ_iff]
        exact ⟨fun ⟨h1, h2⟩ => ⟨hammingWt x, h1, ⟨h1, h2⟩, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      have hnat : Unmixed.card = ∑ s ∈ range (t + 1), (Unmixed.filter (fun x => hammingWt x = s)).card := by
        conv_lhs => rw [hbi]
        rw [Finset.card_biUnion]
        intro s₁ _ s₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, mem_filter]
        intro x h1 h2; exact hne (h1.2.symm.trans h2.2)
      exact_mod_cast hnat
    -- Lower-weight tail `p := (∑_{s < t/2} C(n, s)) / |K|`:
    let p : ℝ := (∑ s ∈ range ((t + 1) / 2), (n.choose s : ℝ)) / (K.card : ℝ)
    have hp_nn : 0 ≤ p := by dsimp [p]; positivity
    have hp_le1 : p ≤ 1 := by
      dsimp [p]; rw [div_le_one hK_pos]
      have hsub : range ((t + 1) / 2) ⊆ range (t + 1) := Finset.range_mono (by omega)
      have hnat : ∑ s ∈ range ((t + 1) / 2), n.choose s ≤ K.card := by
        rw [hK_part]; exact Finset.sum_le_sum_of_subset hsub
      exact_mod_cast hnat
    -- For every `s < t`, `C(n, s) / C(n, t) ≤ (2 t / n)^{t - s}` (since `C(n, r) / C(n, r + 1) = (r + 1)/(n - r) ≤ 2 t / n`)!
    have hch_tail : ∀ s ≤ t, (n.choose s : ℝ) ≤ (2 * (t : ℝ) / (n : ℝ)) ^ (t - s) * (n.choose t : ℝ) := by
      intro s hs
      have hstep : ∀ r < t, (n.choose r : ℝ) ≤ (2 * (t : ℝ) / (n : ℝ)) * (n.choose (r + 1) : ℝ) := by
        intro r hr
        have hch : ((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ) = ((n - r : ℕ) : ℝ) * (n.choose r : ℝ) := by
          exact_mod_cast (by linarith [Nat.choose_succ_right_eq n r] : (r + 1) * n.choose (r + 1) = (n - r) * n.choose r)
        have hnr_ge : (n : ℝ) / 2 ≤ ((n - r : ℕ) : ℝ) := by
          have : n ≤ 2 * (n - r) := by omega
          exact_mod_cast (by linarith [show (n : ℝ) ≤ 2 * ((n - r : ℕ) : ℝ) by exact_mod_cast this] : _)
        have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
        have h1 : (n : ℝ) / 2 * (n.choose r : ℝ) ≤ (t : ℝ) * (n.choose (r + 1) : ℝ) := by
          calc (n : ℝ) / 2 * (n.choose r : ℝ) ≤ ((n - r : ℕ) : ℝ) * (n.choose r : ℝ) :=
                mul_le_mul_of_nonneg_right hnr_ge (Nat.cast_nonneg _)
            _ = ((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ) := hch.symm
            _ ≤ (t : ℝ) * (n.choose (r + 1) : ℝ) := mul_le_mul_of_nonneg_right hr1_le (Nat.cast_nonneg _)
        rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]; linarith
      have hind : ∀ d ≤ t, (n.choose (t - d) : ℝ) ≤ (2 * (t : ℝ) / (n : ℝ)) ^ d * (n.choose t : ℝ) := fun d => by
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have h1 := hstep (t - (d + 1)) (by omega)
          rw [show t - (d + 1) + 1 = t - d by omega] at h1
          have h2 := ih (by omega)
          calc (n.choose (t - (d + 1)) : ℝ) ≤ (2 * (t : ℝ) / (n : ℝ)) * (n.choose (t - d) : ℝ) := h1
            _ ≤ (2 * (t : ℝ) / (n : ℝ)) * ((2 * (t : ℝ) / (n : ℝ)) ^ d * (n.choose t : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = (2 * (t : ℝ) / (n : ℝ)) ^ (d + 1) * (n.choose t : ℝ) := by rw [pow_succ']; ring
      have h := hind (t - s) (by omega)
      rwa [Nat.sub_sub_self hs] at h
    have hp_bound : p ≤ 2 * (2 * (t : ℝ) / (n : ℝ)) ^ (t - (t + 1) / 2) := by
      have hK_ge : (n.choose t : ℝ) ≤ (K.card : ℝ) := by
        have h1 : n.choose t ≤ K.card := by
          rw [hK_part]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self t))
        exact_mod_cast h1
      have hρ_le : 2 * (t : ℝ) / (n : ℝ) ≤ 1 / 128 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        have ht_r : (256 : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht_small
        linarith
      have hsum : ∑ s ∈ range ((t + 1) / 2), (n.choose s : ℝ) ≤ 2 * (2 * (t : ℝ) / (n : ℝ)) ^ (t - (t + 1) / 2) * (n.choose t : ℝ) := by
        calc ∑ s ∈ range ((t + 1) / 2), (n.choose s : ℝ)
            ≤ ∑ s ∈ range ((t + 1) / 2), (2 * (t : ℝ) / (n : ℝ)) ^ (t - s) * (n.choose t : ℝ) :=
              Finset.sum_le_sum fun s hs => hch_tail s (by have := mem_range.mp hs; omega)
          _ = (∑ s ∈ range ((t + 1) / 2), (2 * (t : ℝ) / (n : ℝ)) ^ (t - s)) * (n.choose t : ℝ) := (Finset.sum_mul _ _ _).symm
          _ ≤ (2 * (2 * (t : ℝ) / (n : ℝ)) ^ (t - (t + 1) / 2)) * (n.choose t : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
              have hrew : ∑ s ∈ range ((t + 1) / 2), (2 * (t : ℝ) / (n : ℝ)) ^ (t - s) =
                  (2 * (t : ℝ) / (n : ℝ)) ^ (t - (t + 1) / 2 + 1) * ∑ d ∈ range ((t + 1) / 2), (2 * (t : ℝ) / (n : ℝ)) ^ d := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun s _ => (t + 1) / 2 - 1 - s)
                  (fun s hs => mem_range.mpr (by have := mem_range.mp hs; omega))
                  (fun s₁ hs₁ s₂ hs₂ h => by have := mem_range.mp hs₁; have := mem_range.mp hs₂; omega)
                  (fun d hd => ⟨(t + 1) / 2 - 1 - d, mem_range.mpr (by have := mem_range.mp hd; omega), by have := mem_range.mp hd; omega⟩)
                  (fun s hs => by
                    have := mem_range.mp hs
                    rw [← pow_add, show t - (t + 1) / 2 + 1 + ((t + 1) / 2 - 1 - s) = t - s by omega])
              rw [hrew]
              have hgeom : ∑ d ∈ range ((t + 1) / 2), (2 * (t : ℝ) / (n : ℝ)) ^ d ≤ 2 := by
                calc ∑ d ∈ range ((t + 1) / 2), (2 * (t : ℝ) / (n : ℝ)) ^ d
                    ≤ ∑ d ∈ range ((t + 1) / 2), (1 / 2 : ℝ) ^ d :=
                      Finset.sum_le_sum fun d _ => pow_le_pow_left₀ (by positivity) (by linarith) d
                  _ ≤ 2 := by
                      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
                      have hnn : 0 ≤ (1 / 2 : ℝ) ^ ((t + 1) / 2) := by positivity
                      have heq2 : ((1 / 2 : ℝ) ^ ((t + 1) / 2) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ ((t + 1) / 2)) := by ring
                      linarith
              have hpow_le : (2 * (t : ℝ) / (n : ℝ)) ^ (t - (t + 1) / 2 + 1) ≤ (2 * (t : ℝ) / (n : ℝ)) ^ (t - (t + 1) / 2) :=
                pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
              calc (2 * (t : ℝ) / (n : ℝ)) ^ (t - (t + 1) / 2 + 1) * ∑ d ∈ range ((t + 1) / 2), (2 * (t : ℝ) / (n : ℝ)) ^ d
                  ≤ (2 * (t : ℝ) / (n : ℝ)) ^ (t - (t + 1) / 2) * 2 :=
                    mul_le_mul hpow_le hgeom (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
                _ = 2 * (2 * (t : ℝ) / (n : ℝ)) ^ (t - (t + 1) / 2) := mul_comm _ 2
      dsimp [p]
      rw [div_le_iff₀ hK_pos]
      exact hsum.trans (mul_le_mul_of_nonneg_left hK_ge (by positivity))
    -- Now bound `Unmixed.card / K.card ≤ p + (1 - p) * exp(-(1/1280) * m * t / n)`!
    set x : ℝ := (1 / 1280 : ℝ) * (m : ℝ) * (t : ℝ) / (n : ℝ)
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hUnm_comb : (Unmixed.card : ℝ) / (K.card : ℝ) ≤ p + (1 - p) * Real.exp (-x) := by
      rw [hUnmixed_part]
      have hsplit : ∑ s ∈ range (t + 1), ((Unmixed.filter (fun x => hammingWt x = s)).card : ℝ) =
          (∑ s ∈ range ((t + 1) / 2), ((Unmixed.filter (fun x => hammingWt x = s)).card : ℝ)) +
          (∑ s ∈ (range (t + 1)).filter (fun s => (t + 1) / 2 ≤ s), ((Unmixed.filter (fun x => hammingWt x = s)).card : ℝ)) := by
        have h1 := (Finset.sum_filter_add_sum_filter_not (range (t + 1)) (fun s => s < (t + 1) / 2)
          (fun s => ((Unmixed.filter (fun x => hammingWt x = s)).card : ℝ))).symm
        have hlt_eq : (range (t + 1)).filter (fun s => s < (t + 1) / 2) = range ((t + 1) / 2) := by
          ext s; simp only [mem_filter, mem_range]; omega
        have hge_eq : (range (t + 1)).filter (fun s => ¬ s < (t + 1) / 2) = (range (t + 1)).filter (fun s => (t + 1) / 2 ≤ s) := by
          ext s; simp only [mem_filter, not_lt]
        rwa [hlt_eq, hge_eq] at h1
      rw [hsplit, add_div]
      have h1 : (∑ s ∈ range ((t + 1) / 2), ((Unmixed.filter (fun x => hammingWt x = s)).card : ℝ)) / (K.card : ℝ) ≤ p := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => ?_) (le_of_lt hK_pos)
        rw [← hWt_card s]
        exact_mod_cast Finset.card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
      have h2 : (∑ s ∈ (range (t + 1)).filter (fun s => (t + 1) / 2 ≤ s), ((Unmixed.filter (fun x => hammingWt x = s)).card : ℝ)) /
          (K.card : ℝ) ≤ (1 - p) * Real.exp (-x) := by
        have hterm : ∀ s ∈ (range (t + 1)).filter (fun s => (t + 1) / 2 ≤ s),
            ((Unmixed.filter (fun x => hammingWt x = s)).card : ℝ) ≤ Real.exp (-x) * (n.choose s : ℝ) := by
          intro s hs
          have hs_le : s ≤ t := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hs).1)
          have hs_ge : (t + 1) / 2 ≤ s := (mem_filter.mp hs).2
          rw [hUnmixed_s s hs_le]
          have hrat := unmixed_hypergeom_ratio (n := n) (s := s) (m := m) hm1 h2m (by omega) (by omega)
          have hns_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : s ≤ n)
          rw [div_le_iff₀ hns_pos] at hrat
          refine hrat.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (le_of_lt hns_pos))
          have hs_r : (t : ℝ) / 2 ≤ (s : ℝ) := by
            have h2s : t ≤ 2 * s := by omega
            have h2sr : (t : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast h2s
            linarith
          dsimp [x]
          rw [show -(1 / 640 : ℝ) * (m : ℝ) * (s : ℝ) / (n : ℝ) = -((1 / 640 : ℝ) * (m : ℝ) / (n : ℝ)) * (s : ℝ) by ring,
            show -((1 / 1280 : ℝ) * (m : ℝ) * (t : ℝ) / (n : ℝ)) = -((1 / 640 : ℝ) * (m : ℝ) / (n : ℝ)) * ((t : ℝ) / 2) by ring]
          have hm_nn : 0 ≤ (1 / 640 : ℝ) * (m : ℝ) / (n : ℝ) := by positivity
          nlinarith
        have hK_ge_sum : (∑ s ∈ (range (t + 1)).filter (fun s => (t + 1) / 2 ≤ s), (n.choose s : ℝ)) / (K.card : ℝ) = 1 - p := by
          have hK_r : (K.card : ℝ) = (∑ s ∈ range ((t + 1) / 2), (n.choose s : ℝ)) +
              (∑ s ∈ (range (t + 1)).filter (fun s => (t + 1) / 2 ≤ s), (n.choose s : ℝ)) := by
            have h1 : (K.card : ℝ) = ∑ s ∈ range (t + 1), (n.choose s : ℝ) := by exact_mod_cast hK_part
            rw [h1]
            have h2 := (Finset.sum_filter_add_sum_filter_not (range (t + 1)) (fun s => s < (t + 1) / 2) (fun s => (n.choose s : ℝ))).symm
            have hlt_eq : (range (t + 1)).filter (fun s => s < (t + 1) / 2) = range ((t + 1) / 2) := by ext s; simp [mem_range]; omega
            have hge_eq : (range (t + 1)).filter (fun s => ¬ s < (t + 1) / 2) = (range (t + 1)).filter (fun s => (t + 1) / 2 ≤ s) := by
              ext s; simp [not_lt]
            rwa [hlt_eq, hge_eq] at h2
          dsimp [p]; field_simp [ne_of_gt hK_pos]; linarith
        calc (∑ s ∈ (range (t + 1)).filter (fun s => (t + 1) / 2 ≤ s), ((Unmixed.filter (fun x => hammingWt x = s)).card : ℝ)) / (K.card : ℝ)
            ≤ (∑ s ∈ (range (t + 1)).filter (fun s => (t + 1) / 2 ≤ s), Real.exp (-x) * (n.choose s : ℝ)) / (K.card : ℝ) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) (le_of_lt hK_pos)
          _ = Real.exp (-x) * ((∑ s ∈ (range (t + 1)).filter (fun s => (t + 1) / 2 ≤ s), (n.choose s : ℝ)) / (K.card : ℝ)) := by
              rw [← Finset.mul_sum, mul_div_assoc]
          _ = (1 - p) * Real.exp (-x) := by rw [hK_ge_sum, mul_comm]
      linarith
    -- Finally, bound `p + (1 - p) * exp(-x) ≤ exp(-x / 4) ≤ exp(-(1/10240) * t * min(h, n+1-h) / n)`!
    have hp_tiny_x : p ≤ x / 8 := by
      have hρ_le : 2 * (t : ℝ) / (n : ℝ) ≤ 1 / 128 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        have ht_r : (256 : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht_small
        linarith
      have h5 : 5 ≤ t - (t + 1) / 2 := by omega
      have hpow : (2 * (t : ℝ) / (n : ℝ)) ^ (t - (t + 1) / 2) ≤ (2 * (t : ℝ) / (n : ℝ)) * (1 / 128 : ℝ) ^ 4 := by
        have h1 : (2 * (t : ℝ) / (n : ℝ)) ^ (t - (t + 1) / 2) ≤ (2 * (t : ℝ) / (n : ℝ)) ^ 5 :=
          pow_le_pow_of_le_one (by positivity) (by linarith) h5
        have h2 : (2 * (t : ℝ) / (n : ℝ)) ^ 5 = (2 * (t : ℝ) / (n : ℝ)) * (2 * (t : ℝ) / (n : ℝ)) ^ 4 := by ring
        have h3 : (2 * (t : ℝ) / (n : ℝ)) ^ 4 ≤ (1 / 128 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hρ_le 4
        nlinarith [show 0 ≤ 2 * (t : ℝ) / (n : ℝ) by positivity]
      have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have ht_nn : 0 ≤ (t : ℝ) / (n : ℝ) := by positivity
      dsimp [x]
      have hstep : 2 * (2 * (t : ℝ) / (n : ℝ)) ^ (t - (t + 1) / 2) ≤ 4 * (1 / 128 : ℝ) ^ 4 * ((t : ℝ) / (n : ℝ)) := by
        have : 2 * ((2 * (t : ℝ) / (n : ℝ)) * (1 / 128 : ℝ) ^ 4) = 4 * (1 / 128 : ℝ) ^ 4 * ((t : ℝ) / (n : ℝ)) := by ring
        linarith
      have hmx : (t : ℝ) / (n : ℝ) ≤ (m : ℝ) * (t : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff_of_pos_right hn_pos]; nlinarith
      have hx8 : (1 / 1280 : ℝ) * (m : ℝ) * (t : ℝ) / (n : ℝ) / 8 = (1 / 10240 : ℝ) * ((m : ℝ) * (t : ℝ) / (n : ℝ)) := by ring
      have hc4 : (4 : ℝ) * (1 / 128 : ℝ) ^ 4 ≤ 1 / 10240 := by norm_num
      have hmn_nn : 0 ≤ (m : ℝ) * (t : ℝ) / (n : ℝ) := by positivity
      linarith [hp_bound, hstep, mul_le_mul_of_nonneg_right hc4 hmn_nn,
        mul_le_mul_of_nonneg_left hmx (show (0 : ℝ) ≤ 4 * (1 / 128 : ℝ) ^ 4 by positivity)]
    have hp_tiny_exp : p ≤ (1 / 2) * Real.exp (-x) := by
      have hρ_le : 2 * (t : ℝ) / (n : ℝ) ≤ 1 / 128 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        have ht_r : (256 : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht_small
        linarith
      have h128 : (1 / 128 : ℝ) ≤ Real.exp (-2) := by
        have h1 : Real.exp 2 < 8 := by
          have h := Real.exp_one_lt_d9
          have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h2]; nlinarith [Real.exp_pos 1]
        rw [Real.exp_neg]
        have h2 : (8 : ℝ)⁻¹ ≤ (Real.exp 2)⁻¹ := inv_anti₀ (Real.exp_pos 2) (le_of_lt h1)
        linarith
      have hpow : (2 * (t : ℝ) / (n : ℝ)) ^ (t - (t + 1) / 2) ≤ Real.exp (-(t : ℝ) + 1) := by
        calc (2 * (t : ℝ) / (n : ℝ)) ^ (t - (t + 1) / 2)
            ≤ (1 / 128 : ℝ) ^ (t - (t + 1) / 2) := pow_le_pow_left₀ (by positivity) hρ_le _
          _ ≤ (Real.exp (-2)) ^ (t - (t + 1) / 2) := pow_le_pow_left₀ (by norm_num) h128 _
          _ = Real.exp (-2 * ((t - (t + 1) / 2 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(t : ℝ) + 1) := by
              apply Real.exp_le_exp.mpr
              have h2t : t ≤ 2 * (t - (t + 1) / 2) + 1 := by omega
              have h2tr : (t : ℝ) ≤ 2 * ((t - (t + 1) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2t
              linarith
      have hx_le_t : x ≤ (t : ℝ) / 2 := by
        have h2mn : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2m
        dsimp [x]; rw [div_le_div_iff₀ hn_pos (by norm_num)]; nlinarith
      have hexp5 : 4 * Real.exp (-(t : ℝ) / 2 + 1) ≤ 1 := by
        have ht10r : (10 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht10
        have h1 : Real.exp (-(t : ℝ) / 2 + 1) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
        have h2 : (4 : ℝ) ≤ Real.exp 4 := by
          have := Real.add_one_le_exp (4 : ℝ); linarith
        have h3 : Real.exp (-4) ≤ 1 / 4 := by
          rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2
        linarith
      calc p ≤ 2 * Real.exp (-(t : ℝ) + 1) := hp_bound.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
        _ = (2 * Real.exp (-(t : ℝ) / 2 + 1)) * Real.exp (-(t : ℝ) / 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (1 / 2) * Real.exp (-x) :=
            mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith)) (le_of_lt (Real.exp_pos _)) (by norm_num)
    have hcomb_exp : p + (1 - p) * Real.exp (-x) ≤ Real.exp (-x / 4) := by
      by_cases hx1 : x ≤ 1
      · have hexp_x : Real.exp (-x) ≤ 1 - x / 2 := by
          have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
          have h2 : Real.exp (-x) ≤ (1 + x)⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ (by linarith) h1
          have h3 : (1 + x)⁻¹ ≤ 1 - x / 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
          linarith
        have h1 : p + (1 - p) * Real.exp (-x) ≤ p + (1 - p) * (1 - x / 2) := by
          linarith [mul_le_mul_of_nonneg_left hexp_x (show 0 ≤ 1 - p by linarith)]
        have h2 : p + (1 - p) * (1 - x / 2) ≤ 1 - x / 4 := by
          have hp12 : p ≤ 1 / 2 := by linarith
          nlinarith
        have h3 : 1 - x / 4 ≤ Real.exp (-x / 4) := by have := Real.add_one_le_exp (-x / 4); linarith
        linarith
      · push_neg at hx1
        have h1 : p + (1 - p) * Real.exp (-x) ≤ (3 / 2) * Real.exp (-x) := by
          have : (1 - p) * Real.exp (-x) ≤ Real.exp (-x) := mul_le_of_le_one_left (le_of_lt (Real.exp_pos _)) (by linarith)
          linarith
        have h32 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
          have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
        calc p + (1 - p) * Real.exp (-x) ≤ (3 / 2) * Real.exp (-x) := h1
          _ ≤ Real.exp (1 / 2) * Real.exp (-x) := mul_le_mul_of_nonneg_right h32 (le_of_lt (Real.exp_pos _))
          _ = Real.exp (1 / 2 - x) := by rw [← Real.exp_add, sub_eq_add_neg]
          _ ≤ Real.exp (-x / 4) := Real.exp_le_exp.mpr (by linarith)
    refine hUnmixed_bound.trans (hUnm_comb.trans (hcomb_exp.trans (Real.exp_le_exp.mpr ?_)))
    dsimp [x]
    have hmin_r : ((min h (n + 1 - h) : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hmin_le
    have ht_nn : 0 ≤ (t : ℝ) / (n : ℝ) := by positivity
    rw [show -((1 / 1280 : ℝ) * (m : ℝ) * (t : ℝ) / (n : ℝ)) / 4 = -((1 / 5120 : ℝ) * (m : ℝ)) * ((t : ℝ) / (n : ℝ)) by ring,
      show -(1 / 10240 : ℝ) * (t : ℝ) * ((min h (n + 1 - h) : ℕ) : ℝ) / (n : ℝ) =
        -((1 / 10240 : ℝ) * ((min h (n + 1 - h) : ℕ) : ℝ)) * ((t : ℝ) / (n : ℝ)) by ring]
    nlinarith

/-- **Lemma 4(b) & 4(c), Fourier–Krawtchouk bound for general `j ≥ 1`:**
For `10 ≤ t`, `256 * t ≤ n`, and any `j ≥ 1`, with `b = 1 / 10240`:
`|P_j / a - 1| ≤ (1 + exp(-b t (j + 1) / n))^{n + 1} - 1`
and `|P_j^± / (2 a) - 1| ≤ (1 + exp(-b t (j + 1) / n))^{n + 1} - 1`. -/
theorem binReturnProb_fourier_sublinear {n t : ℕ} (ht10 : 10 ≤ t) (ht_small : 256 * t ≤ n) (j : ℕ) :
    let a : ℝ := ((hammingBall (ZMod 2) n t).card : ℝ) / (2 : ℝ) ^ n
    let b : ℝ := 1 / 10240
    |binReturnProb n t j / a - 1| ≤ (1 + Real.exp (-b * (t : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ))) ^ (n + 1) - 1 ∧
    |binBalancedReturnProb n t j / (2 * a) - 1| ≤ (1 + Real.exp (-b * (t : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ))) ^ (n + 1) - 1 := by
  intro a b
  let K := hammingBall (ZMod 2) n t
  have hK_ne : K.Nonempty := Finset.card_pos.mp (card_hammingBall_pos n t)
  have ha_pos : 0 < a := by dsimp [a]; have : 0 < K.card := card_hammingBall_pos n t; positivity
  set x : ℝ := Real.exp (-b * (t : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ))
  have hx_pos : 0 < x := Real.exp_pos _
  -- Common sum bound: `∑_{w ≠ 0} |Û_K(w)|^{j + 1} ≤ (1 + x)^{n + 1} - 1`!
  have hsum_nz : ∑ w ∈ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0, |subsetFourier K w| ^ (j + 1) ≤
      (1 + x) ^ (n + 1) - 1 := by
    have hterm : ∀ w ∈ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0,
        |subsetFourier K w| ^ (j + 1) ≤ x ^ (min (hammingWt w) (n + 1 - hammingWt w)) := by
      intro w hw
      have hw0 : w ≠ 0 := Finset.ne_of_mem_erase hw
      have hdec := subsetFourier_hammingBall_decay ht10 ht_small w hw0
      calc |subsetFourier K w| ^ (j + 1)
          ≤ (Real.exp (-b * (t : ℝ) * ((min (hammingWt w) (n + 1 - hammingWt w) : ℕ) : ℝ) / (n : ℝ))) ^ (j + 1) :=
            pow_le_pow_left₀ (abs_nonneg _) hdec (j + 1)
        _ = x ^ (min (hammingWt w) (n + 1 - hammingWt w)) := by
            dsimp [x]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
    -- Group `univ.erase 0` by `h = hammingWt w ∈ {1, ..., n}`!
    have hWt_card : ∀ s : ℕ, (Finset.univ.filter (fun w : Fin n → ZMod 2 => hammingWt w = s)).card = n.choose s := by
      intro s
      have hpc : ((Finset.univ : Finset (Fin n)).powersetCard s).card = n.choose s := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [← hpc]
      refine Finset.card_bij (fun w _ => Finset.univ.filter (fun i : Fin n => w i ≠ 0)) ?_ ?_ ?_
      · intro w hw; refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        have : (Finset.univ.filter (fun i : Fin n => w i ≠ 0)).card = hammingWt w := by unfold hammingWt; congr 1; ext i; simp
        rw [this]; exact (mem_filter.mp hw).2
      · intro w₁ _ w₂ _ heq; funext i
        have hi : w₁ i ≠ 0 ↔ w₂ i ≠ 0 := by have := Finset.ext_iff.mp heq i; simpa using this
        have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        rcases hz2 (w₁ i) with h1 | h1 <;> rcases hz2 (w₂ i) with h2 | h2 <;> simp_all
      · intro S hS
        have hwtS : hammingWt (fun i : Fin n => if i ∈ S then (1 : ZMod 2) else 0) = S.card := by
          unfold hammingWt
          have : Finset.univ.filter (fun i : Fin n => (if i ∈ S then (1 : ZMod 2) else 0) ≠ 0) = S := by ext i; simp
          convert congrArg Finset.card this
        refine ⟨fun i => if i ∈ S then 1 else 0, mem_filter.mpr ⟨mem_univ _, by rw [hwtS, (Finset.mem_powersetCard.mp hS).2]⟩,
          by ext i; simp⟩
    have hpart : ∑ w ∈ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0, x ^ (min (hammingWt w) (n + 1 - hammingWt w)) =
        ∑ h ∈ Finset.Icc 1 n, (n.choose h : ℝ) * x ^ (min h (n + 1 - h)) := by
      have hbi : (Finset.univ : Finset (Fin n → ZMod 2)).erase 0 =
          (Finset.Icc 1 n).biUnion (fun h => Finset.univ.filter (fun w : Fin n → ZMod 2 => hammingWt w = h)) := by
        ext w; simp only [Finset.mem_erase, mem_univ, and_true, mem_biUnion, Finset.mem_Icc, mem_filter]
        constructor
        · intro hw0
          have h1 : 1 ≤ hammingWt w := by
            by_contra h0; push_neg at h0
            apply hw0; funext i; by_contra hi
            have hmem : i ∈ Finset.univ.filter (fun j : Fin n => w j ≠ 0) := mem_filter.mpr ⟨mem_univ _, hi⟩
            have : 0 < hammingWt w := Finset.card_pos.mpr ⟨i, by convert hmem⟩; omega
          have h2 : hammingWt w ≤ n := (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
          exact ⟨hammingWt w, ⟨h1, h2⟩, trivial, rfl⟩
        · rintro ⟨h, ⟨h1, _⟩, _, heq⟩ hw0
          rw [hw0, hammingWt_zero] at heq; omega
      rw [hbi, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_congr rfl (fun w hw => by rw [(mem_filter.mp hw).2]),
          Finset.sum_const, hWt_card h, nsmul_eq_mul]
      · intro h₁ _ h₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
        intro w h1 h2; exact hne (h1.symm.trans h2)
    -- Pair `h ≤ (n + 1) / 2` with `h > (n + 1) / 2` via Pascal's identity `C(n, k) + C(n, k - 1) = C(n + 1, k)`!
    have hpascal : ∑ h ∈ Finset.Icc 1 n, (n.choose h : ℝ) * x ^ (min h (n + 1 - h)) ≤
        ∑ k ∈ Finset.Icc 1 (n + 1), ((n + 1).choose k : ℝ) * x ^ k := by
      let L := (Finset.Icc 1 n).filter (fun h => h ≤ (n + 1) / 2)
      let R := (Finset.Icc 1 n).filter (fun h => (n + 1) / 2 < h)
      have hsplit : ∑ h ∈ Finset.Icc 1 n, (n.choose h : ℝ) * x ^ (min h (n + 1 - h)) =
          (∑ h ∈ L, (n.choose h : ℝ) * x ^ h) + (∑ k ∈ R.image (fun h => n + 1 - h), (n.choose (k - 1) : ℝ) * x ^ k) := by
        have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun h => h ≤ (n + 1) / 2)
          (fun h => (n.choose h : ℝ) * x ^ (min h (n + 1 - h)))).symm
        have hR_eq : (Finset.Icc 1 n).filter (fun h => ¬ h ≤ (n + 1) / 2) = R := by ext h; simp [R]
        rw [hR_eq] at h1
        rw [h1]
        congr 1
        · refine Finset.sum_congr rfl fun h hh => by
            have : h ≤ (n + 1) / 2 := (mem_filter.mp hh).2
            rw [Nat.min_eq_left (by omega)]
        · rw [Finset.sum_image (fun h₁ hh₁ h₂ hh₂ heq => by
            have := (Finset.mem_Icc.mp (mem_filter.mp hh₁).1).2
            have := (Finset.mem_Icc.mp (mem_filter.mp hh₂).1).2; omega)]
          refine Finset.sum_congr rfl fun h hh => ?_
          have h1 := Finset.mem_Icc.mp (mem_filter.mp hh).1
          have h2 := (mem_filter.mp hh).2
          rw [Nat.min_eq_right (by omega), show n + 1 - h - 1 = n - h by omega, Nat.choose_symm h1.2]
      rw [hsplit]
      have hLsub : L ⊆ Finset.Icc 1 (n + 1) := fun h hh => by
        have := Finset.mem_Icc.mp (mem_filter.mp hh).1; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
      have hRsub : R.image (fun h => n + 1 - h) ⊆ Finset.Icc 1 (n + 1) := fun k hk => by
        rcases Finset.mem_image.mp hk with ⟨h, hh, rfl⟩
        have := Finset.mem_Icc.mp (mem_filter.mp hh).1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsum1 : ∑ h ∈ L, (n.choose h : ℝ) * x ^ h ≤ ∑ k ∈ Finset.Icc 1 (n + 1), (n.choose k : ℝ) * x ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hLsub fun _ _ _ => by positivity
      have hsum2 : ∑ k ∈ R.image (fun h => n + 1 - h), (n.choose (k - 1) : ℝ) * x ^ k ≤
          ∑ k ∈ Finset.Icc 1 (n + 1), (n.choose (k - 1) : ℝ) * x ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hRsub fun _ _ _ => by positivity
      calc (∑ h ∈ L, (n.choose h : ℝ) * x ^ h) + (∑ k ∈ R.image (fun h => n + 1 - h), (n.choose (k - 1) : ℝ) * x ^ k)
          ≤ (∑ k ∈ Finset.Icc 1 (n + 1), (n.choose k : ℝ) * x ^ k) +
            (∑ k ∈ Finset.Icc 1 (n + 1), (n.choose (k - 1) : ℝ) * x ^ k) := add_le_add hsum1 hsum2
        _ = ∑ k ∈ Finset.Icc 1 (n + 1), ((n + 1).choose k : ℝ) * x ^ k := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hch : ((n + 1).choose k : ℝ) = (n.choose k : ℝ) + (n.choose (k - 1) : ℝ) := by
              have hnat : (n + 1).choose k = n.choose (k - 1) + n.choose k := by
                cases k with
                | zero => omega
                | succ k' => simp [Nat.choose_succ_succ]
              exact_mod_cast (by omega : (n + 1).choose k = n.choose k + n.choose (k - 1))
            rw [hch]; ring
    have hbin : ∑ k ∈ Finset.Icc 1 (n + 1), ((n + 1).choose k : ℝ) * x ^ k = (1 + x) ^ (n + 1) - 1 := by
      have h := add_pow x 1 (n + 1)
      rw [add_comm x 1, Finset.sum_range_succ'] at h
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_pow, mul_one] at h
      have hIcc : ∑ k ∈ Finset.Icc 1 (n + 1), ((n + 1).choose k : ℝ) * x ^ k =
          ∑ k ∈ range (n + 1), x ^ (k + 1) * (1 : ℝ) ^ (n + 1 - (k + 1)) * ((n + 1).choose (k + 1) : ℝ) := by
        refine Finset.sum_bij (fun k _ => k - 1)
          (fun k hk => mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
          (fun k₁ hk₁ k₂ hk₂ heq => by have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega)
          (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩, by omega⟩)
          (fun k hk => by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1, one_pow, mul_one, mul_comm])
      simp only [one_pow, mul_one] at hIcc
      rw [hIcc]; linarith
    exact (Finset.sum_le_sum hterm).trans (by rw [hpart]; exact hpascal.trans_eq hbin)
  constructor
  · -- Unbalanced `|P_j / a - 1|`:
    rw [← subsetReturnProb_hammingBall, subsetReturnProb_fourier hK_ne j]
    have hdiv : (((K.card : ℝ) / (2 : ℝ) ^ n) * ∑ w : Fin n → ZMod 2, (subsetFourier K w) ^ (j + 1)) / a - 1 =
        ∑ w ∈ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0, (subsetFourier K w) ^ (j + 1) := by
      have ha_eq : (K.card : ℝ) / (2 : ℝ) ^ n = a := rfl
      rw [ha_eq, mul_div_cancel_left₀ _ (ne_of_gt ha_pos),
        ← Finset.add_sum_erase Finset.univ (fun w => (subsetFourier K w) ^ (j + 1)) (mem_univ (0 : Fin n → ZMod 2)),
        subsetFourier_zero hK_ne, one_pow, add_sub_cancel_left]
    rw [hdiv]
    calc |∑ w ∈ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0, (subsetFourier K w) ^ (j + 1)|
        ≤ ∑ w ∈ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0, |(subsetFourier K w) ^ (j + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ w ∈ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0, |subsetFourier K w| ^ (j + 1) := by
          simp_rw [abs_pow]
      _ ≤ (1 + x) ^ (n + 1) - 1 := hsum_nz
  · -- Balanced `|P_j^± / (2 a) - 1|`:
    have ht2 : 2 * t < n := by omega
    rw [binBalancedReturnProb_fourier ht2 j]
    have h0mem : (0 : Fin n → ZMod 2) ∈ Finset.univ.filter (fun w : Fin n → ZMod 2 => Even (hammingWt w)) :=
      mem_filter.mpr ⟨mem_univ _, by rw [hammingWt_zero]; exact ⟨0, rfl⟩⟩
    have hdiv : (2 * a * ∑ w ∈ Finset.univ.filter (fun w : Fin n → ZMod 2 => Even (hammingWt w)),
          (subsetFourier K w) ^ (j + 1)) / (2 * a) - 1 =
        ∑ w ∈ (Finset.univ.filter (fun w : Fin n → ZMod 2 => Even (hammingWt w))).erase 0,
          (subsetFourier K w) ^ (j + 1) := by
      rw [mul_div_cancel_left₀ _ (by positivity),
        ← Finset.add_sum_erase _ (fun w => (subsetFourier K w) ^ (j + 1)) h0mem,
        subsetFourier_zero hK_ne, one_pow, add_sub_cancel_left]
    rw [hdiv]
    have hsub : (Finset.univ.filter (fun w : Fin n → ZMod 2 => Even (hammingWt w))).erase 0 ⊆
        (Finset.univ : Finset (Fin n → ZMod 2)).erase 0 := by
      intro w hw; exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hw, mem_univ _⟩
    calc |∑ w ∈ (Finset.univ.filter (fun w : Fin n → ZMod 2 => Even (hammingWt w))).erase 0, (subsetFourier K w) ^ (j + 1)|
        ≤ ∑ w ∈ (Finset.univ.filter (fun w : Fin n → ZMod 2 => Even (hammingWt w))).erase 0, |(subsetFourier K w) ^ (j + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ w ∈ (Finset.univ.filter (fun w : Fin n → ZMod 2 => Even (hammingWt w))).erase 0, |subsetFourier K w| ^ (j + 1) := by
          simp_rw [abs_pow]
      _ ≤ ∑ w ∈ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0, |subsetFourier K w| ^ (j + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ (1 + x) ^ (n + 1) - 1 := hsum_nz

set_option maxHeartbeats 800000 in
/-- **Lemma 4(b) & 4(c), short-range sublinear return bound:**
For `η = 1 / 10^15` (satisfying `16 e √η ≤ 1`), `t ≥ 16`, `2 ≤ j`, and `j * t ≤ η * n`:
`P_j ≤ 2 * exp(-(j * t / 16) * log(n / (j * t)))` and `P_j^± = P_j`. -/
theorem binReturnProb_short_sublinear {n t j : ℕ}
    (ht16 : 16 ≤ t) (hj2 : 2 ≤ j) (hjt : (10 ^ 15 : ℕ) * (j * t) ≤ n) :
    binReturnProb n t j ≤ 2 * Real.exp (-((j * t : ℕ) : ℝ) / 16 * Real.log ((n : ℝ) / ((j * t : ℕ) : ℝ))) ∧
    binBalancedReturnProb n t j = binReturnProb n t j := by
  have hjt_pos : 0 < j * t := Nat.mul_pos (by omega) (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hjt_r_pos : (0 : ℝ) < ((j * t : ℕ) : ℝ) := by exact_mod_cast hjt_pos
  have h2t_le_jt : 2 * t ≤ j * t := Nat.mul_le_mul_right t hj2
  have ht2 : 2 * t < n := by omega
  let K := hammingBall (ZMod 2) n t
  have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast card_hammingBall_pos (F := ZMod 2) n t
  -- First prove `P_j^± = P_j` (since `j * t < n - t`, `∑ U_r` has weight `≤ j * t < n - t`, so never in `1 + K`)!
  have hbal_eq : binBalancedReturnProb n t j = binReturnProb n t j := by
    let Kpm := balancedBall n t
    have hKpm_card : Kpm.card = 2 * K.card := card_balancedBall ht2
    -- Every `U : Fin j → ↥K` has `wt(∑ U) ≤ j * t < n - t`, so `∑ U ∈ Kpm ↔ ∑ U ∈ K`!
    have hmem_K : ∀ U : Fin j → ↥K, (∑ r : Fin j, (U r).1) ∈ Kpm ↔ (∑ r : Fin j, (U r).1) ∈ K := by
      intro U
      dsimp [Kpm, balancedBall]
      simp only [Finset.mem_union, Finset.mem_image]
      refine ⟨fun h => h.resolve_right ?_, Or.inl⟩
      rintro ⟨x, hx, hsum_eq⟩
      have hwx : hammingWt x ≤ t := (mem_filter.mp hx).2
      have hwt_sum : hammingWt (∑ r : Fin j, (U r).1) ≤ j * t := by
        have htri : ∀ s : Finset (Fin j), hammingWt (∑ r ∈ s, (U r).1) ≤ s.card * t := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [hammingWt_zero]
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul]
            have h1 : hammingWt ((U a).1 + ∑ r ∈ s, (U r).1) ≤ hammingWt (U a).1 + hammingWt (∑ r ∈ s, (U r).1) := by
              unfold hammingWt
              have hsub : Finset.univ.filter (fun i : Fin n => ((U a).1 + ∑ r ∈ s, (U r).1) i ≠ 0) ⊆
                  (Finset.univ.filter (fun i : Fin n => (U a).1 i ≠ 0)) ∪
                  (Finset.univ.filter (fun i : Fin n => (∑ r ∈ s, (U r).1) i ≠ 0)) := by
                intro i hi; simp only [mem_filter, mem_univ, true_and, Pi.add_apply, mem_union] at hi ⊢
                by_contra h; push_neg at h; exact hi (by rw [h.1, h.2, add_zero])
              have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              convert hcard_le
            have h2 : hammingWt (U a).1 ≤ t := (mem_filter.mp (U a).2).2
            omega
        simpa [Finset.card_univ, Fintype.card_fin] using htri Finset.univ
      have hwt_1x : hammingWt ((fun _ : Fin n => (1 : ZMod 2)) + x) = n - hammingWt x := by
        have hadd : hammingWt x + hammingWt ((fun _ : Fin n => (1 : ZMod 2)) + x) = n := by
          unfold hammingWt; simp only [Finset.card_filter, ← Finset.sum_add_distrib]
          refine (Finset.sum_congr rfl fun i _ => ?_).trans (by simp : (∑ _i : Fin n, (1 : ℕ)) = n)
          have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases hz2 (x i) with h | h <;> simp [Pi.add_apply, h, show (1 : ZMod 2) + 1 = 0 by decide]
        omega
      rw [← hsum_eq, hwt_1x] at hwt_sum
      omega
    -- Same bijection `Kpm ≃ ZMod 2 × K` as in `binReturnProb_le_chernoff_plotkin`:
    let ones : Fin n → ZMod 2 := fun _ => 1
    let φ : ZMod 2 × ↥K → ↥Kpm := fun p =>
      ⟨if p.1 = 0 then p.2.1 else ones + p.2.1, by
        dsimp [Kpm, balancedBall]; split_ifs
        · exact Finset.mem_union_left _ p.2.2
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.2.1, p.2.2, rfl⟩)⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h
      have hv := congrArg Subtype.val h
      have hz2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      rcases hz2 b₁ with rfl | rfl <;> rcases hz2 b₂ with rfl | rfl
      · simp [φ] at hv; exact Prod.ext rfl hv
      · simp only [φ, ↓reduceIte, one_ne_zero] at hv
        exact absurd (Finset.mem_image.mpr ⟨x₂.1, x₂.2, hv.symm⟩)
          (Finset.disjoint_left.mp (balancedBall_disjoint ht2) x₁.2)
      · simp only [φ, ↓reduceIte, one_ne_zero] at hv
        exact absurd (Finset.mem_image.mpr ⟨x₁.1, x₁.2, hv⟩)
          (Finset.disjoint_left.mp (balancedBall_disjoint ht2) x₂.2)
      · simp only [φ, ↓reduceIte, one_ne_zero] at hv
        exact Prod.ext rfl (Subtype.ext (funext fun i => by
          have hi := congrFun hv i; simp only [Pi.add_apply, ones] at hi
          exact (by decide : ∀ u v : ZMod 2, 1 + u = 1 + v → u = v) _ _ hi))
    have hφ_bij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
        rw [Fintype.card_prod, ZMod.card, Fintype.card_coe, Fintype.card_coe, hKpm_card]⟩
    let eφ : (Fin j → ↥Kpm) ≃ (Fin j → ZMod 2) × (Fin j → ↥K) :=
      (Equiv.piCongrRight (fun _ => (Equiv.ofBijective φ hφ_bij).symm)).trans (Equiv.arrowProdEquivProdArrow _ _ _)
    have hmem_iff : ∀ (B : Fin j → ZMod 2) (U : Fin j → ↥K),
        (∑ r : Fin j, (eφ.symm (B, U) r).1) ∈ Kpm ↔ (∑ r : Fin j, (U r).1) ∈ K := by
      intro B U
      rw [← hmem_K U]
      have hsum : (∑ r : Fin j, (eφ.symm (B, U) r).1) = (∑ r : Fin j, (U r).1) + (∑ r : Fin j, B r) • ones := by
        have hterm : ∀ r : Fin j, (eφ.symm (B, U) r).1 = (U r).1 + B r • ones := fun r => by
          change (φ (B r, U r)).1 = _
          have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases hz2 (B r) with h | h <;> simp [φ, h, add_comm]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul]
      rw [hsum]
      have hshift : ∀ y : Fin n → ZMod 2, y + ones ∈ Kpm ↔ y ∈ Kpm := fun y => by
        dsimp [Kpm, balancedBall]; simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (h | ⟨x, hx, hxy⟩)
          · exact Or.inr ⟨y + ones, h, by funext i; simp only [Pi.add_apply, ones]; exact (by decide : ∀ a : ZMod 2, 1 + (a + 1) = a) _⟩
          · have hyx : y = x := funext fun i => by
              have hi := congrFun hxy i; simp only [Pi.add_apply, ones] at hi
              exact (by decide : ∀ u v : ZMod 2, 1 + u = v + 1 → v = u) _ _ hi
            exact Or.inl (hyx ▸ hx)
        · rintro (h | ⟨x, hx, rfl⟩)
          · exact Or.inr ⟨y, h, by funext i; simp only [Pi.add_apply, ones]; exact add_comm _ _⟩
          · exact Or.inl (by convert hx using 1; funext i; simp only [Pi.add_apply, ones]; exact (by decide : ∀ a : ZMod 2, 1 + a + 1 = a) _)
      have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hz2 (∑ r : Fin j, B r) with h | h
      · simp [h]
      · simp [h, hshift]
    rw [← subsetReturnProb_hammingBall]
    unfold binBalancedReturnProb subsetReturnProb
    have hcard_eq : (Finset.univ.filter (fun V : Fin j → ↥Kpm => (∑ r : Fin j, (V r).1) ∈ Kpm)).card =
        2 ^ j * (Finset.univ.filter (fun U : Fin j → ↥K => (∑ r : Fin j, (U r).1) ∈ K)).card := by
      have h1 : (Finset.univ.filter (fun V : Fin j → ↥Kpm => (∑ r : Fin j, (V r).1) ∈ Kpm)).card =
          ((Finset.univ : Finset (Fin j → ZMod 2)) ×ˢ
            (Finset.univ.filter (fun U : Fin j → ↥K => (∑ r : Fin j, (U r).1) ∈ K))).card := by
        refine Finset.card_bij (fun V _ => eφ V) ?_ (fun _ _ _ _ h => eφ.injective h) ?_
        · intro V hV
          refine Finset.mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          have h := (mem_filter.mp hV).2; rw [← eφ.symm_apply_apply V] at h
          exact (hmem_iff (eφ V).1 (eφ V).2).mp h
        · rintro ⟨B, U⟩ hBU
          refine ⟨eφ.symm (B, U), mem_filter.mpr ⟨mem_univ _, (hmem_iff B U).mpr (mem_filter.mp (Finset.mem_product.mp hBU).2).2⟩, by simp⟩
      rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [hcard_eq, hKpm_card]; push_cast; rw [mul_pow]
    dsimp only [K]
    field_simp [pow_ne_zero j (by norm_num : (2 : ℝ) ≠ 0)]
  refine ⟨?_, hbal_eq⟩
  -- Now prove `binReturnProb n t j ≤ 2 * exp(-(j * t / 16) * log(n / (j * t)))` by splitting into Tail 1 & Tail 2!
  rw [← subsetReturnProb_hammingBall]; unfold subsetReturnProb
  let Good := Finset.univ.filter (fun U : Fin j → ↥K => (∑ r : Fin j, (U r).1) ∈ K)
  let LowW := Good.filter (fun U => ∑ r : Fin j, hammingWt (U r).1 < 3 * (j * t) / 4)
  let HighW := Good.filter (fun U => 3 * (j * t) / 4 ≤ ∑ r : Fin j, hammingWt (U r).1)
  have hGood_split : (Good.card : ℝ) = (LowW.card : ℝ) + (HighW.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := Good) (fun U => ∑ r : Fin j, hammingWt (U r).1 < 3 * (j * t) / 4)
    have heq : Good.filter (fun U => ¬ ∑ r : Fin j, hammingWt (U r).1 < 3 * (j * t) / 4) = HighW := by
      ext U; simp [HighW, not_lt]
    rw [heq] at h; exact_mod_cast h.symm
  -- Helper: number of vectors in `Fin n → ZMod 2` of exact weight `s` is `n.choose s`.
  have hWt_card : ∀ s : ℕ, (Finset.univ.filter (fun x : Fin n → ZMod 2 => hammingWt x = s)).card = n.choose s := by
    intro s
    have hpc : ((Finset.univ : Finset (Fin n)).powersetCard s).card = n.choose s := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hpc]
    refine Finset.card_bij (fun x _ => Finset.univ.filter (fun i : Fin n => x i ≠ 0)) ?_ ?_ ?_
    · intro x hx; refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      have : (Finset.univ.filter (fun i : Fin n => x i ≠ 0)).card = hammingWt x := by unfold hammingWt; congr 1; ext i; simp
      rw [this]; exact (mem_filter.mp hx).2
    · intro x₁ _ x₂ _ heq; funext i
      have hi : x₁ i ≠ 0 ↔ x₂ i ≠ 0 := by have := Finset.ext_iff.mp heq i; simpa using this
      have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hz2 (x₁ i) with h1 | h1 <;> rcases hz2 (x₂ i) with h2 | h2 <;> simp_all
    · intro S hS
      have hwtS : hammingWt (fun i : Fin n => if i ∈ S then (1 : ZMod 2) else 0) = S.card := by
        unfold hammingWt
        have : Finset.univ.filter (fun i : Fin n => (if i ∈ S then (1 : ZMod 2) else 0) ≠ 0) = S := by ext i; simp
        convert congrArg Finset.card this
      refine ⟨fun i => if i ∈ S then 1 else 0, mem_filter.mpr ⟨mem_univ _, by rw [hwtS, (Finset.mem_powersetCard.mp hS).2]⟩,
        by ext i; simp⟩
  -- Tail 1 (`LowW`): exponential Markov with `ρ = 2 * t / n ≤ 1 / 10^14`!
  have hLow_le : (LowW.card : ℝ) / (K.card : ℝ) ^ j ≤
      Real.exp (-((j * t : ℕ) : ℝ) / 16 * Real.log ((n : ℝ) / ((j * t : ℕ) : ℝ))) := by
    let ρ : ℝ := 2 * (t : ℝ) / (n : ℝ)
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    have hρ_le : ρ ≤ 1 / 4 := by
      dsimp [ρ]; rw [div_le_div_iff₀ hn_pos (by norm_num)]
      have h8t : (8 : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 8 * t ≤ n)
      linarith
    have hsqρ_le : Real.sqrt ρ ≤ 1 / 2 := by rw [Real.sqrt_le_iff]; norm_num; exact hρ_le
    -- For every `s ≤ t`, `C(n, s) ≤ ρ^{t - s} * C(n, t)`!
    have hch_rho : ∀ s ≤ t, (n.choose s : ℝ) ≤ ρ ^ (t - s) * (n.choose t : ℝ) := by
      intro s hs
      have hstep : ∀ r < t, (n.choose r : ℝ) ≤ ρ * (n.choose (r + 1) : ℝ) := by
        intro r hr
        have hch : ((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ) = ((n - r : ℕ) : ℝ) * (n.choose r : ℝ) := by
          exact_mod_cast (by linarith [Nat.choose_succ_right_eq n r] : (r + 1) * n.choose (r + 1) = (n - r) * n.choose r)
        have hnr_ge : (n : ℝ) / 2 ≤ ((n - r : ℕ) : ℝ) := by
          have : n ≤ 2 * (n - r) := by omega
          exact_mod_cast (by linarith [show (n : ℝ) ≤ 2 * ((n - r : ℕ) : ℝ) by exact_mod_cast this] : _)
        have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr
        have h1 : (n : ℝ) / 2 * (n.choose r : ℝ) ≤ (t : ℝ) * (n.choose (r + 1) : ℝ) := by
          calc (n : ℝ) / 2 * (n.choose r : ℝ) ≤ ((n - r : ℕ) : ℝ) * (n.choose r : ℝ) :=
                mul_le_mul_of_nonneg_right hnr_ge (Nat.cast_nonneg _)
            _ = ((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ) := hch.symm
            _ ≤ (t : ℝ) * (n.choose (r + 1) : ℝ) := mul_le_mul_of_nonneg_right hr1_le (Nat.cast_nonneg _)
        dsimp [ρ]; rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]; linarith
      have hind : ∀ d ≤ t, (n.choose (t - d) : ℝ) ≤ ρ ^ d * (n.choose t : ℝ) := fun d => by
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have h1 := hstep (t - (d + 1)) (by omega)
          rw [show t - (d + 1) + 1 = t - d by omega] at h1
          have h2 := ih (by omega)
          calc (n.choose (t - (d + 1)) : ℝ) ≤ ρ * (n.choose (t - d) : ℝ) := h1
            _ ≤ ρ * (ρ ^ d * (n.choose t : ℝ)) := mul_le_mul_of_nonneg_left h2 (le_of_lt hρ_pos)
            _ = ρ ^ (d + 1) * (n.choose t : ℝ) := by rw [pow_succ']; ring
      have h := hind (t - s) (by omega); rwa [Nat.sub_sub_self hs] at h
    -- Single-factor MGF: `∑ x : ↥K, (Real.sqrt ρ)⁻¹ ^ (t - hammingWt x.1) ≤ 2 * K.card`!
    have hmgf1 : ∑ x : ↥K, (Real.sqrt ρ)⁻¹ ^ (t - hammingWt x.1) ≤ 2 * (K.card : ℝ) := by
      have hbi : K = (range (t + 1)).biUnion (fun s => Finset.univ.filter (fun x : Fin n → ZMod 2 => hammingWt x = s)) := by
        ext x; simp [K, hammingBall, mem_range, Nat.lt_succ_iff]
      have hrew : ∑ x : ↥K, (Real.sqrt ρ)⁻¹ ^ (t - hammingWt x.1) =
          ∑ s ∈ range (t + 1), (n.choose s : ℝ) * (Real.sqrt ρ)⁻¹ ^ (t - s) := by
        rw [Finset.univ_eq_attach, Finset.sum_attach K (fun x => (Real.sqrt ρ)⁻¹ ^ (t - hammingWt x))]
        conv_lhs => rw [hbi]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]),
            Finset.sum_const, hWt_card s, nsmul_eq_mul]
        · intro s₁ _ s₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
          intro x h1 h2; exact hne (h1.symm.trans h2)
      rw [hrew]
      have hK_ge : (n.choose t : ℝ) ≤ (K.card : ℝ) := by
        have h1 : n.choose t ≤ K.card := by
          rw [hbi, Finset.card_biUnion]
          · have := Finset.single_le_sum (f := fun s => (Finset.univ.filter (fun x : Fin n → ZMod 2 => hammingWt x = s)).card)
              (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self t))
            rwa [hWt_card t] at this
          · intro s₁ _ s₂ _ hne
            simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
            intro x h1 h2; exact hne (h1.symm.trans h2)
        exact_mod_cast h1
      calc ∑ s ∈ range (t + 1), (n.choose s : ℝ) * (Real.sqrt ρ)⁻¹ ^ (t - s)
          ≤ ∑ s ∈ range (t + 1), (Real.sqrt ρ) ^ (t - s) * (n.choose t : ℝ) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hst : s ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hs)
            have h1 := hch_rho s hst
            have hsq_eq : ρ ^ (t - s) * (Real.sqrt ρ)⁻¹ ^ (t - s) = (Real.sqrt ρ) ^ (t - s) := by
              rw [← mul_pow, show ρ * (Real.sqrt ρ)⁻¹ = Real.sqrt ρ by
                have hsp : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
                rw [← div_eq_mul_inv, div_eq_iff (ne_of_gt hsp), Real.mul_self_sqrt (le_of_lt hρ_pos)]]
            calc (n.choose s : ℝ) * (Real.sqrt ρ)⁻¹ ^ (t - s)
                ≤ (ρ ^ (t - s) * (n.choose t : ℝ)) * (Real.sqrt ρ)⁻¹ ^ (t - s) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = (ρ ^ (t - s) * (Real.sqrt ρ)⁻¹ ^ (t - s)) * (n.choose t : ℝ) := by ring
              _ = (Real.sqrt ρ) ^ (t - s) * (n.choose t : ℝ) := by rw [hsq_eq]
        _ = (∑ s ∈ range (t + 1), (Real.sqrt ρ) ^ (t - s)) * (n.choose t : ℝ) := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * (K.card : ℝ) := by
            have hsum_le2 : ∑ s ∈ range (t + 1), (Real.sqrt ρ) ^ (t - s) ≤ 2 := by
              have hrew2 : ∑ s ∈ range (t + 1), (Real.sqrt ρ) ^ (t - s) = ∑ d ∈ range (t + 1), (Real.sqrt ρ) ^ d := by
                refine Finset.sum_bij (fun s _ => t - s)
                  (fun s hs => mem_range.mpr (by have := mem_range.mp hs; omega))
                  (fun s₁ hs₁ s₂ hs₂ h => by have := mem_range.mp hs₁; have := mem_range.mp hs₂; omega)
                  (fun d hd => ⟨t - d, mem_range.mpr (by have := mem_range.mp hd; omega), by have := mem_range.mp hd; omega⟩)
                  (fun _ _ => rfl)
              rw [hrew2]
              calc ∑ d ∈ range (t + 1), (Real.sqrt ρ) ^ d
                  ≤ ∑ d ∈ range (t + 1), (1 / 2 : ℝ) ^ d :=
                    Finset.sum_le_sum fun d _ => pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqρ_le d
                _ ≤ 2 := by
                    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
                    have hnn : 0 ≤ (1 / 2 : ℝ) ^ (t + 1) := by positivity
                    have heq2 : ((1 / 2 : ℝ) ^ (t + 1) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (t + 1)) := by ring
                    linarith
            exact mul_le_mul hsum_le2 hK_ge (Nat.cast_nonneg _) (by norm_num)
    -- Product MGF over `Fin j`: `∑ U : Fin j → ↥K, (√ρ)⁻¹ ^ (j*t - ∑ wt(U r)) ≤ (2 * K.card)^j`!
    have hmarkov : (LowW.card : ℝ) * (Real.sqrt ρ)⁻¹ ^ (j * t - 3 * (j * t) / 4) ≤ (2 * (K.card : ℝ)) ^ j := by
      have hge1 : 1 ≤ (Real.sqrt ρ)⁻¹ := (one_le_inv₀ (Real.sqrt_pos.mpr hρ_pos)).mpr (by linarith)
      calc (LowW.card : ℝ) * (Real.sqrt ρ)⁻¹ ^ (j * t - 3 * (j * t) / 4)
          = ∑ _U ∈ LowW, (Real.sqrt ρ)⁻¹ ^ (j * t - 3 * (j * t) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ U ∈ LowW, ∏ r : Fin j, (Real.sqrt ρ)⁻¹ ^ (t - hammingWt (U r).1) := by
            refine Finset.sum_le_sum fun U hU => ?_
            rw [Finset.prod_pow_eq_pow_sum]
            have hsum_sub : ∑ r : Fin j, (t - hammingWt (U r).1) = j * t - ∑ r : Fin j, hammingWt (U r).1 := by
              have hle : ∀ r : Fin j, hammingWt (U r).1 ≤ t := fun r => (mem_filter.mp (U r).2).2
              have hadd : (∑ r : Fin j, (t - hammingWt (U r).1)) + (∑ r : Fin j, hammingWt (U r).1) = j * t := by
                rw [← Finset.sum_add_distrib]
                have h1 : ∀ r : Fin j, (t - hammingWt (U r).1) + hammingWt (U r).1 = t := fun r => Nat.sub_add_cancel (hle r)
                simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              omega
            rw [hsum_sub]
            exact pow_le_pow_right₀ hge1 (by have := (mem_filter.mp hU).2; omega)
        _ ≤ ∑ U : Fin j → ↥K, ∏ r : Fin j, (Real.sqrt ρ)⁻¹ ^ (t - hammingWt (U r).1) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
        _ = (∑ x : ↥K, (Real.sqrt ρ)⁻¹ ^ (t - hammingWt x.1)) ^ j := by
            rw [← Fintype.prod_sum (fun (_ : Fin j) (x : ↥K) => (Real.sqrt ρ)⁻¹ ^ (t - hammingWt x.1)),
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (2 * (K.card : ℝ)) ^ j := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hmgf1 j
    -- Divide by `K.card^j * (√ρ)⁻¹^(j*t/4)`:
    have hLow_rho : (LowW.card : ℝ) / (K.card : ℝ) ^ j ≤ (2 : ℝ) ^ j * (Real.sqrt ρ) ^ (j * t - 3 * (j * t) / 4) := by
      have hsq_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
      rw [div_le_iff₀ (pow_pos hK_pos j)]
      have h1 := mul_le_mul_of_nonneg_right hmarkov (pow_nonneg (le_of_lt hsq_pos) (j * t - 3 * (j * t) / 4))
      have hcancel : (Real.sqrt ρ)⁻¹ ^ (j * t - 3 * (j * t) / 4) * (Real.sqrt ρ) ^ (j * t - 3 * (j * t) / 4) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hsq_pos), one_pow]
      rw [mul_assoc, hcancel, mul_one, mul_pow] at h1
      linarith
    -- Compare `2^j * (√ρ)^{j*t/4} ≤ (j * t / n)^{j * t / 16}`!
    refine hLow_rho.trans ?_
    have hpos : 0 < (2 : ℝ) ^ j * (Real.sqrt ρ) ^ (j * t - 3 * (j * t) / 4) := by positivity
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_sqrt (le_of_lt hρ_pos)]
    -- `j * log 2 + ((jt - 3jt/4)/2) * log(2 t / n) ≤ -(jt / 16) * log(n / (jt))`!
    -- Since `j * t / 4 ≤ jt - 3jt/4`, `(jt - 3jt/4)/2 ≥ jt / 8`, and `2 t / n ≤ j t / n` (since `j ≥ 2`),
    -- and `log(n / (jt)) ≥ log(10^15) ≥ 32`, `j * log 2 ≤ (jt / 16) * log(n / (jt))` (since `t ≥ 16`)!
    have hlog_rat : Real.log ρ ≤ -Real.log ((n : ℝ) / ((j * t : ℕ) : ℝ)) := by
      have h1 : ρ ≤ ((j * t : ℕ) : ℝ) / (n : ℝ) := by
        dsimp [ρ]; rw [div_le_div_iff_of_pos_right hn_pos]; push_cast
        have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
        nlinarith
      have h2 := Real.log_le_log hρ_pos h1
      rw [Real.log_div (ne_of_gt hjt_r_pos) (ne_of_gt hn_pos)] at h2
      rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt hjt_r_pos)]
      linarith
    have hlog_big : 16 ≤ Real.log ((n : ℝ) / ((j * t : ℕ) : ℝ)) := by
      rw [Real.le_log_iff_exp_le (div_pos hn_pos hjt_r_pos), le_div_iff₀ hjt_r_pos]
      have hexp16 : Real.exp 16 ≤ (10 ^ 15 : ℝ) := by
        have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h2 : Real.exp 16 = (Real.exp 1) ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        calc (Real.exp 1) ^ 16 ≤ (3 : ℝ) ^ 16 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt h1) 16
          _ ≤ (10 ^ 15 : ℝ) := by norm_num
      have h15 : (10 ^ 15 : ℝ) * ((j * t : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjt
      nlinarith
    have hexp_ge : ((j * t : ℕ) : ℝ) / 4 ≤ ((j * t - 3 * (j * t) / 4 : ℕ) : ℝ) := by
      have : j * t ≤ 4 * (j * t - 3 * (j * t) / 4) := by omega
      exact_mod_cast (by linarith [show ((j * t : ℕ) : ℝ) ≤ 4 * ((j * t - 3 * (j * t) / 4 : ℕ) : ℝ) by exact_mod_cast this] : _)
    have hlog2_le : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
    have ht16_r : (16 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht16
    have hj_log2 : (j : ℝ) * Real.log 2 ≤ ((j * t : ℕ) : ℝ) / 16 * Real.log ((n : ℝ) / ((j * t : ℕ) : ℝ)) := by
      have hjt_cast : ((j * t : ℕ) : ℝ) = (j : ℝ) * (t : ℝ) := by push_cast; rfl
      rw [hjt_cast]
      have h1 : (j : ℝ) * 1 ≤ (j : ℝ) * ((t : ℝ) / 16) := by nlinarith
      have h2 : (j : ℝ) * Real.log 2 ≤ (j : ℝ) * 1 := by nlinarith
      have h3 : (j : ℝ) * ((t : ℝ) / 16) ≤ (j : ℝ) * ((t : ℝ) / 16) * Real.log ((n : ℝ) / ((j : ℝ) * (t : ℝ))) := by
        rw [← hjt_cast]; nlinarith [show (0 : ℝ) ≤ (j : ℝ) * ((t : ℝ) / 16) by positivity]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hlog_rat (show (0 : ℝ) ≤ ((j * t - 3 * (j * t) / 4 : ℕ) : ℝ) / 2 by positivity)]
  -- Tail 2 (`HighW`): direct support-union counting over weight tuples `w : Fin j → ℕ`!
  have hHigh_le : (HighW.card : ℝ) / (K.card : ℝ) ^ j ≤
      Real.exp (-((j * t : ℕ) : ℝ) / 16 * Real.log ((n : ℝ) / ((j * t : ℕ) : ℝ))) := by
    -- Partition `HighW` by weight vector `w : Fin j → ℕ` (with `∀ r, w r ≤ t` and `∑ w ≥ 3jt/4`)!
    let WtSet := (Finset.univ : Finset (Fin j → Fin (t + 1))).filter
      (fun w => 3 * (j * t) / 4 ≤ ∑ r : Fin j, (w r).1)
    let Fiber (w : Fin j → Fin (t + 1)) := Finset.univ.filter (fun U : Fin j → ↥K => ∀ r : Fin j, hammingWt (U r).1 = (w r).1)
    -- For every `w ∈ WtSet`, `|(HighW ∩ Fiber w)| ≤ exp(-(jt/16) log(n/(jt))) * |Fiber w|`!
    have hfiber_bound : ∀ w ∈ WtSet,
        ((HighW.filter (fun U => ∀ r : Fin j, hammingWt (U r).1 = (w r).1)).card : ℝ) ≤
        Real.exp (-((j * t : ℕ) : ℝ) / 16 * Real.log ((n : ℝ) / ((j * t : ℕ) : ℝ))) * ((Fiber w).card : ℝ) := by
      intro w hw
      set SW : ℕ := ∑ r : Fin j, (w r).1
      have hSW_ge : 3 * (j * t) / 4 ≤ SW := (mem_filter.mp hw).2
      have hSW_le : SW ≤ j * t := by
        calc SW = ∑ r : Fin j, (w r).1 := rfl
          _ ≤ ∑ _r : Fin j, t := Finset.sum_le_sum fun r _ => Nat.lt_succ_iff.mp (w r).2
          _ = j * t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      set r₀ : ℕ := (j * t) / 8
      have hr₀_ge : ((j * t : ℕ) : ℝ) / 8 - 1 ≤ (r₀ : ℝ) := by
        have : j * t < 8 * (r₀ + 1) := by dsimp [r₀]; omega
        have h1 : ((j * t : ℕ) : ℝ) < 8 * ((r₀ : ℝ) + 1) := by exact_mod_cast this
        linarith
      have hr₀_le_SW : r₀ ≤ SW := by omega
      set M_sz : ℕ := SW - r₀
      -- Every `U ∈ HighW ∩ Fiber w` has `|⋃_r supp(U r)| ≤ M_sz`, so `⋃_r supp(U r) ⊆ M` for some `M` of size `M_sz`!
      have hcard_num : (HighW.filter (fun U => ∀ r : Fin j, hammingWt (U r).1 = (w r).1)).card ≤
          n.choose M_sz * ∏ r : Fin j, M_sz.choose (w r).1 := by
        -- For each `M ∈ univ.powersetCard M_sz`, the tuples `U` with `∀ r, supp(U r) ⊆ M` and `wt(U r) = w r`
        -- have cardinality `∏ r, M_sz.choose (w r).1`!
        let GoodM (M : Finset (Fin n)) := Finset.univ.filter (fun U : Fin j → ↥K =>
          (∀ r : Fin j, hammingWt (U r).1 = (w r).1) ∧
          (∀ r : Fin j, Finset.univ.filter (fun i : Fin n => (U r).1 i ≠ 0) ⊆ M))
        have hsub : HighW.filter (fun U => ∀ r : Fin j, hammingWt (U r).1 = (w r).1) ⊆
            ((Finset.univ : Finset (Fin n)).powersetCard M_sz).biUnion GoodM := by
          intro U hU
          have hUw : ∀ r : Fin j, hammingWt (U r).1 = (w r).1 := (mem_filter.mp hU).2
          have hUG : U ∈ Good := (mem_filter.mp (mem_filter.mp hU).1).1
          have hsumK : hammingWt (∑ r : Fin j, (U r).1) ≤ t := (mem_filter.mp (mem_filter.mp hUG).2).2
          -- Let `U_supp = Finset.univ.biUnion (fun r => supp (U r))`.
          let U_supp : Finset (Fin n) := Finset.univ.biUnion (fun r : Fin j => Finset.univ.filter (fun i : Fin n => (U r).1 i ≠ 0))
          -- Show `2 * U_supp.card ≤ SW + hammingWt (∑ r, U r)`, hence `U_supp.card ≤ M_sz`!
          have h2supp : 2 * U_supp.card ≤ SW + hammingWt (∑ r : Fin j, (U r).1) := by
            have hSW_eq : SW = ∑ i : Fin n, ∑ r : Fin j, if (U r).1 i ≠ 0 then 1 else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← hUw r]; unfold hammingWt; rw [Finset.card_filter]; convert rfl
            have hU_eq : U_supp.card = ∑ i : Fin n, if i ∈ U_supp then 1 else 0 := by
              rw [← Finset.card_filter]; congr 1; ext i; simp
            have hS_eq : hammingWt (∑ r : Fin j, (U r).1) = ∑ i : Fin n, if (∑ r : Fin j, (U r).1 i) ≠ 0 then 1 else 0 := by
              unfold hammingWt; rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ => by simp [Finset.sum_apply]
            rw [hU_eq, hSW_eq, hS_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hi : i ∈ U_supp
            · rw [if_pos hi, mul_one]
              -- `c := ∑ r, if (U r).1 i ≠ 0 then 1 else 0 ≥ 1`. If `c = 1`, then `(∑ r, (U r).1 i) = 1 ≠ 0`!
              set c : ℕ := ∑ r : Fin j, if (U r).1 i ≠ 0 then 1 else 0
              have hc1 : 1 ≤ c := by
                rcases Finset.mem_biUnion.mp hi with ⟨r₀, _, hr₀⟩
                have hne : (U r₀).1 i ≠ 0 := (mem_filter.mp hr₀).2
                have hle := Finset.single_le_sum (f := fun r : Fin j => if (U r).1 i ≠ 0 then 1 else 0)
                  (fun _ _ => Nat.zero_le _) (mem_univ r₀)
                have h1 : (if (U r₀).1 i ≠ 0 then 1 else 0) = 1 := if_pos hne
                dsimp only [c]; linarith
              by_cases hc2 : 2 ≤ c
              · omega
              · have hc_eq1 : c = 1 := by omega
                -- Exactly one `r` has `(U r).1 i ≠ 0`, so `∑ r, (U r).1 i = 1 ≠ 0`!
                have hsum_ne0 : (∑ r : Fin j, (U r).1 i) ≠ 0 := by
                  have hcard1 : (Finset.univ.filter (fun r : Fin j => (U r).1 i ≠ 0)).card = 1 := by
                    simpa [c, Finset.card_filter] using hc_eq1
                  rcases Finset.card_eq_one.mp hcard1 with ⟨r₀, hr₀⟩
                  have hsum_r0 : ∑ r : Fin j, (U r).1 i = (U r₀).1 i := by
                    rw [Finset.sum_eq_single r₀]
                    · intro r _ hne
                      by_contra h0
                      have hmem : r ∈ Finset.univ.filter (fun r : Fin j => (U r).1 i ≠ 0) := mem_filter.mpr ⟨mem_univ _, h0⟩
                      rw [hr₀, Finset.mem_singleton] at hmem; exact hne hmem
                    · intro h; exact absurd (mem_univ r₀) h
                  rw [hsum_r0]
                  have hmem : r₀ ∈ Finset.univ.filter (fun r : Fin j => (U r).1 i ≠ 0) := hr₀ ▸ Finset.mem_singleton_self r₀
                  exact (mem_filter.mp hmem).2
                rw [if_pos hsum_ne0]; omega
            · rw [if_neg hi, mul_zero]; exact Nat.zero_le _
          have hUsupp_le : U_supp.card ≤ M_sz := by omega
          -- Extend `U_supp` to a subset `M ⊆ Finset.univ` of exact size `M_sz`!
          have hM_le_n : M_sz ≤ Fintype.card (Fin n) := by
            rw [Fintype.card_fin]; omega
          obtain ⟨M, hUM, hMcard⟩ := Finset.exists_superset_card_eq hUsupp_le hM_le_n
          refine Finset.mem_biUnion.mpr ⟨M, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ M, hMcard⟩,
            mem_filter.mpr ⟨mem_univ _, hUw, fun r => (Finset.subset_biUnion_of_mem _ (mem_univ r)).trans hUM⟩⟩
        have hGoodM_card : ∀ M ∈ (Finset.univ : Finset (Fin n)).powersetCard M_sz,
            (GoodM M).card ≤ ∏ r : Fin j, M_sz.choose (w r).1 := by
          intro M hM
          have hMcard : M.card = M_sz := (Finset.mem_powersetCard.mp hM).2
          let Target := Fintype.piFinset (fun r : Fin j => M.powersetCard (w r).1)
          have hTcard : Target.card = ∏ r : Fin j, M_sz.choose (w r).1 := by
            rw [Fintype.card_piFinset]
            refine Finset.prod_congr rfl fun r _ => by rw [Finset.card_powersetCard, hMcard]
          rw [← hTcard]
          refine Finset.card_le_card_of_injOn
            (fun U => fun r : Fin j => Finset.univ.filter (fun i : Fin n => (U r).1 i ≠ 0)) ?_ ?_
          · intro U hU
            refine Fintype.mem_piFinset.mpr fun r => Finset.mem_powersetCard.mpr ⟨(mem_filter.mp hU).2.2 r, ?_⟩
            have hwt : (Finset.univ.filter (fun i : Fin n => (U r).1 i ≠ 0)).card = hammingWt (U r).1 := by
              unfold hammingWt; congr 1; ext i; simp
            rw [hwt, (mem_filter.mp hU).2.1 r]
          · intro U₁ _ U₂ _ heq
            funext r; apply Subtype.ext; funext i
            have hi : (U₁ r).1 i ≠ 0 ↔ (U₂ r).1 i ≠ 0 := by have := Finset.ext_iff.mp (congrFun heq r) i; simpa using this
            have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
            rcases hz2 ((U₁ r).1 i) with h1 | h1 <;> rcases hz2 ((U₂ r).1 i) with h2 | h2 <;> simp_all
        calc (HighW.filter (fun U => ∀ r : Fin j, hammingWt (U r).1 = (w r).1)).card
            ≤ (((Finset.univ : Finset (Fin n)).powersetCard M_sz).biUnion GoodM).card := Finset.card_le_card hsub
          _ ≤ ∑ M ∈ (Finset.univ : Finset (Fin n)).powersetCard M_sz, (GoodM M).card := Finset.card_biUnion_le
          _ ≤ ∑ _M ∈ (Finset.univ : Finset (Fin n)).powersetCard M_sz, (∏ r : Fin j, M_sz.choose (w r).1) :=
              Finset.sum_le_sum hGoodM_card
          _ = n.choose M_sz * ∏ r : Fin j, M_sz.choose (w r).1 := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      -- Exact fiber cardinality `(Fiber w).card = ∏ r : Fin j, n.choose (w r).1`!
      have hFiber_card : (Fiber w).card = ∏ r : Fin j, n.choose (w r).1 := by
        let Target := Fintype.piFinset (fun r : Fin j => (Finset.univ : Finset (Fin n)).powersetCard (w r).1)
        have hTcard : Target.card = ∏ r : Fin j, n.choose (w r).1 := by
          rw [Fintype.card_piFinset]
          refine Finset.prod_congr rfl fun r _ => by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [← hTcard]
        refine Finset.card_bij (fun U _ => fun r : Fin j => Finset.univ.filter (fun i : Fin n => (U r).1 i ≠ 0)) ?_ ?_ ?_
        · intro U hU
          refine Fintype.mem_piFinset.mpr fun r => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          have hwt : (Finset.univ.filter (fun i : Fin n => (U r).1 i ≠ 0)).card = hammingWt (U r).1 := by
            unfold hammingWt; congr 1; ext i; simp
          rw [hwt, (mem_filter.mp hU).2 r]
        · intro U₁ _ U₂ _ heq
          funext r; apply Subtype.ext; funext i
          have hi : (U₁ r).1 i ≠ 0 ↔ (U₂ r).1 i ≠ 0 := by have := Finset.ext_iff.mp (congrFun heq r) i; simpa using this
          have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          rcases hz2 ((U₁ r).1 i) with h1 | h1 <;> rcases hz2 ((U₂ r).1 i) with h2 | h2 <;> simp_all
        · intro S hS
          have hSc : ∀ r : Fin j, (S r).card = (w r).1 := fun r => (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hS r)).2
          have hwtS : ∀ r : Fin j, hammingWt (fun i : Fin n => if i ∈ S r then (1 : ZMod 2) else 0) = (w r).1 := fun r => by
            unfold hammingWt
            have : Finset.univ.filter (fun i : Fin n => (if i ∈ S r then (1 : ZMod 2) else 0) ≠ 0) = S r := by ext i; simp
            rw [← hSc r]; convert congrArg Finset.card this
          refine ⟨fun r => ⟨fun i => if i ∈ S r then 1 else 0,
              mem_filter.mpr ⟨mem_univ _, by rw [hwtS r]; exact Nat.lt_succ_iff.mp (w r).2⟩⟩,
            mem_filter.mpr ⟨mem_univ _, fun r => hwtS r⟩, funext fun r => by ext i; simp⟩
      -- Now bound `C(n, M_sz) * ∏ C(M_sz, w r) / ∏ C(n, w r) ≤ exp(2 j t) * (j t / n)^{r₀} ≤ exp(-(jt/16) log(n/(jt)))`!
      have hFiber_pos : (0 : ℝ) < ((Fiber w).card : ℝ) := by
        rw [hFiber_card]; push_cast
        exact Finset.prod_pos fun r _ => by exact_mod_cast Nat.choose_pos (by have := (w r).2; omega : (w r).1 ≤ n)
      have hnum_r : ((HighW.filter (fun U => ∀ r : Fin j, hammingWt (U r).1 = (w r).1)).card : ℝ) ≤
          (n.choose M_sz : ℝ) * ∏ r : Fin j, (M_sz.choose (w r).1 : ℝ) := by exact_mod_cast hcard_num
      have hden_r : ((Fiber w).card : ℝ) = ∏ r : Fin j, (n.choose (w r).1 : ℝ) := by
        rw [hFiber_card]; push_cast; rfl
      -- Elementary binomial bounds: `C(a, b) * b! ≤ a^b` and `(n - t)^b ≤ C(n, b) * b!` (for `b ≤ t`)!
      have hchoose_ub : ∀ a b : ℕ, (a.choose b : ℝ) * (b.factorial : ℝ) ≤ (a : ℝ) ^ b := fun a b => by
        have hnat : a.choose b * b.factorial ≤ a ^ b := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow a b
        exact_mod_cast hnat
      have hchoose_lb : ∀ b ≤ t, ((n - t : ℕ) : ℝ) ^ b ≤ (n.choose b : ℝ) * (b.factorial : ℝ) := fun b hb => by
        have hnat : (n - t) ^ b ≤ n.choose b * b.factorial := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          -- `(n - t)^b ≤ n.descFactorial b = ∏_{i < b} (n - i)` by induction on `b ≤ t`!
          have hind : ∀ k ≤ t, (n - t) ^ k ≤ n.descFactorial k := fun k => by
            induction k with
            | zero => intro _; simp
            | succ k ih =>
              intro hk
              rw [pow_succ, Nat.descFactorial_succ, mul_comm (n - k)]
              exact Nat.mul_le_mul (ih (by omega)) (by omega)
          exact hind b hb
        exact_mod_cast hnat
      -- Multiply `∏ r, (w r).1.factorial` into both sides to cancel factorials!
      have hprod_rat : (∏ r : Fin j, (M_sz.choose (w r).1 : ℝ)) / (∏ r : Fin j, (n.choose (w r).1 : ℝ)) ≤
          (M_sz : ℝ) ^ SW / ((n - t : ℕ) : ℝ) ^ SW := by
        have hfac_prod_pos : 0 < ∏ r : Fin j, ((w r).1.factorial : ℝ) :=
          Finset.prod_pos fun r _ => by exact_mod_cast Nat.factorial_pos (w r).1
        have hnum_le : (∏ r : Fin j, (M_sz.choose (w r).1 : ℝ)) * (∏ r : Fin j, ((w r).1.factorial : ℝ)) ≤ (M_sz : ℝ) ^ SW := by
          rw [← Finset.prod_mul_distrib]
          calc ∏ r : Fin j, (M_sz.choose (w r).1 : ℝ) * ((w r).1.factorial : ℝ)
              ≤ ∏ r : Fin j, (M_sz : ℝ) ^ (w r).1 := by
                gcongr; exact hchoose_ub M_sz (w _).1
            _ = (M_sz : ℝ) ^ SW := by rw [Finset.prod_pow_eq_pow_sum]
        have hden_ge : ((n - t : ℕ) : ℝ) ^ SW ≤ (∏ r : Fin j, (n.choose (w r).1 : ℝ)) * (∏ r : Fin j, ((w r).1.factorial : ℝ)) := by
          rw [← Finset.prod_mul_distrib]
          calc ((n - t : ℕ) : ℝ) ^ SW = ∏ r : Fin j, ((n - t : ℕ) : ℝ) ^ (w r).1 := (Finset.prod_pow_eq_pow_sum _ _ _).symm
            _ ≤ ∏ r : Fin j, (n.choose (w r).1 : ℝ) * ((w r).1.factorial : ℝ) := by
                gcongr; exact hchoose_lb (w _).1 (Nat.lt_succ_iff.mp (w _).2)
        have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) ^ SW := by
          have : 0 < n - t := by omega
          positivity
        rw [div_le_div_iff₀ (hden_r ▸ hFiber_pos) hnt_pos]
        have h1 := mul_le_mul hnum_le hden_ge (by positivity) (by positivity)
        -- `P_num * F * (n-t)^SW ≤ M_sz^SW * (P_den * F)` -> cancel `F > 0`!
        have h2 : (∏ r : Fin j, ((w r).1.factorial : ℝ)) * ((∏ r : Fin j, (M_sz.choose (w r).1 : ℝ)) * ((n - t : ℕ) : ℝ) ^ SW) ≤
            (∏ r : Fin j, ((w r).1.factorial : ℝ)) * ((M_sz : ℝ) ^ SW * (∏ r : Fin j, (n.choose (w r).1 : ℝ))) := by linarith
        exact le_of_mul_le_mul_left h2 hfac_prod_pos
      have hMsz_fac : (M_sz : ℝ) ^ M_sz / (M_sz.factorial : ℝ) ≤ Real.exp (M_sz : ℝ) := by
        have h1 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg M_sz) (M_sz + 1)
        exact (Finset.single_le_sum (f := fun i => (M_sz : ℝ) ^ i / (i.factorial : ℝ))
          (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self M_sz))).trans h1
      have hnM_le : (n.choose M_sz : ℝ) ≤ (n : ℝ) ^ M_sz / (M_sz.factorial : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos M_sz)]
        exact hchoose_ub n M_sz
      -- Combine: `ratio ≤ (n / (n - t))^SW * exp(M_sz) * (M_sz / n)^{r₀}`!
      have hrat_main : (n.choose M_sz : ℝ) * ((∏ r : Fin j, (M_sz.choose (w r).1 : ℝ)) / (∏ r : Fin j, (n.choose (w r).1 : ℝ))) ≤
          Real.exp (-((j * t : ℕ) : ℝ) / 16 * Real.log ((n : ℝ) / ((j * t : ℕ) : ℝ))) := by
        have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - t)
        have hfac_pos : (0 : ℝ) < (M_sz.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M_sz
        have hstep1 : (n.choose M_sz : ℝ) * ((∏ r : Fin j, (M_sz.choose (w r).1 : ℝ)) / (∏ r : Fin j, (n.choose (w r).1 : ℝ))) ≤
            ((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ SW * Real.exp (M_sz : ℝ) * ((M_sz : ℝ) / (n : ℝ)) ^ r₀ := by
          have h1 := mul_le_mul hnM_le hprod_rat (by positivity) (by positivity)
          have hSW_split : SW = M_sz + r₀ := by omega
          have heq : ((n : ℝ) ^ M_sz / (M_sz.factorial : ℝ)) * ((M_sz : ℝ) ^ SW / ((n - t : ℕ) : ℝ) ^ SW) =
              ((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ SW * ((M_sz : ℝ) ^ M_sz / (M_sz.factorial : ℝ)) * ((M_sz : ℝ) / (n : ℝ)) ^ r₀ := by
            rw [div_pow, div_pow, hSW_split, pow_add (M_sz : ℝ), pow_add (n : ℝ)]
            field_simp [ne_of_gt hfac_pos, ne_of_gt hnt_pos, ne_of_gt hn_pos]
          rw [heq] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMsz_fac (by positivity)) (by positivity))
        have hnt_exp : ((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ SW ≤ Real.exp ((SW : ℝ) / 16) := by
          have h2 : (n : ℝ) / ((n - t : ℕ) : ℝ) ≤ 1 + 1 / 16 := by
            rw [div_le_iff₀ hnt_pos]
            have h17 : 16 * n ≤ 17 * (n - t) := by omega
            have h17r : (16 : ℝ) * (n : ℝ) ≤ 17 * ((n - t : ℕ) : ℝ) := by exact_mod_cast h17
            linarith
          have h2e : (1 + 1 / 16 : ℝ) ≤ Real.exp (1 / 16) := by linarith [Real.add_one_le_exp (1 / 16 : ℝ)]
          calc ((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ SW ≤ (Real.exp (1 / 16)) ^ SW := pow_le_pow_left₀ (by positivity) (h2.trans h2e) SW
            _ = Real.exp ((SW : ℝ) / 16) := by rw [← Real.exp_nat_mul]; congr 1; ring
        have hMsz_le_jt : (M_sz : ℝ) / (n : ℝ) ≤ ((j * t : ℕ) : ℝ) / (n : ℝ) := by
          exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : M_sz ≤ j * t)) (le_of_lt hn_pos)
        have hr₀_lb : ((j * t : ℕ) : ℝ) * (3 / 32) ≤ (r₀ : ℝ) := by
          have : (32 : ℝ) ≤ ((j * t : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 32 ≤ j * t)
          linarith
        have hstep2 : ((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ SW * Real.exp (M_sz : ℝ) * ((M_sz : ℝ) / (n : ℝ)) ^ r₀ ≤
            Real.exp ((j * t : ℕ) : ℝ) * (((j * t : ℕ) : ℝ) / (n : ℝ)) ^ r₀ := by
          have h1 : ((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ SW * Real.exp (M_sz : ℝ) ≤ Real.exp ((j * t : ℕ) : ℝ) := by
            calc ((n : ℝ) / ((n - t : ℕ) : ℝ)) ^ SW * Real.exp (M_sz : ℝ)
                ≤ Real.exp ((SW : ℝ) / 16) * Real.exp (M_sz : ℝ) := mul_le_mul_of_nonneg_right hnt_exp (le_of_lt (Real.exp_pos _))
              _ = Real.exp ((SW : ℝ) / 16 + (M_sz : ℝ)) := (Real.exp_add _ _).symm
              _ ≤ Real.exp ((j * t : ℕ) : ℝ) := Real.exp_le_exp.mpr (by
                  have h1 : (SW : ℝ) ≤ ((j * t : ℕ) : ℝ) := by exact_mod_cast hSW_le
                  have hM : (M_sz : ℝ) = (SW : ℝ) - (r₀ : ℝ) := by
                    dsimp [M_sz]; rw [Nat.cast_sub hr₀_le_SW]
                  linarith)
          have h2 : ((M_sz : ℝ) / (n : ℝ)) ^ r₀ ≤ (((j * t : ℕ) : ℝ) / (n : ℝ)) ^ r₀ :=
            pow_le_pow_left₀ (by positivity) hMsz_le_jt r₀
          exact mul_le_mul h1 h2 (by positivity) (le_of_lt (Real.exp_pos _))
        -- `exp(j t) * (j t / n)^{r₀} ≤ exp(-(j t / 16) * log(n / (j t)))` (since `r₀ ≥ (3/32) jt`, `log(n/(jt)) ≥ 32`)!
        refine hstep1.trans (hstep2.trans ?_)
        have hpos : 0 < Real.exp ((j * t : ℕ) : ℝ) * (((j * t : ℕ) : ℝ) / (n : ℝ)) ^ r₀ := by positivity
        rw [← Real.exp_log hpos]
        apply Real.exp_le_exp.mpr
        rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp, Real.log_pow,
          Real.log_div (ne_of_gt hjt_r_pos) (ne_of_gt hn_pos),
          Real.log_div (ne_of_gt hn_pos) (ne_of_gt hjt_r_pos)]
        have hlog32 : 32 ≤ Real.log ((n : ℝ) / ((j * t : ℕ) : ℝ)) := by
          rw [Real.le_log_iff_exp_le (div_pos hn_pos hjt_r_pos), le_div_iff₀ hjt_r_pos]
          have hexp32 : Real.exp 32 ≤ (10 ^ 15 : ℝ) := by
            have h1 : Real.exp 1 < (2.8 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
            have h2 : Real.exp 32 = (Real.exp 1) ^ 32 := by rw [← Real.exp_nat_mul]; norm_num
            rw [h2]
            calc (Real.exp 1) ^ 32 ≤ (2.8 : ℝ) ^ 32 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt h1) 32
              _ ≤ (10 ^ 15 : ℝ) := by norm_num
          have h15 : (10 ^ 15 : ℝ) * ((j * t : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjt
          nlinarith
        have hlog_eq : Real.log ((n : ℝ) / ((j * t : ℕ) : ℝ)) = Real.log (n : ℝ) - Real.log ((j * t : ℕ) : ℝ) :=
          Real.log_div (ne_of_gt hn_pos) (ne_of_gt hjt_r_pos)
        rw [hlog_eq] at hlog32
        have hL_pos : 0 < Real.log (n : ℝ) - Real.log ((j * t : ℕ) : ℝ) := by linarith
        have h1 : ((j * t : ℕ) : ℝ) * (3 / 32) * (Real.log (n : ℝ) - Real.log ((j * t : ℕ) : ℝ)) ≤
            (r₀ : ℝ) * (Real.log (n : ℝ) - Real.log ((j * t : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hr₀_lb hL_pos.le
        have h2 : ((j * t : ℕ) : ℝ) ≤ ((j * t : ℕ) : ℝ) / 32 * (Real.log (n : ℝ) - Real.log ((j * t : ℕ) : ℝ)) := by
          nlinarith [hjt_r_pos, hlog32]
        have hneg : Real.log ((j * t : ℕ) : ℝ) - Real.log (n : ℝ) = -(Real.log (n : ℝ) - Real.log ((j * t : ℕ) : ℝ)) := by ring
        rw [hneg]; nlinarith [h1, h2]
      rw [← mul_div_assoc] at hrat_main
      rw [div_le_iff₀ (hden_r ▸ hFiber_pos)] at hrat_main
      rw [hden_r]
      exact hnum_r.trans hrat_main
    -- Sum `hfiber_bound` over `w ∈ WtSet`!
    have hHigh_part : HighW.card = ∑ w ∈ WtSet, (HighW.filter (fun U => ∀ r : Fin j, hammingWt (U r).1 = (w r).1)).card := by
      have hbi : HighW = WtSet.biUnion (fun w => HighW.filter (fun U => ∀ r : Fin j, hammingWt (U r).1 = (w r).1)) := by
        ext U; simp only [mem_biUnion, WtSet, mem_filter, mem_univ, true_and]
        constructor
        · intro hU
          refine ⟨fun r => ⟨hammingWt (U r).1, Nat.lt_succ_of_le (mem_filter.mp (U r).2).2⟩,
            (mem_filter.mp hU).2, hU, fun _ => rfl⟩
        · rintro ⟨_, _, hU, _⟩; exact hU
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro w₁ _ w₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, mem_filter]
      intro U h1 h2; exact hne (funext fun r => Fin.ext ((h1.2 r).symm.trans (h2.2 r)))
    have hFiber_sum : ∑ w ∈ WtSet, (Fiber w).card ≤ K.card ^ j := by
      have hbi : (WtSet.biUnion Fiber).card = ∑ w ∈ WtSet, (Fiber w).card := by
        rw [Finset.card_biUnion]
        intro w₁ _ w₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, Fiber, mem_filter, mem_univ, true_and]
        intro U h1 h2; exact hne (funext fun r => Fin.ext ((h1 r).symm.trans (h2 r)))
      rw [← hbi]
      calc (WtSet.biUnion Fiber).card ≤ Fintype.card (Fin j → ↥K) := Finset.card_le_univ _
        _ = K.card ^ j := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [div_le_iff₀ (pow_pos hK_pos j)]
    calc (HighW.card : ℝ)
        = ∑ w ∈ WtSet, ((HighW.filter (fun U => ∀ r : Fin j, hammingWt (U r).1 = (w r).1)).card : ℝ) := by
          exact_mod_cast hHigh_part
      _ ≤ ∑ w ∈ WtSet, Real.exp (-((j * t : ℕ) : ℝ) / 16 * Real.log ((n : ℝ) / ((j * t : ℕ) : ℝ))) * ((Fiber w).card : ℝ) :=
          Finset.sum_le_sum hfiber_bound
      _ = Real.exp (-((j * t : ℕ) : ℝ) / 16 * Real.log ((n : ℝ) / ((j * t : ℕ) : ℝ))) * ∑ w ∈ WtSet, ((Fiber w).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp (-((j * t : ℕ) : ℝ) / 16 * Real.log ((n : ℝ) / ((j * t : ℕ) : ℝ))) * (K.card : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hFiber_sum) (le_of_lt (Real.exp_pos _))
  change (Good.card : ℝ) / (K.card : ℝ) ^ j ≤ _
  rw [hGood_split, add_div]; linarith

end SublinearRegime

section CircuitSums

set_option maxHeartbeats 800000 in
/-- **Lemma 4, Circuit Sums (i) & (ii) in Regime (a) (Interior/Plotkin):**
For both `P_j` and `P_j^±`, under the hypotheses of Lemma 4(a):
(i) truncated circuit sum `∑_{j=2}^{d_n - 1} (λ_n^j / (j+1)!) P_j → 0`;
(ii) full circuit sum `∑_{j=2}^{M} (λ_n^j / (j+1)!) P_j → 0` uniformly in `M` when `λ_n ≤ β' B_n` (`β' < 1`). -/
theorem circuit_sums_interior_plotkin (θ₀ : ℝ) (hθ₀ : 0 < θ₀) (hθ₀' : θ₀ < 1 / 2)
    (t : ℕ → ℕ)
    (ht_range : ∀ᶠ n : ℕ in atTop, θ₀ ≤ (t n : ℝ) / (n : ℝ) ∧ (t n : ℝ) / (n : ℝ) < 1 / 2)
    (hnu2 : Tendsto (fun n : ℕ => (n : ℝ) * (1 / 2 - (t n : ℝ) / (n : ℝ)) ^ 2) atTop atTop) :
    (∀ (β η₀ : ℝ), 1 < β → 0 < η₀ →
      ∀ (lam : ℕ → ℝ) (d : ℕ → ℕ),
        (∀ᶠ n : ℕ in atTop,
          let B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
          0 ≤ lam n ∧ lam n ≤ β * B ∧ (d n : ℝ) ≤ β * B ∧
          ∀ j, 2 ≤ j → j < d n → (lam n) ^ j / ((j + 1).factorial : ℝ) ≤ Real.exp ((1 - η₀) * B)) →
        Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 2 (d n), (lam n) ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 2 (d n), (lam n) ^ j / ((j + 1).factorial : ℝ) * binBalancedReturnProb n (t n) j) atTop (nhds 0)) ∧
    (∀ (β' : ℝ), 0 < β' → β' < 1 →
      ∀ (lam : ℕ → ℝ) (M : ℕ → ℕ),
        (∀ᶠ n : ℕ in atTop,
          let B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
          0 ≤ lam n ∧ lam n ≤ β' * B) →
        Tendsto (fun n : ℕ => ∑ j ∈ Finset.Icc 2 (M n), (lam n) ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ => ∑ j ∈ Finset.Icc 2 (M n), (lam n) ^ j / ((j + 1).factorial : ℝ) * binBalancedReturnProb n (t n) j) atTop (nhds 0)) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, hreg⟩ := app_returns_interior_plotkin θ₀ hθ₀ hθ₀' t ht_range hnu2
  -- Helper: `B_n → ∞`!
  have hB_top : Tendsto (fun n : ℕ => -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    filter_upwards [hreg, hnu2.eventually (Filter.eventually_ge_atTop (M / 2))] with n hn hnu
    linarith [hn.1]
  -- Helper: `(log B)^2 / B → 0` and `(log B) * log(1 + β B) / B → 0`!
  have hlog2_B : ∀ (c A : ℝ), 0 < c → ∀ᶠ n : ℕ in atTop,
      let B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
      A * (Real.log B) ^ 2 ≤ c * B := fun c A hc => by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num)
    have h2 := ((h1.comp hB_top).const_mul |A|).eventually (gt_mem_nhds (show |A| * 0 < c by simpa using hc))
    filter_upwards [h2, hB_top.eventually (Filter.eventually_ge_atTop 2)] with n hn hB2
    intro B
    have h3 : A * (Real.log B) ^ 2 ≤ |A| * (Real.log B) ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self A) (sq_nonneg _)
    have h4 : |A| * ((Real.log B) ^ 2 / B) < c := hn
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)] at h4
    linarith
  have hexp_B : ∀ (c ε : ℝ), 0 < c → 0 < ε → ∀ᶠ n : ℕ in atTop,
      let B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
      Real.exp (-c * B) < ε := fun c ε hc hε => by
    have h1 : Tendsto (fun n : ℕ => Real.exp (-c * (-Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) hB_top)
    exact h1.eventually (gt_mem_nhds hε)
  -- Common short-range bound for `2 ≤ j < j₀`: `∑_{2 ≤ j < j₀} (β B)^j / (j+1)! * (2 exp(-c₀ B + C₀ (log B)^2)) → 0`!
  have hshort_vanish : ∀ (β ε : ℝ), 0 < β → 0 < ε → ∀ᶠ n : ℕ in atTop,
      let B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
      ∀ j₀ : ℕ, (j₀ : ℝ) ≤ C₀ * Real.log B →
        (j₀ : ℝ) * (1 + β * B) ^ j₀ * (2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2)) < ε := by
    intro β ε hβ hε
    filter_upwards [hB_top.eventually (Filter.eventually_ge_atTop (max 10 (1 + β))),
      hlog2_B (c₀ / 2) (4 * C₀ + 10) (by positivity),
      hexp_B (c₀ / 2) ε (by positivity) hε] with n hB hdom hexp
    intro B j₀ hj₀
    have hB10 : 10 ≤ B := le_trans (le_max_left _ _) hB
    have hBβ : 1 + β ≤ B := le_trans (le_max_right _ _) hB
    have hlogB1 : 1 ≤ Real.log B := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact le_of_lt (lt_trans Real.exp_one_lt_d9 (by linarith))
    by_cases hj0 : j₀ = 0
    · subst hj0; simp; exact hε
    · have hj₀_pos : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
      have hpos : 0 < (j₀ : ℝ) * (1 + β * B) ^ j₀ * (2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2)) := by positivity
      calc (j₀ : ℝ) * (1 + β * B) ^ j₀ * (2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2))
          = Real.exp (Real.log ((j₀ : ℝ) * (1 + β * B) ^ j₀ * (2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2)))) :=
            (Real.exp_log hpos).symm
        _ ≤ Real.exp (-(c₀ / 2) * B) := by
            apply Real.exp_le_exp.mpr
            rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
              Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
            have hlog_j0 : Real.log (j₀ : ℝ) ≤ (j₀ : ℝ) := le_trans (Real.log_le_sub_one_of_pos hj₀_pos) (by linarith)
            have hlog_1βB : Real.log (1 + β * B) ≤ 2 * Real.log B := by
              have h1 : 1 + β * B ≤ B ^ 2 := by nlinarith
              calc Real.log (1 + β * B) ≤ Real.log (B ^ 2) := Real.log_le_log (by positivity) h1
                _ = 2 * Real.log B := by rw [Real.log_pow]; push_cast; rfl
            have hlog2 : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
            have hsq : Real.log B ≤ (Real.log B) ^ 2 := by nlinarith
            have hsq1 : 1 ≤ (Real.log B) ^ 2 := by nlinarith
            nlinarith [hj₀, hlog_j0, hlog_1βB, hlog2, hdom, hsq, hsq1, hC₀]
        _ < ε := hexp
  constructor
  · -- Part (i): truncated circuit sum `∑_{j=2}^{d n - 1}`!
    intro β η₀ hβ hη₀ lam d hhyp
    -- Prove both unbalanced and balanced by proving the stronger balanced upper bound (since `P_j ≤ P_j^±` up to factor 2)!
    have hboth : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        (∑ j ∈ Finset.Ico 2 (d n), (lam n) ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j) < ε ∧
        (∑ j ∈ Finset.Ico 2 (d n), (lam n) ^ j / ((j + 1).factorial : ℝ) * binBalancedReturnProb n (t n) j) < ε := by
      intro ε hε
      filter_upwards [hreg, hhyp, hshort_vanish β (ε / 2) (by linarith) (by positivity),
        hB_top.eventually (Filter.eventually_ge_atTop (max 10 β)),
        hlog2_B (η₀ / 2) (C₀ + 10) (by positivity),
        hexp_B (η₀ / 2) (ε / 2) (by positivity) (by positivity)] with n hn hh hshort hB10 hdom hexp
      set B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
      rcases hn with ⟨_, _, j₀, _, hj₀_le, hP_short, hP_long⟩
      rcases hh with ⟨hlam0, hlam_le, hd_le, hterm_le⟩
      have hB_ge10 : 10 ≤ B := le_trans (le_max_left _ _) hB10
      have hB_geβ : β ≤ B := le_trans (le_max_right _ _) hB10
      have hlogB1 : 1 ≤ Real.log B := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        exact le_of_lt (lt_trans Real.exp_one_lt_d9 (by linarith))
      -- Bound for any `f : ℕ → ℝ` satisfying the `j < j₀` and `j ≥ j₀` bounds with factor `2`:
      have hgen : ∀ (f : ℕ → ℝ),
          (∀ j, 2 ≤ j → j < j₀ → f j ≤ 2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2)) →
          (∀ j, j₀ ≤ j → f j ≤ 2 * Real.exp (-B + C₀ * (Real.log B) ^ 2)) →
          ∑ j ∈ Finset.Ico 2 (d n), (lam n) ^ j / ((j + 1).factorial : ℝ) * f j < ε := by
        intro f hf1 hf2
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 2 (d n)) (fun j => j < j₀)]
        have hpart1 : ∑ j ∈ (Finset.Ico 2 (d n)).filter (fun j => j < j₀),
            (lam n) ^ j / ((j + 1).factorial : ℝ) * f j < ε / 2 := by
          have hcard : (((Finset.Ico 2 (d n)).filter (fun j => j < j₀)).card : ℝ) ≤ (j₀ : ℝ) := by
            have hsub : (Finset.Ico 2 (d n)).filter (fun j => j < j₀) ⊆ range j₀ := fun j hj => mem_range.mpr (mem_filter.mp hj).2
            exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range j₀)
          have hterm : ∀ j ∈ (Finset.Ico 2 (d n)).filter (fun j => j < j₀),
              (lam n) ^ j / ((j + 1).factorial : ℝ) * f j ≤
              (1 + β * B) ^ j₀ * (2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2)) := by
            intro j hj
            have hj2 : 2 ≤ j := (Finset.mem_Ico.mp (mem_filter.mp hj).1).1
            have hjj0 : j < j₀ := (mem_filter.mp hj).2
            have h1 : (lam n) ^ j / ((j + 1).factorial : ℝ) ≤ (1 + β * B) ^ j₀ := by
              have hfac1 : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + 1)
              calc (lam n) ^ j / ((j + 1).factorial : ℝ) ≤ (lam n) ^ j := div_le_self (pow_nonneg hlam0 j) hfac1
                _ ≤ (1 + β * B) ^ j := pow_le_pow_left₀ hlam0 (by linarith) j
                _ ≤ (1 + β * B) ^ j₀ := pow_le_pow_right₀ (by nlinarith) (le_of_lt hjj0)
            have h2 := hf1 j hj2 hjj0
            have hcoef_nn : 0 ≤ (lam n) ^ j / ((j + 1).factorial : ℝ) := by positivity
            calc (lam n) ^ j / ((j + 1).factorial : ℝ) * f j
                ≤ (lam n) ^ j / ((j + 1).factorial : ℝ) * (2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2)) :=
                  mul_le_mul_of_nonneg_left h2 hcoef_nn
              _ ≤ (1 + β * B) ^ j₀ * (2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2)) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
          calc _ ≤ ∑ _j ∈ (Finset.Ico 2 (d n)).filter (fun j => j < j₀),
                ((1 + β * B) ^ j₀ * (2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2))) := Finset.sum_le_sum hterm
            _ = (((Finset.Ico 2 (d n)).filter (fun j => j < j₀)).card : ℝ) *
                ((1 + β * B) ^ j₀ * (2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (j₀ : ℝ) * (1 + β * B) ^ j₀ * (2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2)) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
            _ < ε / 2 := hshort j₀ hj₀_le
        have hpart2 : ∑ j ∈ (Finset.Ico 2 (d n)).filter (fun j => ¬ j < j₀),
            (lam n) ^ j / ((j + 1).factorial : ℝ) * f j < ε / 2 := by
          have hcard : (((Finset.Ico 2 (d n)).filter (fun j => ¬ j < j₀)).card : ℝ) ≤ β * B := by
            have h1 : ((Finset.Ico 2 (d n)).filter (fun j => ¬ j < j₀)).card ≤ d n :=
              (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
            exact le_trans (by exact_mod_cast h1) hd_le
          have hterm : ∀ j ∈ (Finset.Ico 2 (d n)).filter (fun j => ¬ j < j₀),
              (lam n) ^ j / ((j + 1).factorial : ℝ) * f j ≤ 2 * Real.exp (-η₀ * B + C₀ * (Real.log B) ^ 2) := by
            intro j hj
            have hIco := Finset.mem_Ico.mp (mem_filter.mp hj).1
            have hge : j₀ ≤ j := not_lt.mp (mem_filter.mp hj).2
            have h1 := hterm_le j hIco.1 hIco.2
            have h2 := hf2 j hge
            calc (lam n) ^ j / ((j + 1).factorial : ℝ) * f j
                ≤ (lam n) ^ j / ((j + 1).factorial : ℝ) * (2 * Real.exp (-B + C₀ * (Real.log B) ^ 2)) :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
              _ ≤ Real.exp ((1 - η₀) * B) * (2 * Real.exp (-B + C₀ * (Real.log B) ^ 2)) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = 2 * Real.exp (-η₀ * B + C₀ * (Real.log B) ^ 2) := by
                  rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Real.exp_add]; congr 2; ring
          calc _ ≤ (((Finset.Ico 2 (d n)).filter (fun j => ¬ j < j₀)).card : ℝ) *
                (2 * Real.exp (-η₀ * B + C₀ * (Real.log B) ^ 2)) := by
                calc _ ≤ ∑ _j ∈ (Finset.Ico 2 (d n)).filter (fun j => ¬ j < j₀),
                      (2 * Real.exp (-η₀ * B + C₀ * (Real.log B) ^ 2)) := Finset.sum_le_sum hterm
                  _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (β * B) * (2 * Real.exp (-η₀ * B + C₀ * (Real.log B) ^ 2)) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ ≤ Real.exp (-(η₀ / 2) * B) := by
                have hpos : 0 < (β * B) * (2 * Real.exp (-η₀ * B + C₀ * (Real.log B) ^ 2)) := by positivity
                rw [← Real.exp_log hpos]
                apply Real.exp_le_exp.mpr
                rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
                have hlogβB : Real.log (β * B) ≤ 2 * Real.log B := by
                  have h1 : β * B ≤ B ^ 2 := by nlinarith
                  calc Real.log (β * B) ≤ Real.log (B ^ 2) := Real.log_le_log (by positivity) h1
                    _ = 2 * Real.log B := by rw [Real.log_pow]; push_cast; rfl
                have hlog2 : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
                have hsq : Real.log B ≤ (Real.log B) ^ 2 := by nlinarith
                have hsq1 : 1 ≤ (Real.log B) ^ 2 := by nlinarith
                nlinarith [hlogβB, hlog2, hdom, hsq, hsq1]
            _ < ε / 2 := hexp
        linarith
      refine ⟨hgen (fun j => binReturnProb n (t n) j)
        (fun j hj2 hlt => (hP_short j hj2 hlt).1.trans (by linarith [Real.exp_pos (-c₀ * B + C₀ * (Real.log B) ^ 2)]))
        (fun j hge => (hP_long j hge).1.trans (by linarith [Real.exp_pos (-B + C₀ * (Real.log B) ^ 2)])),
        hgen (fun j => binBalancedReturnProb n (t n) j)
        (fun j hj2 hlt => (hP_short j hj2 hlt).2)
        (fun j hge => (hP_long j hge).2.trans_eq (by
          rw [show -(B - Real.log 2) + C₀ * (Real.log B) ^ 2 = Real.log 2 + (-B + C₀ * (Real.log B) ^ 2) by ring,
            Real.exp_add, Real.exp_log (by norm_num)]))⟩
    constructor
    · rw [Metric.tendsto_atTop]; intro ε hε; rw [← Filter.eventually_atTop]
      filter_upwards [hboth ε hε, hhyp] with n hn hh
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ =>
        mul_nonneg (div_nonneg (pow_nonneg hh.1 j) (Nat.cast_nonneg _)) (by
          have ha_nn : 0 ≤ ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n := by positivity
          exact ha_nn.trans ((binary_radial_monotonicity n (t n)).2.2 j)))]
      exact hn.1
    · rw [Metric.tendsto_atTop]; intro ε hε; rw [← Filter.eventually_atTop]
      filter_upwards [hboth ε hε, hhyp] with n hn hh
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ =>
        mul_nonneg (div_nonneg (pow_nonneg hh.1 j) (Nat.cast_nonneg _)) (by
          unfold binBalancedReturnProb subsetReturnProb; positivity))]
      exact hn.2
  · -- Part (ii): full circuit sum `∑_{j=2}^{M n}` for `lam n ≤ β' * B` (`β' < 1`)!
    intro β' hβ'0 hβ'1 lam M hhyp
    have hboth : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        (∑ j ∈ Finset.Icc 2 (M n), (lam n) ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j) < ε ∧
        (∑ j ∈ Finset.Icc 2 (M n), (lam n) ^ j / ((j + 1).factorial : ℝ) * binBalancedReturnProb n (t n) j) < ε := by
      intro ε hε
      filter_upwards [hreg, hhyp, hshort_vanish β' (ε / 2) hβ'0 (by positivity),
        hB_top.eventually (Filter.eventually_ge_atTop 10),
        hlog2_B ((1 - β') / 2) (C₀ + 2) (by linarith),
        hexp_B ((1 - β') / 2) (ε / 2) (by linarith) (by positivity)] with n hn hh hshort hB10 hdom hexp
      set B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
      rcases hn with ⟨_, _, j₀, _, hj₀_le, hP_short, hP_long⟩
      rcases hh with ⟨hlam0, hlam_le⟩
      have hlogB1 : 1 ≤ Real.log B := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        exact le_of_lt (lt_trans Real.exp_one_lt_d9 (by linarith))
      have hgen : ∀ (f : ℕ → ℝ),
          (∀ j, 2 ≤ j → j < j₀ → f j ≤ 2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2)) →
          (∀ j, j₀ ≤ j → f j ≤ 2 * Real.exp (-B + C₀ * (Real.log B) ^ 2)) →
          ∑ j ∈ Finset.Icc 2 (M n), (lam n) ^ j / ((j + 1).factorial : ℝ) * f j < ε := by
        intro f hf1 hf2
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 (M n)) (fun j => j < j₀)]
        have hpart1 : ∑ j ∈ (Finset.Icc 2 (M n)).filter (fun j => j < j₀),
            (lam n) ^ j / ((j + 1).factorial : ℝ) * f j < ε / 2 := by
          have hcard : (((Finset.Icc 2 (M n)).filter (fun j => j < j₀)).card : ℝ) ≤ (j₀ : ℝ) := by
            have hsub : (Finset.Icc 2 (M n)).filter (fun j => j < j₀) ⊆ range j₀ := fun j hj => mem_range.mpr (mem_filter.mp hj).2
            exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range j₀)
          have hterm : ∀ j ∈ (Finset.Icc 2 (M n)).filter (fun j => j < j₀),
              (lam n) ^ j / ((j + 1).factorial : ℝ) * f j ≤
              (1 + β' * B) ^ j₀ * (2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2)) := by
            intro j hj
            have hj2 : 2 ≤ j := (Finset.mem_Icc.mp (mem_filter.mp hj).1).1
            have hjj0 : j < j₀ := (mem_filter.mp hj).2
            have h1 : (lam n) ^ j / ((j + 1).factorial : ℝ) ≤ (1 + β' * B) ^ j₀ := by
              have hfac1 : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + 1)
              calc (lam n) ^ j / ((j + 1).factorial : ℝ) ≤ (lam n) ^ j := div_le_self (pow_nonneg hlam0 j) hfac1
                _ ≤ (1 + β' * B) ^ j := pow_le_pow_left₀ hlam0 (by linarith) j
                _ ≤ (1 + β' * B) ^ j₀ := pow_le_pow_right₀ (by nlinarith) (le_of_lt hjj0)
            calc (lam n) ^ j / ((j + 1).factorial : ℝ) * f j
                ≤ (lam n) ^ j / ((j + 1).factorial : ℝ) * (2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2)) :=
                  mul_le_mul_of_nonneg_left (hf1 j hj2 hjj0) (by positivity)
              _ ≤ (1 + β' * B) ^ j₀ * (2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2)) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
          calc _ ≤ (((Finset.Icc 2 (M n)).filter (fun j => j < j₀)).card : ℝ) *
                ((1 + β' * B) ^ j₀ * (2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2))) := by
                calc _ ≤ ∑ _j ∈ (Finset.Icc 2 (M n)).filter (fun j => j < j₀), _ := Finset.sum_le_sum hterm
                  _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (j₀ : ℝ) * (1 + β' * B) ^ j₀ * (2 * Real.exp (-c₀ * B + C₀ * (Real.log B) ^ 2)) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
            _ < ε / 2 := hshort j₀ hj₀_le
        have hpart2 : ∑ j ∈ (Finset.Icc 2 (M n)).filter (fun j => ¬ j < j₀),
            (lam n) ^ j / ((j + 1).factorial : ℝ) * f j < ε / 2 := by
          calc ∑ j ∈ (Finset.Icc 2 (M n)).filter (fun j => ¬ j < j₀),
                (lam n) ^ j / ((j + 1).factorial : ℝ) * f j
              ≤ ∑ j ∈ (Finset.Icc 2 (M n)).filter (fun j => ¬ j < j₀),
                (lam n) ^ j / (j.factorial : ℝ) * (2 * Real.exp (-B + C₀ * (Real.log B) ^ 2)) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hge : j₀ ≤ j := not_lt.mp (mem_filter.mp hj).2
                have h1 : (lam n) ^ j / ((j + 1).factorial : ℝ) ≤ (lam n) ^ j / (j.factorial : ℝ) :=
                  div_le_div_of_nonneg_left (pow_nonneg hlam0 j) (by exact_mod_cast Nat.factorial_pos j)
                    (by exact_mod_cast Nat.factorial_le (by omega))
                calc (lam n) ^ j / ((j + 1).factorial : ℝ) * f j
                    ≤ (lam n) ^ j / ((j + 1).factorial : ℝ) * (2 * Real.exp (-B + C₀ * (Real.log B) ^ 2)) :=
                      mul_le_mul_of_nonneg_left (hf2 j hge) (by positivity)
                  _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (∑ j ∈ (Finset.Icc 2 (M n)).filter (fun j => ¬ j < j₀), (lam n) ^ j / (j.factorial : ℝ)) *
                (2 * Real.exp (-B + C₀ * (Real.log B) ^ 2)) := (Finset.sum_mul _ _ _).symm
            _ ≤ Real.exp (lam n) * (2 * Real.exp (-B + C₀ * (Real.log B) ^ 2)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hsub : (Finset.Icc 2 (M n)).filter (fun j => ¬ j < j₀) ⊆ range (M n + 1) := fun j hj =>
                  mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (mem_filter.mp hj).1).2)
                exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
                  (Real.sum_le_exp_of_nonneg hlam0 (M n + 1))
            _ ≤ Real.exp (β' * B) * (2 * Real.exp (-B + C₀ * (Real.log B) ^ 2)) :=
                mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlam_le) (by positivity)
            _ = 2 * Real.exp (-(1 - β') * B + C₀ * (Real.log B) ^ 2) := by
                rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ Real.exp (-((1 - β') / 2) * B) := by
                have h2 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
                have hsq1 : 1 ≤ (Real.log B) ^ 2 := by nlinarith
                calc 2 * Real.exp (-(1 - β') * B + C₀ * (Real.log B) ^ 2)
                    ≤ Real.exp 1 * Real.exp (-(1 - β') * B + C₀ * (Real.log B) ^ 2) :=
                      mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos _))
                  _ = Real.exp (1 - (1 - β') * B + C₀ * (Real.log B) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
                  _ ≤ Real.exp (-((1 - β') / 2) * B) := Real.exp_le_exp.mpr (by nlinarith [hdom, hsq1])
            _ < ε / 2 := hexp
        linarith
      refine ⟨hgen (fun j => binReturnProb n (t n) j)
        (fun j hj2 hlt => (hP_short j hj2 hlt).1.trans (by linarith [Real.exp_pos (-c₀ * B + C₀ * (Real.log B) ^ 2)]))
        (fun j hge => (hP_long j hge).1.trans (by linarith [Real.exp_pos (-B + C₀ * (Real.log B) ^ 2)])),
        hgen (fun j => binBalancedReturnProb n (t n) j)
        (fun j hj2 hlt => (hP_short j hj2 hlt).2)
        (fun j hge => (hP_long j hge).2.trans_eq (by
          rw [show -(B - Real.log 2) + C₀ * (Real.log B) ^ 2 = Real.log 2 + (-B + C₀ * (Real.log B) ^ 2) by ring,
            Real.exp_add, Real.exp_log (by norm_num)]))⟩
    constructor
    · rw [Metric.tendsto_atTop]; intro ε hε; rw [← Filter.eventually_atTop]
      filter_upwards [hboth ε hε, hhyp] with n hn hh
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ =>
        mul_nonneg (div_nonneg (pow_nonneg hh.1 j) (Nat.cast_nonneg _)) (by
          have ha_nn : 0 ≤ ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n := by positivity
          exact ha_nn.trans ((binary_radial_monotonicity n (t n)).2.2 j)))]
      exact hn.1
    · rw [Metric.tendsto_atTop]; intro ε hε; rw [← Filter.eventually_atTop]
      filter_upwards [hboth ε hε, hhyp] with n hn hh
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ =>
        mul_nonneg (div_nonneg (pow_nonneg hh.1 j) (Nat.cast_nonneg _)) (by
          unfold binBalancedReturnProb subsetReturnProb; positivity))]
      exact hn.2

/-- Elementary Stirling bound for sublinear circuit sums: for `x > 0` and `0 < k ≤ u < x`,
`x^k / k! ≤ exp(u * (1 + log(x / u)))`. -/
private lemma sublin_pow_div_fac_le_exp {x u : ℝ} {k : ℕ}
    (hk : 0 < k) (hku : (k : ℝ) ≤ u) (hux : u < x) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp (u * (1 + Real.log (x / u))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hku
  have hx_pos : 0 < x := lt_trans hu_pos hux
  have hfac : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    (Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg (le_of_lt hk_pos) (k + 1))
  have hstep1 : x ^ k / (k.factorial : ℝ) ≤ Real.exp ((k : ℝ) * (1 + Real.log (x / (k : ℝ)))) := by
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [show x ^ k / (k.factorial : ℝ) = ((k : ℝ) ^ k / (k.factorial : ℝ)) * (x / (k : ℝ)) ^ k by
      rw [div_pow]; field_simp [ne_of_gt hk_pos, ne_of_gt hfac_pos]]
    rw [show Real.exp ((k : ℝ) * (1 + Real.log (x / (k : ℝ)))) = Real.exp (k : ℝ) * (x / (k : ℝ)) ^ k by
      rw [mul_add, mul_one, Real.exp_add, Real.exp_nat_mul, Real.exp_log (div_pos hx_pos hk_pos)]]
    exact mul_le_mul_of_nonneg_right hfac (pow_nonneg (le_of_lt (div_pos hx_pos hk_pos)) k)
  have hmono : (k : ℝ) * (1 + Real.log (x / (k : ℝ))) ≤ u * (1 + Real.log (x / u)) := by
    rcases eq_or_lt_of_le hku with rfl | hlt
    · exact le_rfl
    · let f : ℝ → ℝ := fun t => t * (1 + Real.log (x / t))
      have hderiv : ∀ t ∈ Set.Icc (k : ℝ) u, HasDerivAt f (Real.log (x / t)) t := by
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hk_pos ht.1
        have heq : f =ᶠ[nhds t] (fun s => s * (1 + Real.log x - Real.log s)) := by
          filter_upwards [IsOpen.mem_nhds (isOpen_Ioi (a := (0 : ℝ))) ht0] with s hs
          dsimp [f]; rw [Real.log_div (ne_of_gt hx_pos) (ne_of_gt hs)]; ring
        have hd1 : HasDerivAt (fun s => 1 + Real.log x - Real.log s) (-t⁻¹) t := by
          have := (hasDerivAt_const t (1 + Real.log x)).sub (Real.hasDerivAt_log (ne_of_gt ht0))
          rw [zero_sub] at this; exact this
        have hd3 := ((hasDerivAt_id t).mul hd1).congr_of_eventuallyEq heq
        convert hd3 using 1
        simp only [id_eq, one_mul]; rw [Real.log_div (ne_of_gt hx_pos) (ne_of_gt ht0)]
        field_simp [ne_of_gt ht0]; ring
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => Real.log (x / t)) hlt
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      have hlog_nn : 0 ≤ Real.log (x / c) :=
        Real.log_nonneg ((one_le_div (lt_trans hk_pos hc.1)).mpr (le_of_lt (lt_trans hc.2 hux)))
      rw [hslope, div_nonneg_iff] at hlog_nn
      rcases hlog_nn with ⟨h1, _⟩ | ⟨_, h2⟩ <;> dsimp [f] at * <;> linarith
  exact hstep1.trans (Real.exp_le_exp.mpr hmono)

private lemma tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun x : ℝ => x * Real.log x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (1 / 2) ((ε / 4) ^ 2), lt_min (by norm_num) (by positivity), fun x hx hdist => ?_⟩
  have hx0 : 0 < x := hx
  rw [Real.dist_eq, sub_zero, abs_of_pos hx0] at hdist
  have hx_lt1 : x < 1 / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hx_lt_eps : x < (ε / 4) ^ 2 := lt_of_lt_of_le hdist (min_le_right _ _)
  have hsqx_lt : Real.sqrt x < ε / 4 := by
    calc Real.sqrt x < Real.sqrt ((ε / 4) ^ 2) := Real.sqrt_lt_sqrt hx0.le hx_lt_eps
      _ = ε / 4 := Real.sqrt_sq (by linarith)
  have hlog_neg : Real.log x < 0 := Real.log_neg hx0 (by linarith)
  have hlog_lb : -(2 / Real.sqrt x) ≤ Real.log x := by
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have h1 : Real.log (1 / Real.sqrt x) ≤ 1 / Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr hsq_pos)
    have h2 : Real.log (1 / Real.sqrt x) = -Real.log x / 2 := by
      rw [Real.log_div one_ne_zero hsq_pos.ne', Real.log_one, zero_sub, Real.log_sqrt hx0.le]; ring
    have h3 : 2 * (1 / Real.sqrt x) = 2 / Real.sqrt x := by ring
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_neg (mul_neg_of_pos_of_neg hx0 hlog_neg)]
  have hmul : -x * Real.log x ≤ 2 * Real.sqrt x := by
    have h1 := mul_le_mul_of_nonneg_left (neg_le_neg hlog_lb) hx0.le
    have h2 : x * (2 / Real.sqrt x) = 2 * Real.sqrt x := by
      have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      rw [mul_div_assoc', div_eq_iff hsq_pos.ne', mul_assoc, Real.mul_self_sqrt hx0.le]; ring
    linarith
  linarith

set_option maxHeartbeats 2000000 in
/-- **Lemma 4, Circuit Sums (i) & (ii) in Regime (b) (Diverging sublinear regime):**
If `t_n → ∞` and `t_n / n → 0`, then `B_n / n → log 2`, and for both `P_j` and `P_j^±`:
(i) truncated circuit sum `∑_{j=2}^{d_n - 1} (λ_n^j / (j+1)!) P_j → 0`;
(ii) full circuit sum `∑_{j=2}^{M_n} (λ_n^j / (j+1)!) P_j → 0` when `λ_n ≤ β' B_n` (`β' < 1`). -/
theorem circuit_sums_sublinear (t : ℕ → ℕ)
    (ht_top : Tendsto (fun n : ℕ => (t n : ℝ)) atTop atTop)
    (ht_zero : Tendsto (fun n : ℕ => (t n : ℝ) / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => (-Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)) / (n : ℝ))
      atTop (nhds (Real.log 2)) ∧
    (∀ (β η₀ : ℝ), 1 < β → 0 < η₀ →
      ∀ (lam : ℕ → ℝ) (d : ℕ → ℕ),
        (∀ᶠ n : ℕ in atTop,
          let B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
          0 ≤ lam n ∧ lam n ≤ β * B ∧ (d n : ℝ) ≤ β * B ∧
          ∀ j, 2 ≤ j → j < d n → (lam n) ^ j / ((j + 1).factorial : ℝ) ≤ Real.exp ((1 - η₀) * B)) →
        Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 2 (d n), (lam n) ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 2 (d n), (lam n) ^ j / ((j + 1).factorial : ℝ) * binBalancedReturnProb n (t n) j) atTop (nhds 0)) ∧
    (∀ (β' : ℝ), 0 < β' → β' < 1 →
      ∀ (lam : ℕ → ℝ) (M : ℕ → ℕ),
        (∀ᶠ n : ℕ in atTop,
          let B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
          0 ≤ lam n ∧ lam n ≤ β' * B) →
        Tendsto (fun n : ℕ => ∑ j ∈ Finset.Icc 2 (M n), (lam n) ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j) atTop (nhds 0) ∧
        Tendsto (fun n : ℕ => ∑ j ∈ Finset.Icc 2 (M n), (lam n) ^ j / ((j + 1).factorial : ℝ) * binBalancedReturnProb n (t n) j) atTop (nhds 0)) := by
  -- Step 1: Prove `B_n / n → log 2` (since `n (log 2 - H_e(t/n)) ≤ B_n ≤ n log 2` and `H_e(θ) → 0` as `θ → 0⁺`)!
  have hB_lim : Tendsto (fun n : ℕ => (-Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)) / (n : ℝ))
      atTop (nhds (Real.log 2)) := by
    have hH0 : Tendsto (fun n : ℕ => binEntNat ((t n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
      -- `binEntNat θ = -θ log θ - (1 - θ) log (1 - θ) → 0` as `θ → 0⁺`!
      have h1 : Tendsto (fun x : ℝ => x * Real.log x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_mul_log_nhdsGT_zero
      have hθ_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (t n : ℝ) / (n : ℝ) := by
        filter_upwards [ht_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)), eventually_ge_atTop 1] with n ht1 hn1
        exact div_pos (by linarith) (by positivity)
      have hθ_nhds : Tendsto (fun n : ℕ => (t n : ℝ) / (n : ℝ)) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_zero hθ_pos
      have hp1 : Tendsto (fun n : ℕ => -((t n : ℝ) / (n : ℝ)) * Real.log ((t n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
        simpa [neg_mul] using (h1.comp hθ_nhds).neg
      have hp2 : Tendsto (fun n : ℕ => (1 - (t n : ℝ) / (n : ℝ)) * Real.log (1 - (t n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
        have hsub : Tendsto (fun n : ℕ => 1 - (t n : ℝ) / (n : ℝ)) atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub ht_zero
        have hlog : Tendsto (fun n : ℕ => Real.log (1 - (t n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
          have hc := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hsub
          rw [Real.log_one] at hc
          exact hc
        simpa using hsub.mul hlog
      simpa [binEntNat] using hp1.sub hp2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds.sub hH0 |> fun h => by simpa using h)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [ht_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
        ht_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        eventually_ge_atTop 4] with n ht1 hθ4 hn4
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have ht0 : 0 < t n := by exact_mod_cast (show (0 : ℝ) < (t n : ℝ) by linarith)
      have ht2 : 2 * t n ≤ n := by
        have h : (t n : ℝ) / (n : ℝ) < 1 / 4 := hθ4
        rw [div_lt_iff₀ hn_pos] at h
        exact_mod_cast (show (2 : ℝ) * (t n : ℝ) ≤ (n : ℝ) by linarith)
      have hK_pos : (0 : ℝ) < (hammingBall (ZMod 2) n (t n)).card := by
        exact_mod_cast card_hammingBall_pos (F := ZMod 2) n (t n)
      have hK_ub := card_binHammingBall_le_exp_ent n (t n) ht0 ht2
      have hlogK : Real.log ((hammingBall (ZMod 2) n (t n)).card : ℝ) ≤ (n : ℝ) * binEntNat ((t n : ℝ) / (n : ℝ)) := by
        have := Real.log_le_log hK_pos hK_ub; rwa [Real.log_exp] at this
      rw [Real.log_div (ne_of_gt hK_pos) (by positivity), Real.log_pow, le_div_iff₀ hn_pos]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hK_ge1 : (1 : ℝ) ≤ (hammingBall (ZMod 2) n (t n)).card := by
        exact_mod_cast card_hammingBall_pos (F := ZMod 2) n (t n)
      rw [Real.log_div (by linarith) (by positivity), Real.log_pow, div_le_iff₀ hn_pos]
      linarith [Real.log_nonneg hK_ge1]
  -- Shared short-range (`10^15 * j * t ≤ n`) and mid-range (`n < 10^15 * j * t`, `j ≤ γ n`) vanish lemmas!
  -- Constants: `η = 1 / 10^15`, `b = 1 / 10240`, `c₁ = (log 2 - log(1 + exp(-b * η))) / 2 > 0`!
  let η : ℝ := 1 / (10 ^ 15 : ℝ)
  let b : ℝ := 1 / 10240
  have hbη_pos : 0 < b * η := by dsimp [b, η]; positivity
  have h1exp_lt2 : 1 + Real.exp (-b * η) < 2 := by
    have : Real.exp (-b * η) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  let c₁ : ℝ := (Real.log 2 - Real.log (1 + Real.exp (-b * η))) / 2
  have hc₁_pos : 0 < c₁ := by
    dsimp [c₁]
    have hlt : Real.log (1 + Real.exp (-b * η)) < Real.log 2 :=
      Real.log_lt_log (by positivity) h1exp_lt2
    exact div_pos (sub_pos.mpr hlt) two_pos
  -- Helper: for any `β > 0`, pick `γ ∈ (0, β)` with `γ * (1 + log (β / γ)) < c₁ / 4`!
  have hex_gamma : ∀ β > 0, ∃ γ > 0, γ < β ∧ γ * (1 + Real.log (β / γ)) < c₁ / 4 := by
    intro β hβ
    have hlim : Tendsto (fun x : ℝ => x * (1 + Real.log (β / x))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => x * Real.log x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_mul_log_nhdsGT_zero
      have h2 : Tendsto (fun x : ℝ => x * (1 + Real.log β) - x * Real.log x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.mul continuousAt_const)).sub h1
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Real.log_div (ne_of_gt hβ) (ne_of_gt hx)]; ring
    have hev := (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c₁ / 4))).and
      (nhdsWithin_le_nhds (Iio_mem_nhds hβ))
    rcases (hev.and self_mem_nhdsWithin).exists with ⟨γ, ⟨hγ1, hγ2⟩, hγ0⟩
    exact ⟨γ, hγ0, hγ2, hγ1⟩
  -- Short + Mid range bound for any `β > 0`, `γ` from `hex_gamma`, `lam n ≤ β * B_n`:
  have hshort_mid : ∀ (β : ℝ), 0 < β → ∃ γ > 0, γ < β ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        let B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
        ∀ (S : Finset ℕ), (∀ j ∈ S, 2 ≤ j ∧ (j : ℝ) ≤ γ * (n : ℝ)) →
          ∀ l : ℝ, 0 ≤ l → l ≤ β * B →
            (∑ j ∈ S, l ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j) < ε ∧
            (∑ j ∈ S, l ^ j / ((j + 1).factorial : ℝ) * binBalancedReturnProb n (t n) j) < ε := by
    intro β hβ
    obtain ⟨γ, hγ0, hγβ, hγ_small⟩ := hex_gamma β hβ
    refine ⟨γ, hγ0, hγβ, fun ε hε => ?_⟩
    -- Eventually: `t n ≥ max 16 (64 * (2 + |log β|))`, `256 * t n ≤ n`, `B_n ≥ (log 2 - c₁ / 2) * n`,
    -- `log(t n) ≤ t n / 4`, `4 * exp(-t n) < ε / 2`, `2 * n * exp(-(c₁ / 4) * n) < ε / 2`!
    have hlogt_le : ∀ᶠ n : ℕ in atTop, Real.log (t n : ℝ) ≤ (t n : ℝ) / 4 := by
      filter_upwards [ht_top.eventually (Filter.eventually_ge_atTop (16 : ℝ))] with n ht16
      have h1 : Real.log ((t n : ℝ) / 8) ≤ (t n : ℝ) / 8 - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have h2 : Real.log (t n : ℝ) = Real.log ((t n : ℝ) / 8) + Real.log 8 := by
        rw [← Real.log_mul (by linarith) (by norm_num), div_mul_cancel₀ _ (by norm_num)]
      have h8 : Real.log (8 : ℝ) ≤ 3 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast
        linarith [Real.log_two_lt_d9]
      linarith [h1, h2, h8, ht16]
    have hexp_t : ∀ᶠ n : ℕ in atTop, 4 * Real.exp (-(t n : ℝ)) < ε / 2 := by
      have h1 : Tendsto (fun n : ℕ => 4 * Real.exp (-(t n : ℝ))) atTop (nhds 0) := by
        simpa using (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp ht_top)).const_mul 4
      exact h1.eventually (gt_mem_nhds (by positivity))
    have hexp_mid : ∀ᶠ n : ℕ in atTop, 4 * ((n : ℝ) + 1) * Real.exp (-(c₁ / 4) * (n : ℝ)) < ε / 2 := by
      have h1 : Tendsto (fun x : ℝ => x / Real.exp x) atTop (nhds 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.exp (-(c₁ / 4) * (n : ℝ))) atTop (nhds 0) := by
        have hcomp := h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < c₁ / 4 by positivity))
        have h3 : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(c₁ / 4) * (n : ℝ))) atTop (nhds 0) := by
          have := hcomp.const_mul (c₁ / 4)⁻¹
          simp only [mul_zero] at this
          refine this.congr fun n => ?_
          dsimp only [Function.comp_apply]
          rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]; field_simp [ne_of_gt hc₁_pos]
        refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ (by
          have := h3.const_mul 2; simpa using this)
        filter_upwards [eventually_ge_atTop 1] with n hn
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
        calc ((n : ℝ) + 1) * Real.exp (-(c₁ / 4) * (n : ℝ))
            ≤ (2 * (n : ℝ)) * Real.exp (-(c₁ / 4) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right h2n (Real.exp_pos _).le
          _ = 2 * ((n : ℝ) * Real.exp (-(c₁ / 4 * (n : ℝ)))) := by rw [neg_mul]; ring
      have h4lim : Tendsto (fun n : ℕ => 4 * ((n : ℝ) + 1) * Real.exp (-(c₁ / 4) * (n : ℝ))) atTop (nhds 0) := by
        have := h2.const_mul 4
        simp only [mul_zero] at this
        exact this.congr fun n => by ring
      exact h4lim.eventually (gt_mem_nhds (by positivity))
    filter_upwards [ht_top.eventually (Filter.eventually_ge_atTop (max 64 (8 * (2 + |Real.log β|)))),
      ht_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256)),
      hB_lim.eventually (Ioo_mem_nhds (show Real.log 2 - c₁ / 2 < Real.log 2 by linarith)
        (show Real.log 2 < Real.log 2 + 1 by linarith)),
      hlogt_le, hexp_t, hexp_mid, eventually_ge_atTop 10] with n ht_big hθ_small hB_win hlogt hexpt hexpmid hn10
    intro B S hS l hl0 hl_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have ht64 : 64 ≤ (t n : ℝ) := le_trans (le_max_left _ _) ht_big
    have ht16 : 16 ≤ t n := by exact_mod_cast (show (16 : ℝ) ≤ (t n : ℝ) by linarith)
    have ht_small : 256 * t n ≤ n := by
      have h : (t n : ℝ) / (n : ℝ) < 1 / 256 := hθ_small
      rw [div_lt_iff₀ hn_pos] at h
      exact_mod_cast (show (256 : ℝ) * (t n : ℝ) ≤ (n : ℝ) by linarith)
    have hB_lb : (Real.log 2 - c₁ / 2) * (n : ℝ) ≤ B := by
      have h := hB_win.1; rw [lt_div_iff₀ hn_pos] at h; exact le_of_lt h
    have hB_ub : B ≤ (n : ℝ) := by
      have hK_ge1 : (1 : ℝ) ≤ (hammingBall (ZMod 2) n (t n)).card := by
        exact_mod_cast card_hammingBall_pos (F := ZMod 2) n (t n)
      have h1 : B ≤ (n : ℝ) * Real.log 2 := by
        dsimp [B]; rw [Real.log_div (by linarith) (by positivity), Real.log_pow]
        linarith [Real.log_nonneg hK_ge1]
      have hlog2 : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
      nlinarith [h1, hlog2]
    have hl_le_βn : l ≤ β * (n : ℝ) := hl_le.trans (mul_le_mul_of_nonneg_left hB_ub (le_of_lt hβ))
    -- Split `S` into `S_short = {j ∈ S : 10^15 * (j * t n) ≤ n}` and `S_mid = {j ∈ S : ¬ ...}`!
    let S_short := S.filter (fun j => (10 ^ 15 : ℕ) * (j * t n) ≤ n)
    let S_mid := S.filter (fun j => ¬ (10 ^ 15 : ℕ) * (j * t n) ≤ n)
    have hshort_sum : ∀ (f : ℕ → ℝ), (∀ j ∈ S_short, f j ≤ binReturnProb n (t n) j) →
        ∑ j ∈ S_short, l ^ j / ((j + 1).factorial : ℝ) * f j < ε / 2 := by
      intro f hf
      have hterm : ∀ j ∈ S_short, l ^ j / ((j + 1).factorial : ℝ) * f j ≤ 2 * Real.exp (-(j : ℝ) * (t n : ℝ) / 2) := by
        intro j hj
        have hj2 : 2 ≤ j := (hS j (mem_filter.mp hj).1).1
        have hjt : (10 ^ 15 : ℕ) * (j * t n) ≤ n := (mem_filter.mp hj).2
        have hP := (binReturnProb_short_sublinear ht16 hj2 hjt).1
        -- `l^j / (j+1)! ≤ (β n)^j / j! ≤ (e β n / j)^j = exp(j * (1 + log β + log t + log(n/(jt))))`!
        have hfac : l ^ j / ((j + 1).factorial : ℝ) ≤ Real.exp ((j : ℝ) * (1 + Real.log β + Real.log (t n : ℝ) + Real.log ((n : ℝ) / ((j * t n : ℕ) : ℝ)))) := by
          have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
          have ht_pos : (0 : ℝ) < (t n : ℝ) := by linarith
          have hjt_pos : (0 : ℝ) < ((j * t n : ℕ) : ℝ) := by push_cast; positivity
          have hfac_j : (j : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp (j : ℝ) :=
            (Finset.single_le_sum (f := fun i => (j : ℝ) ^ i / (i.factorial : ℝ))
              (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self j))).trans
              (Real.sum_le_exp_of_nonneg (le_of_lt hj_pos) (j + 1))
          have h1 : l ^ j / ((j + 1).factorial : ℝ) ≤ (β * (n : ℝ)) ^ j / (j.factorial : ℝ) :=
            div_le_div₀ (by positivity) (pow_le_pow_left₀ hl0 hl_le_βn j)
              (by exact_mod_cast Nat.factorial_pos j) (by exact_mod_cast Nat.factorial_le (by omega))
          have h2 : (β * (n : ℝ)) ^ j / (j.factorial : ℝ) = ((j : ℝ) ^ j / (j.factorial : ℝ)) * (β * (n : ℝ) / (j : ℝ)) ^ j := by
            rw [div_pow]; field_simp [ne_of_gt hj_pos, ne_of_gt (show (0 : ℝ) < (j.factorial : ℝ) by exact_mod_cast Nat.factorial_pos j)]
          have h3 : Real.exp ((j : ℝ) * (1 + Real.log β + Real.log (t n : ℝ) + Real.log ((n : ℝ) / ((j * t n : ℕ) : ℝ)))) =
              Real.exp (j : ℝ) * (β * (n : ℝ) / (j : ℝ)) ^ j := by
            have hlog_eq : Real.log β + Real.log (t n : ℝ) + Real.log ((n : ℝ) / ((j * t n : ℕ) : ℝ)) = Real.log (β * (n : ℝ) / (j : ℝ)) := by
              rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt hjt_pos), Real.log_div (by positivity) (ne_of_gt hj_pos),
                Real.log_mul (ne_of_gt hβ) (ne_of_gt hn_pos)]
              push_cast; rw [Real.log_mul (ne_of_gt hj_pos) (ne_of_gt ht_pos)]; ring
            rw [show 1 + Real.log β + Real.log (t n : ℝ) + Real.log ((n : ℝ) / ((j * t n : ℕ) : ℝ)) =
              1 + (Real.log β + Real.log (t n : ℝ) + Real.log ((n : ℝ) / ((j * t n : ℕ) : ℝ))) by ring,
              hlog_eq, mul_add, mul_one, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity)]
          rw [h3]
          exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right hfac_j (by positivity))
        have hlog32 : 32 ≤ Real.log ((n : ℝ) / ((j * t n : ℕ) : ℝ)) := by
          have hjt_pos : (0 : ℝ) < ((j * t n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
          rw [Real.le_log_iff_exp_le (div_pos hn_pos hjt_pos), le_div_iff₀ hjt_pos]
          have hexp32 : Real.exp 32 ≤ (10 ^ 15 : ℝ) := by
            have h1 : Real.exp 1 < (2.8 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
            have h2 : Real.exp 32 = (Real.exp 1) ^ 32 := by rw [← Real.exp_nat_mul]; norm_num
            rw [h2]; exact (pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt h1) 32).trans (by norm_num)
          have h15 : (10 ^ 15 : ℝ) * ((j * t n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjt
          nlinarith
        calc l ^ j / ((j + 1).factorial : ℝ) * f j
            ≤ l ^ j / ((j + 1).factorial : ℝ) * (2 * Real.exp (-((j * t n : ℕ) : ℝ) / 16 * Real.log ((n : ℝ) / ((j * t n : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left ((hf j hj).trans hP) (by positivity)
          _ ≤ Real.exp ((j : ℝ) * (1 + Real.log β + Real.log (t n : ℝ) + Real.log ((n : ℝ) / ((j * t n : ℕ) : ℝ)))) *
              (2 * Real.exp (-((j * t n : ℕ) : ℝ) / 16 * Real.log ((n : ℝ) / ((j * t n : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_right hfac (by positivity)
          _ = 2 * Real.exp ((j : ℝ) * (1 + Real.log β + Real.log (t n : ℝ) + (1 - (t n : ℝ) / 16) * Real.log ((n : ℝ) / ((j * t n : ℕ) : ℝ)))) := by
              rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
          _ ≤ 2 * Real.exp (-(j : ℝ) * (t n : ℝ) / 2) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
              have hlogβ : Real.log β ≤ |Real.log β| := le_abs_self _
              have htβ : 8 * (2 + |Real.log β|) ≤ (t n : ℝ) := le_trans (le_max_right _ _) ht_big
              have hinner : 1 + Real.log β + Real.log (t n : ℝ) + (1 - (t n : ℝ) / 16) * Real.log ((n : ℝ) / ((j * t n : ℕ) : ℝ)) ≤
                  -(t n : ℝ) / 2 := by
                have hneg : (1 - (t n : ℝ) / 16) * Real.log ((n : ℝ) / ((j * t n : ℕ) : ℝ)) ≤ -(t n : ℝ) := by
                  have h1 : 1 - (t n : ℝ) / 16 ≤ -(t n : ℝ) / 32 := by linarith
                  nlinarith
                linarith
              have hj_nn : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
              nlinarith
      -- Sum `2 * exp(-j * t / 2)` over `j ∈ S_short` (`j ≥ 2`, `j ≤ n`): `≤ 4 * exp(-t) < ε / 2`!
      have hSsub : S_short ⊆ Finset.Icc 2 n := fun j hj => by
        have hj2 : 2 ≤ j := (hS j (mem_filter.mp hj).1).1
        have hjt : (10 ^ 15 : ℕ) * (j * t n) ≤ n := (mem_filter.mp hj).2
        have hjn : j ≤ n := by nlinarith
        exact Finset.mem_Icc.mpr ⟨hj2, hjn⟩
      have hgeom : ∑ j ∈ Finset.Icc 2 n, 2 * Real.exp (-(j : ℝ) * (t n : ℝ) / 2) ≤ 4 * Real.exp (-(t n : ℝ)) := by
        have hstep : ∀ j ∈ Finset.Icc 2 n, Real.exp (-(j : ℝ) * (t n : ℝ) / 2) =
            Real.exp (-(t n : ℝ)) * (Real.exp (-(t n : ℝ) / 2)) ^ (j - 2) := fun j hj => by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
          rw [Nat.cast_sub (Finset.mem_Icc.mp hj).1]; push_cast; ring
        rw [← Finset.mul_sum, Finset.sum_congr rfl hstep, ← Finset.mul_sum]
        have hsum_le2 : ∑ j ∈ Finset.Icc 2 n, (Real.exp (-(t n : ℝ) / 2)) ^ (j - 2) ≤ 2 := by
          have hrew : ∑ j ∈ Finset.Icc 2 n, (Real.exp (-(t n : ℝ) / 2)) ^ (j - 2) =
              ∑ d ∈ range (n - 1), (Real.exp (-(t n : ℝ) / 2)) ^ d := by
            refine Finset.sum_bij (fun j _ => j - 2)
              (fun j hj => mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
              (fun j₁ hj₁ j₂ hj₂ h => by have := (Finset.mem_Icc.mp hj₁).1; have := (Finset.mem_Icc.mp hj₂).1; omega)
              (fun d hd => ⟨d + 2, Finset.mem_Icc.mpr ⟨by omega, by have := mem_range.mp hd; omega⟩, by omega⟩)
              (fun _ _ => rfl)
          rw [hrew]
          have hbase : Real.exp (-(t n : ℝ) / 2) ≤ 1 / 2 := by
            have h1 : (2 : ℝ) ≤ Real.exp ((t n : ℝ) / 2) := by
              have := Real.add_one_le_exp ((t n : ℝ) / 2); linarith
            rw [neg_div, Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h1
          calc ∑ d ∈ range (n - 1), (Real.exp (-(t n : ℝ) / 2)) ^ d
              ≤ ∑ d ∈ range (n - 1), (1 / 2 : ℝ) ^ d :=
                Finset.sum_le_sum fun d _ => pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hbase d
            _ ≤ 2 := by
                rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
                have hnn : 0 ≤ (1 / 2 : ℝ) ^ (n - 1) := by positivity
                have heq2 : ((1 / 2 : ℝ) ^ (n - 1) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (n - 1)) := by ring
                linarith
        nlinarith [Real.exp_pos (-(t n : ℝ))]
      calc ∑ j ∈ S_short, l ^ j / ((j + 1).factorial : ℝ) * f j
          ≤ ∑ j ∈ S_short, 2 * Real.exp (-(j : ℝ) * (t n : ℝ) / 2) := Finset.sum_le_sum hterm
        _ ≤ ∑ j ∈ Finset.Icc 2 n, 2 * Real.exp (-(j : ℝ) * (t n : ℝ) / 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => by positivity
        _ ≤ 4 * Real.exp (-(t n : ℝ)) := hgeom
        _ < ε / 2 := hexpt
    have hmid_sum : ∀ (f : ℕ → ℝ),
        (∀ j ∈ S_mid, f j ≤ 2 * Real.exp (-B) * (1 + Real.exp (-b * η)) ^ (n + 1)) →
        ∑ j ∈ S_mid, l ^ j / ((j + 1).factorial : ℝ) * f j < ε / 2 := by
      intro f hf
      have hSmid_card : (S_mid.card : ℝ) ≤ (n : ℝ) + 1 := by
        -- Wait: `j ≤ γ * n` and `γ` might be `> 1`? No, if `γ * n` is the bound, `S_mid.card ≤ ⌊γ n⌋ + 1`!
        -- Wait: if `β > 1`, `γ < β` could be `> 1`! Better: bound `S_mid.card ≤ β * n + 1`, or just note `γ < c₁ / 4 < 1`!!
        -- YES!! `γ * (1 + log(β / γ)) < c₁ / 4 < log 2 / 8 < 1` and `1 + log(β / γ) > 1` (since `γ < β`), so `γ < 1`!!
        have hγ_lt1 : γ < 1 := by
          have hlog_pos : 0 < Real.log (β / γ) := Real.log_pos ((one_lt_div hγ0).mpr hγβ)
          have hc1_lt1 : c₁ / 4 < 1 := by
            have h1 : 0 ≤ Real.log (1 + Real.exp (-b * η)) := Real.log_nonneg (by linarith [Real.exp_pos (-b * η)])
            have h2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
            have h3 : c₁ / 4 = (Real.log 2 - Real.log (1 + Real.exp (-b * η))) / 8 := by dsimp [c₁]; ring
            have hsub : Real.log 2 - Real.log (1 + Real.exp (-b * η)) < 1 := by linarith [h1, h2]
            rw [h3]; exact (div_lt_one (by norm_num)).mpr (hsub.trans (by norm_num))
          nlinarith
        have hsub : S_mid ⊆ range (n + 1) := fun j hj => by
          have hjγ : (j : ℝ) ≤ γ * (n : ℝ) := (hS j (mem_filter.mp hj).1).2
          have hjn : j ≤ n := by exact_mod_cast (show (j : ℝ) ≤ (n : ℝ) by nlinarith)
          exact mem_range.mpr (Nat.lt_succ_of_le hjn)
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range (n + 1))
      have hterm : ∀ j ∈ S_mid, l ^ j / ((j + 1).factorial : ℝ) * f j ≤ 4 * Real.exp (-(c₁ / 4) * (n : ℝ)) := by
        intro j hj
        have hj2 : 2 ≤ j := (hS j (mem_filter.mp hj).1).1
        have hjγ : (j : ℝ) ≤ γ * (n : ℝ) := (hS j (mem_filter.mp hj).1).2
        have hfac : l ^ j / ((j + 1).factorial : ℝ) ≤ Real.exp ((c₁ / 4) * (n : ℝ)) := by
          have h1 : l ^ j / ((j + 1).factorial : ℝ) ≤ (β * (n : ℝ)) ^ j / (j.factorial : ℝ) :=
            div_le_div₀ (by positivity) (pow_le_pow_left₀ hl0 hl_le_βn j)
              (by exact_mod_cast Nat.factorial_pos j) (by exact_mod_cast Nat.factorial_le (by omega))
          have h2 := sublin_pow_div_fac_le_exp (x := β * (n : ℝ)) (u := γ * (n : ℝ)) (k := j) (by omega) hjγ (by nlinarith)
          have hrat : β * (n : ℝ) / (γ * (n : ℝ)) = β / γ := by field_simp [ne_of_gt hn_pos, ne_of_gt hγ0]
          rw [hrat] at h2
          exact h1.trans (h2.trans (Real.exp_le_exp.mpr (by nlinarith)))
        have hf_le : f j ≤ 4 * Real.exp (-(3 * c₁ / 2) * (n : ℝ)) := by
          refine (hf j hj).trans ?_
          have hpow_eq : (1 + Real.exp (-b * η)) ^ (n + 1) = (1 + Real.exp (-b * η)) * Real.exp ((n : ℝ) * Real.log (1 + Real.exp (-b * η))) := by
            rw [pow_succ', Real.exp_nat_mul, Real.exp_log (by positivity)]
          rw [hpow_eq]
          have h1 : Real.exp (-B) * Real.exp ((n : ℝ) * Real.log (1 + Real.exp (-b * η))) ≤ Real.exp (-(3 * c₁ / 2) * (n : ℝ)) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
            have hEq : -((Real.log 2 - c₁ / 2) * (n : ℝ)) + (n : ℝ) * Real.log (1 + Real.exp (-b * η)) = -(3 * c₁ / 2) * (n : ℝ) := by
              dsimp [c₁]; ring
            linarith [hB_lb, hEq]
          calc 2 * Real.exp (-B) * ((1 + Real.exp (-b * η)) * Real.exp ((n : ℝ) * Real.log (1 + Real.exp (-b * η))))
              = (2 * (1 + Real.exp (-b * η))) * (Real.exp (-B) * Real.exp ((n : ℝ) * Real.log (1 + Real.exp (-b * η)))) := by ring
            _ ≤ 4 * Real.exp (-(3 * c₁ / 2) * (n : ℝ)) :=
                mul_le_mul (by linarith [h1exp_lt2]) h1 (by positivity) (by norm_num)
        calc l ^ j / ((j + 1).factorial : ℝ) * f j
            ≤ l ^ j / ((j + 1).factorial : ℝ) * (4 * Real.exp (-(3 * c₁ / 2) * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hf_le (by positivity)
          _ ≤ Real.exp ((c₁ / 4) * (n : ℝ)) * (4 * Real.exp (-(3 * c₁ / 2) * (n : ℝ))) :=
              mul_le_mul_of_nonneg_right hfac (by positivity)
          _ = 4 * Real.exp (-(5 * c₁ / 4) * (n : ℝ)) := by
              rw [← mul_assoc, mul_comm _ (4 : ℝ), mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ 4 * Real.exp (-(c₁ / 4) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)
      calc ∑ j ∈ S_mid, l ^ j / ((j + 1).factorial : ℝ) * f j
          ≤ ∑ _j ∈ S_mid, (4 * Real.exp (-(c₁ / 4) * (n : ℝ))) := Finset.sum_le_sum hterm
        _ = (S_mid.card : ℝ) * (4 * Real.exp (-(c₁ / 4) * (n : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) * (4 * Real.exp (-(c₁ / 4) * (n : ℝ))) := mul_le_mul_of_nonneg_right hSmid_card (by positivity)
        _ < ε / 2 := by linarith [hexpmid]
    -- Apply `hshort_sum` and `hmid_sum` to both `binReturnProb` and `binBalancedReturnProb`!
    have hmid_bound : ∀ j ∈ S_mid,
        binReturnProb n (t n) j ≤ 2 * Real.exp (-B) * (1 + Real.exp (-b * η)) ^ (n + 1) ∧
        binBalancedReturnProb n (t n) j ≤ 2 * Real.exp (-B) * (1 + Real.exp (-b * η)) ^ (n + 1) := by
      intro j hj
      have hgt_n : n < (10 ^ 15 : ℕ) * (j * t n) := not_le.mp (mem_filter.mp hj).2
      have hjt_gt : η * (n : ℝ) < ((j * t n : ℕ) : ℝ) := by
        dsimp [η]; rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
        have : (n : ℝ) < (10 ^ 15 : ℝ) * ((j * t n : ℕ) : ℝ) := by exact_mod_cast hgt_n
        linarith
      have hf := binReturnProb_fourier_sublinear (n := n) (t := t n) (by omega) ht_small j
      set a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
      have ha_pos : 0 < a := by dsimp [a]; have : 0 < (hammingBall (ZMod 2) n (t n)).card := card_hammingBall_pos n (t n); positivity
      have ha_eq : a = Real.exp (-B) := by dsimp [B]; rw [neg_neg, Real.exp_log ha_pos]
      have hexp_le : Real.exp (-b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ Real.exp (-b * η) := by
        apply Real.exp_le_exp.mpr
        have h1 : η ≤ (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ) := by
          rw [le_div_iff₀ hn_pos]
          have h2 : ((j * t n : ℕ) : ℝ) ≤ (t n : ℝ) * ((j + 1 : ℕ) : ℝ) := by push_cast; nlinarith
          linarith
        have hb_nn : 0 ≤ b := by dsimp [b]; positivity
        rw [show -b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ) = -b * ((t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) by ring]
        nlinarith
      have hpow_le : (1 + Real.exp (-b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ))) ^ (n + 1) ≤ (1 + Real.exp (-b * η)) ^ (n + 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) (n + 1)
      have h1 : binReturnProb n (t n) j ≤ a * (1 + Real.exp (-b * η)) ^ (n + 1) := by
        have h := (le_abs_self _).trans hf.1
        rw [sub_le_sub_iff_right, div_le_iff₀ ha_pos] at h
        exact h.trans (by nlinarith)
      have h2 : binBalancedReturnProb n (t n) j ≤ 2 * a * (1 + Real.exp (-b * η)) ^ (n + 1) := by
        have h := (le_abs_self _).trans hf.2
        have h2a : 0 < 2 * a := mul_pos two_pos ha_pos
        rw [sub_le_sub_iff_right, div_le_iff₀ h2a] at h
        calc binBalancedReturnProb n (t n) j
            ≤ (1 + Real.exp (-b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ))) ^ (n + 1) * (2 * a) := h
          _ ≤ (1 + Real.exp (-b * η)) ^ (n + 1) * (2 * a) := mul_le_mul_of_nonneg_right hpow_le h2a.le
          _ = 2 * a * (1 + Real.exp (-b * η)) ^ (n + 1) := mul_comm _ _
      rw [ha_eq] at h1 h2
      exact ⟨h1.trans (by nlinarith [Real.exp_pos (-B), pow_nonneg (by positivity : 0 ≤ 1 + Real.exp (-b * η)) (n + 1)]), h2⟩
    have hS_split_unb : ∑ j ∈ S, l ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j =
        (∑ j ∈ S_short, l ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j) +
        (∑ j ∈ S_mid, l ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j) :=
      (Finset.sum_filter_add_sum_filter_not S (fun j => (10 ^ 15 : ℕ) * (j * t n) ≤ n) _).symm
    have hS_split_bal : ∑ j ∈ S, l ^ j / ((j + 1).factorial : ℝ) * binBalancedReturnProb n (t n) j =
        (∑ j ∈ S_short, l ^ j / ((j + 1).factorial : ℝ) * binBalancedReturnProb n (t n) j) +
        (∑ j ∈ S_mid, l ^ j / ((j + 1).factorial : ℝ) * binBalancedReturnProb n (t n) j) :=
      (Finset.sum_filter_add_sum_filter_not S (fun j => (10 ^ 15 : ℕ) * (j * t n) ≤ n) _).symm
    constructor
    · rw [hS_split_unb]
      exact add_lt_add (hshort_sum _ (fun _ _ => le_rfl)) (hmid_sum _ (fun j hj => (hmid_bound j hj).1)) |>
        fun h => by linarith
    · rw [hS_split_bal]
      have hbal_eq_short : ∀ j ∈ S_short, binBalancedReturnProb n (t n) j ≤ binReturnProb n (t n) j := fun j hj =>
        le_of_eq (binReturnProb_short_sublinear ht16 (hS j (mem_filter.mp hj).1).1 (mem_filter.mp hj).2).2
      exact add_lt_add (hshort_sum _ hbal_eq_short) (hmid_sum _ (fun j hj => (hmid_bound j hj).2)) |>
        fun h => by linarith
  -- Now prove (i) and (ii) from `hshort_mid` + `binReturnProb_fourier_sublinear` for `j > γ n`!
  refine ⟨hB_lim, ?_, ?_⟩
  · -- Part (i): truncated circuit sum `∑_{j=2}^{d n - 1}`!
    intro β η₀ hβ hη₀ lam d hhyp
    obtain ⟨γ, hγ0, _, hsm⟩ := hshort_mid β (by linarith)
    have hboth : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        (∑ j ∈ Finset.Ico 2 (d n), (lam n) ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j) < ε ∧
        (∑ j ∈ Finset.Ico 2 (d n), (lam n) ^ j / ((j + 1).factorial : ℝ) * binBalancedReturnProb n (t n) j) < ε := by
      intro ε hε
      -- For `j > γ n`, `P_j ≤ 2 a (1 + exp(-b γ t))^{n + 1} ≤ 2 exp(-B + (n + 1) exp(-b γ t))`,
      -- and eventually `(n + 1) exp(-b γ t) ≤ (η₀ / 2) B` and `2 β B exp(-(η₀ / 2) B) < ε / 2`!
      have hexp_bγt : ∀ᶠ n : ℕ in atTop, Real.exp (-b * γ * (t n : ℝ)) ≤ η₀ * Real.log 2 / 16 := by
        have h1 : Tendsto (fun n : ℕ => Real.exp (-(b * γ) * (t n : ℝ))) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by dsimp [b]; positivity)) ht_top)
        filter_upwards [h1.eventually (gt_mem_nhds (show (0 : ℝ) < η₀ * Real.log 2 / 16 by
          have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity))] with n hn
        simpa [neg_mul] using le_of_lt hn
      have hexp_tail : ∀ᶠ n : ℕ in atTop, 2 * β * (n : ℝ) * Real.exp (-(η₀ * Real.log 2 / 4) * (n : ℝ)) < ε / 2 := by
        have hc : 0 < η₀ * Real.log 2 / 4 := by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
        have h1 : Tendsto (fun x : ℝ => x / Real.exp x) atTop (nhds 0) := by
          simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h2 : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(η₀ * Real.log 2 / 4) * (n : ℝ))) atTop (nhds 0) := by
          have hcomp := (h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul (η₀ * Real.log 2 / 4)⁻¹
          simp only [mul_zero] at hcomp
          refine hcomp.congr fun n => ?_
          dsimp only [Function.comp_apply]
          rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]; field_simp [ne_of_gt hc]
        have h4lim : Tendsto (fun n : ℕ => 2 * β * (n : ℝ) * Real.exp (-(η₀ * Real.log 2 / 4) * (n : ℝ))) atTop (nhds 0) := by
          have := h2.const_mul (2 * β)
          simp only [mul_zero] at this
          exact this.congr fun n => by ring
        exact h4lim.eventually (gt_mem_nhds (by positivity))
      filter_upwards [hsm (ε / 2) (by positivity), hhyp,
        ht_top.eventually (Filter.eventually_ge_atTop (10 : ℝ)),
        ht_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256)),
        hB_lim.eventually (lt_mem_nhds (show Real.log 2 / 2 < Real.log 2 by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])),
        hexp_bγt, hexp_tail, eventually_ge_atTop 4] with n hsm_n hh ht10 hθ_small hB_half hbγt htail hn4
      set B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
      rcases hh with ⟨hlam0, hlam_le, hd_le, hterm_le⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hB_ge : (Real.log 2 / 2) * (n : ℝ) ≤ B := by
        have h := hB_half; rw [lt_div_iff₀ hn_pos] at h; exact le_of_lt h
      have hB_le : B ≤ (n : ℝ) := by
        have hK1 : (1 : ℝ) ≤ (hammingBall (ZMod 2) n (t n)).card := by exact_mod_cast card_hammingBall_pos (F := ZMod 2) n (t n)
        have h1 : B ≤ (n : ℝ) * Real.log 2 := by
          dsimp [B]; rw [Real.log_div (by linarith) (by positivity), Real.log_pow]; linarith [Real.log_nonneg hK1]
        nlinarith [Real.log_two_lt_d9, hn_pos]
      have ht_small : 256 * t n ≤ n := by
        have h := hθ_small; rw [div_lt_iff₀ hn_pos] at h
        exact_mod_cast (show (256 : ℝ) * (t n : ℝ) ≤ (n : ℝ) by linarith)
      let S1 := (Finset.Ico 2 (d n)).filter (fun j : ℕ => (j : ℝ) ≤ γ * (n : ℝ))
      let S2 := (Finset.Ico 2 (d n)).filter (fun j : ℕ => ¬ (j : ℝ) ≤ γ * (n : ℝ))
      have hS1 := hsm_n S1 (fun j hj => ⟨(Finset.mem_Ico.mp (mem_filter.mp hj).1).1, (mem_filter.mp hj).2⟩) (lam n) hlam0 hlam_le
      have hS2_bound : ∀ (f : ℕ → ℝ),
          (∀ j ∈ S2, f j ≤ 2 * Real.exp (-B) * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ)))) →
          ∑ j ∈ S2, (lam n) ^ j / ((j + 1).factorial : ℝ) * f j < ε / 2 := by
        intro f hf
        have hcard : (S2.card : ℝ) ≤ β * (n : ℝ) := by
          have h1 : S2.card ≤ d n := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
          exact (by exact_mod_cast h1 : (S2.card : ℝ) ≤ (d n : ℝ)).trans (hd_le.trans (mul_le_mul_of_nonneg_left hB_le (by linarith)))
        have hterm : ∀ j ∈ S2, (lam n) ^ j / ((j + 1).factorial : ℝ) * f j ≤
            2 * Real.exp (-(η₀ * Real.log 2 / 4) * (n : ℝ)) := by
          intro j hj
          have hIco := Finset.mem_Ico.mp (mem_filter.mp hj).1
          calc (lam n) ^ j / ((j + 1).factorial : ℝ) * f j
              ≤ (lam n) ^ j / ((j + 1).factorial : ℝ) * (2 * Real.exp (-B) * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ)))) :=
                mul_le_mul_of_nonneg_left (hf j hj) (by positivity)
            _ ≤ Real.exp ((1 - η₀) * B) * (2 * Real.exp (-B) * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ)))) :=
                mul_le_mul_of_nonneg_right (hterm_le j hIco.1 hIco.2) (by positivity)
            _ = 2 * Real.exp (-η₀ * B + ((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) := by
                rw [mul_assoc (2 : ℝ), mul_left_comm _ (2 : ℝ), ← Real.exp_add, ← Real.exp_add]; congr 2; ring
            _ ≤ 2 * Real.exp (-(η₀ * Real.log 2 / 4) * (n : ℝ)) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
                have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
                  have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
                  linarith
                have h1 : ((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ)) ≤ (2 * (n : ℝ)) * (η₀ * Real.log 2 / 16) :=
                  mul_le_mul hn1 hbγt (le_of_lt (Real.exp_pos _)) (by positivity)
                have h2 : η₀ * (Real.log 2 / 2 * (n : ℝ)) ≤ η₀ * B := mul_le_mul_of_nonneg_left hB_ge hη₀.le
                have hpos : 0 ≤ η₀ * Real.log 2 * (n : ℝ) := by
                  have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
                linarith
        calc ∑ j ∈ S2, (lam n) ^ j / ((j + 1).factorial : ℝ) * f j
            ≤ ∑ _j ∈ S2, (2 * Real.exp (-(η₀ * Real.log 2 / 4) * (n : ℝ))) := Finset.sum_le_sum hterm
          _ = (S2.card : ℝ) * (2 * Real.exp (-(η₀ * Real.log 2 / 4) * (n : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (β * (n : ℝ)) * (2 * Real.exp (-(η₀ * Real.log 2 / 4) * (n : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ < ε / 2 := by linarith [htail]
      have hS2_P : ∀ j ∈ S2,
          binReturnProb n (t n) j ≤ 2 * Real.exp (-B) * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) ∧
          binBalancedReturnProb n (t n) j ≤ 2 * Real.exp (-B) * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) := by
        intro j hj
        have hj_gt : γ * (n : ℝ) < (j : ℝ) := not_le.mp (mem_filter.mp hj).2
        have hf := binReturnProb_fourier_sublinear (n := n) (t := t n) (by exact_mod_cast ht10) ht_small j
        set a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
        have ha_pos : 0 < a := by dsimp [a]; have : 0 < (hammingBall (ZMod 2) n (t n)).card := card_hammingBall_pos n (t n); positivity
        have ha_eq : a = Real.exp (-B) := by dsimp [B]; rw [neg_neg, Real.exp_log ha_pos]
        have hexp_le : Real.exp (-b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ Real.exp (-b * γ * (t n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have h1 : γ * (t n : ℝ) ≤ (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ) := by
            rw [le_div_iff₀ hn_pos]; push_cast; nlinarith [show (0 : ℝ) ≤ (t n : ℝ) by positivity]
          have hb_nn : 0 ≤ b := by dsimp [b]; positivity
          rw [show -b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ) = -b * ((t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) by ring,
            show -b * γ * (t n : ℝ) = -b * (γ * (t n : ℝ)) by ring]
          nlinarith
        have hpow_exp : (1 + Real.exp (-b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ))) ^ (n + 1) ≤
            Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) := by
          have h1 : 1 + Real.exp (-b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ Real.exp (Real.exp (-b * γ * (t n : ℝ))) :=
            calc 1 + Real.exp (-b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ))
                ≤ 1 + Real.exp (-b * γ * (t n : ℝ)) := by linarith
              _ ≤ Real.exp (Real.exp (-b * γ * (t n : ℝ))) := by
                  linarith [Real.add_one_le_exp (Real.exp (-b * γ * (t n : ℝ)))]
          calc (1 + Real.exp (-b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ))) ^ (n + 1)
              ≤ (Real.exp (Real.exp (-b * γ * (t n : ℝ)))) ^ (n + 1) := pow_le_pow_left₀ (by positivity) h1 (n + 1)
            _ = Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) := by rw [← Real.exp_nat_mul]; push_cast; rfl
        have h1 : binReturnProb n (t n) j ≤ a * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) := by
          have h := (le_abs_self _).trans hf.1; rw [sub_le_sub_iff_right, div_le_iff₀ ha_pos] at h
          calc binReturnProb n (t n) j
              ≤ (1 + Real.exp (-b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ))) ^ (n + 1) * a := h
            _ ≤ Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) * a := mul_le_mul_of_nonneg_right hpow_exp ha_pos.le
            _ = a * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) := mul_comm _ _
        have h2 : binBalancedReturnProb n (t n) j ≤ 2 * a * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) := by
          have h := (le_abs_self _).trans hf.2
          have h2a : 0 < 2 * a := mul_pos two_pos ha_pos
          rw [sub_le_sub_iff_right, div_le_iff₀ h2a] at h
          calc binBalancedReturnProb n (t n) j
              ≤ (1 + Real.exp (-b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ))) ^ (n + 1) * (2 * a) := h
            _ ≤ Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) * (2 * a) := mul_le_mul_of_nonneg_right hpow_exp h2a.le
            _ = 2 * a * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) := mul_comm _ _
        rw [ha_eq] at h1 h2
        exact ⟨h1.trans (by nlinarith [Real.exp_pos (-B), Real.exp_pos (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ)))]), h2⟩
      constructor
      · rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 2 (d n)) (fun j => (j : ℝ) ≤ γ * (n : ℝ))]
        exact by linarith [hS1.1, hS2_bound _ (fun j hj => (hS2_P j hj).1)]
      · rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 2 (d n)) (fun j => (j : ℝ) ≤ γ * (n : ℝ))]
        exact by linarith [hS1.2, hS2_bound _ (fun j hj => (hS2_P j hj).2)]
    constructor
    · rw [Metric.tendsto_atTop]; intro ε hε; rw [← Filter.eventually_atTop]
      filter_upwards [hboth ε hε, hhyp] with n hn hh
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ =>
        mul_nonneg (div_nonneg (pow_nonneg hh.1 j) (Nat.cast_nonneg _)) (by
          have : 0 ≤ ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n := by positivity
          exact this.trans ((binary_radial_monotonicity n (t n)).2.2 j)))]
      exact hn.1
    · rw [Metric.tendsto_atTop]; intro ε hε; rw [← Filter.eventually_atTop]
      filter_upwards [hboth ε hε, hhyp] with n hn hh
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ =>
        mul_nonneg (div_nonneg (pow_nonneg hh.1 j) (Nat.cast_nonneg _)) (by
          unfold binBalancedReturnProb subsetReturnProb; positivity))]
      exact hn.2
  · -- Part (ii): full circuit sum `∑_{j=2}^{M n}` for `lam n ≤ β' * B` (`β' < 1`)!
    intro β' hβ'0 hβ'1 lam M hhyp
    obtain ⟨γ, hγ0, _, hsm⟩ := hshort_mid β' hβ'0
    have hboth : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        (∑ j ∈ Finset.Icc 2 (M n), (lam n) ^ j / ((j + 1).factorial : ℝ) * binReturnProb n (t n) j) < ε ∧
        (∑ j ∈ Finset.Icc 2 (M n), (lam n) ^ j / ((j + 1).factorial : ℝ) * binBalancedReturnProb n (t n) j) < ε := by
      intro ε hε
      have hexp_bγt : ∀ᶠ n : ℕ in atTop, Real.exp (-b * γ * (t n : ℝ)) ≤ (1 - β') * Real.log 2 / 16 := by
        have h1 : Tendsto (fun n : ℕ => Real.exp (-(b * γ) * (t n : ℝ))) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by dsimp [b]; positivity)) ht_top)
        filter_upwards [h1.eventually (gt_mem_nhds (show (0 : ℝ) < (1 - β') * Real.log 2 / 16 by
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have h1β' : 0 < 1 - β' := by linarith
          positivity))] with n hn
        simpa [neg_mul] using le_of_lt hn
      have hexp_tail : ∀ᶠ n : ℕ in atTop, 2 * Real.exp (-((1 - β') * Real.log 2 / 4) * (n : ℝ)) < ε / 2 := by
        have hc : 0 < (1 - β') * Real.log 2 / 4 := by
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have h1β' : 0 < 1 - β' := by linarith
          positivity
        have h1 : Tendsto (fun n : ℕ => 2 * Real.exp (-((1 - β') * Real.log 2 / 4) * (n : ℝ))) atTop (nhds 0) := by
          simpa using (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop)).const_mul 2
        exact h1.eventually (gt_mem_nhds (by positivity))
      filter_upwards [hsm (ε / 2) (by positivity), hhyp,
        ht_top.eventually (Filter.eventually_ge_atTop (10 : ℝ)),
        ht_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256)),
        hB_lim.eventually (lt_mem_nhds (show Real.log 2 / 2 < Real.log 2 by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])),
        hexp_bγt, hexp_tail, eventually_ge_atTop 4] with n hsm_n hh ht10 hθ_small hB_half hbγt htail hn4
      set B : ℝ := -Real.log (((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n)
      rcases hh with ⟨hlam0, hlam_le⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hB_ge : (Real.log 2 / 2) * (n : ℝ) ≤ B := by
        have h := hB_half; rw [lt_div_iff₀ hn_pos] at h; exact le_of_lt h
      have ht_small : 256 * t n ≤ n := by
        have h := hθ_small; rw [div_lt_iff₀ hn_pos] at h
        exact_mod_cast (show (256 : ℝ) * (t n : ℝ) ≤ (n : ℝ) by linarith)
      let S1 := (Finset.Icc 2 (M n)).filter (fun j : ℕ => (j : ℝ) ≤ γ * (n : ℝ))
      let S2 := (Finset.Icc 2 (M n)).filter (fun j : ℕ => ¬ (j : ℝ) ≤ γ * (n : ℝ))
      have hS1 := hsm_n S1 (fun j hj => ⟨(Finset.mem_Icc.mp (mem_filter.mp hj).1).1, (mem_filter.mp hj).2⟩) (lam n) hlam0 hlam_le
      have hS2_bound : ∀ (f : ℕ → ℝ),
          (∀ j ∈ S2, f j ≤ 2 * Real.exp (-B) * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ)))) →
          ∑ j ∈ S2, (lam n) ^ j / ((j + 1).factorial : ℝ) * f j < ε / 2 := by
        intro f hf
        calc ∑ j ∈ S2, (lam n) ^ j / ((j + 1).factorial : ℝ) * f j
            ≤ ∑ j ∈ S2, (lam n) ^ j / (j.factorial : ℝ) * (2 * Real.exp (-B) * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ)))) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have h1 : (lam n) ^ j / ((j + 1).factorial : ℝ) ≤ (lam n) ^ j / (j.factorial : ℝ) :=
                div_le_div_of_nonneg_left (pow_nonneg hlam0 j) (by exact_mod_cast Nat.factorial_pos j)
                  (by exact_mod_cast Nat.factorial_le (by omega))
              calc (lam n) ^ j / ((j + 1).factorial : ℝ) * f j
                  ≤ (lam n) ^ j / ((j + 1).factorial : ℝ) * (2 * Real.exp (-B) * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ)))) :=
                    mul_le_mul_of_nonneg_left (hf j hj) (by positivity)
                _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (∑ j ∈ S2, (lam n) ^ j / (j.factorial : ℝ)) * (2 * Real.exp (-B) * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ)))) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ Real.exp (lam n) * (2 * Real.exp (-B) * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ)))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hsub : S2 ⊆ range (M n + 1) := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (mem_filter.mp hj).1).2)
              exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
                (Real.sum_le_exp_of_nonneg hlam0 (M n + 1))
          _ ≤ Real.exp (β' * B) * (2 * Real.exp (-B) * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ)))) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlam_le) (by positivity)
          _ = 2 * Real.exp (-(1 - β') * B + ((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) := by
              rw [mul_assoc (2 : ℝ), mul_left_comm _ (2 : ℝ), ← Real.exp_add, ← Real.exp_add]; congr 2; ring
          _ ≤ 2 * Real.exp (-((1 - β') * Real.log 2 / 4) * (n : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
              have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
                have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
                linarith
              have h1 : ((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ)) ≤ (2 * (n : ℝ)) * ((1 - β') * Real.log 2 / 16) :=
                mul_le_mul hn1 hbγt (le_of_lt (Real.exp_pos _)) (by positivity)
              have h2 : (1 - β') * (Real.log 2 / 2 * (n : ℝ)) ≤ (1 - β') * B :=
                mul_le_mul_of_nonneg_left hB_ge (by linarith)
              have hpos : 0 ≤ (1 - β') * Real.log 2 * (n : ℝ) := by
                have : 0 < Real.log 2 := Real.log_pos (by norm_num)
                have : 0 < 1 - β' := by linarith
                positivity
              linarith
          _ < ε / 2 := htail
      have hS2_P : ∀ j ∈ S2,
          binReturnProb n (t n) j ≤ 2 * Real.exp (-B) * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) ∧
          binBalancedReturnProb n (t n) j ≤ 2 * Real.exp (-B) * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) := by
        intro j hj
        have hj_gt : γ * (n : ℝ) < (j : ℝ) := not_le.mp (mem_filter.mp hj).2
        have hf := binReturnProb_fourier_sublinear (n := n) (t := t n) (by exact_mod_cast ht10) ht_small j
        set a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
        have ha_pos : 0 < a := by dsimp [a]; have : 0 < (hammingBall (ZMod 2) n (t n)).card := card_hammingBall_pos n (t n); positivity
        have ha_eq : a = Real.exp (-B) := by dsimp [B]; rw [neg_neg, Real.exp_log ha_pos]
        have hexp_le : Real.exp (-b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ Real.exp (-b * γ * (t n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have h1 : γ * (t n : ℝ) ≤ (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ) := by
            rw [le_div_iff₀ hn_pos]; push_cast; nlinarith [show (0 : ℝ) ≤ (t n : ℝ) by positivity]
          have hb_nn : 0 ≤ b := by dsimp [b]; positivity
          rw [show -b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ) = -b * ((t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) by ring,
            show -b * γ * (t n : ℝ) = -b * (γ * (t n : ℝ)) by ring]
          nlinarith
        have hpow_exp : (1 + Real.exp (-b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ))) ^ (n + 1) ≤
            Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) := by
          have h1 : 1 + Real.exp (-b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ Real.exp (Real.exp (-b * γ * (t n : ℝ))) :=
            calc 1 + Real.exp (-b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ))
                ≤ 1 + Real.exp (-b * γ * (t n : ℝ)) := by linarith
              _ ≤ Real.exp (Real.exp (-b * γ * (t n : ℝ))) := by
                  linarith [Real.add_one_le_exp (Real.exp (-b * γ * (t n : ℝ)))]
          calc (1 + Real.exp (-b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ))) ^ (n + 1)
              ≤ (Real.exp (Real.exp (-b * γ * (t n : ℝ)))) ^ (n + 1) := pow_le_pow_left₀ (by positivity) h1 (n + 1)
            _ = Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) := by rw [← Real.exp_nat_mul]; push_cast; rfl
        have h1 : binReturnProb n (t n) j ≤ a * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) := by
          have h := (le_abs_self _).trans hf.1; rw [sub_le_sub_iff_right, div_le_iff₀ ha_pos] at h
          calc binReturnProb n (t n) j
              ≤ (1 + Real.exp (-b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ))) ^ (n + 1) * a := h
            _ ≤ Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) * a := mul_le_mul_of_nonneg_right hpow_exp ha_pos.le
            _ = a * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) := mul_comm _ _
        have h2 : binBalancedReturnProb n (t n) j ≤ 2 * a * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) := by
          have h := (le_abs_self _).trans hf.2
          have h2a : 0 < 2 * a := mul_pos two_pos ha_pos
          rw [sub_le_sub_iff_right, div_le_iff₀ h2a] at h
          calc binBalancedReturnProb n (t n) j
              ≤ (1 + Real.exp (-b * (t n : ℝ) * ((j + 1 : ℕ) : ℝ) / (n : ℝ))) ^ (n + 1) * (2 * a) := h
            _ ≤ Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) * (2 * a) := mul_le_mul_of_nonneg_right hpow_exp h2a.le
            _ = 2 * a * Real.exp (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ))) := mul_comm _ _
        rw [ha_eq] at h1 h2
        exact ⟨h1.trans (by nlinarith [Real.exp_pos (-B), Real.exp_pos (((n : ℝ) + 1) * Real.exp (-b * γ * (t n : ℝ)))]), h2⟩
      constructor
      · rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 (M n)) (fun j => (j : ℝ) ≤ γ * (n : ℝ))]
        exact by linarith [hS1.1, hS2_bound _ (fun j hj => (hS2_P j hj).1)]
      · rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 (M n)) (fun j => (j : ℝ) ≤ γ * (n : ℝ))]
        exact by linarith [hS1.2, hS2_bound _ (fun j hj => (hS2_P j hj).2)]
    constructor
    · rw [Metric.tendsto_atTop]; intro ε hε; rw [← Filter.eventually_atTop]
      filter_upwards [hboth ε hε, hhyp] with n hn hh
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ =>
        mul_nonneg (div_nonneg (pow_nonneg hh.1 j) (Nat.cast_nonneg _)) (by
          have : 0 ≤ ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n := by positivity
          exact this.trans ((binary_radial_monotonicity n (t n)).2.2 j)))]
      exact hn.1
    · rw [Metric.tendsto_atTop]; intro ε hε; rw [← Filter.eventually_atTop]
      filter_upwards [hboth ε hε, hhyp] with n hn hh
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ =>
        mul_nonneg (div_nonneg (pow_nonneg hh.1 j) (Nat.cast_nonneg _)) (by
          unfold binBalancedReturnProb subsetReturnProb; positivity))]
      exact hn.2

end CircuitSums

end InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve

