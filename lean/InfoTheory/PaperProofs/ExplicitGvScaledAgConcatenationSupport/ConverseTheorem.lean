import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateTheorem

/-!
# Theorem 4 (Sharp Averaged-Chernoff Alphabet Thresholds)

Formalizes Theorem 4 (`thm:converse`):
- Exact KL identity `h(p₁(δ)) - r_crit(δ) = D(p₁(δ) ‖ p₂(δ)) > 0` (eq. `hp1-id`).
- Elementary log-sum-exp convexity in `θ = ln((1+s')/(1-s'))` via Young's inequality,
  implying monotonicity of `Σ(s')` past `s_hi` once `Σ(s_opt) < Σ(s_hi)`.
- Unified three-region averaged-Chernoff lower bound (`theorem4_three_region_converse`)
  combining Lemma 1, Lemma 2, Proposition 1, stochastic dominance, and `B_δ` curvature,
  together with the Proposition 1 collision lower bounds for both Theorem 4(a) (`1 < D < 3`)
  and Theorem 4(b) (constant-`δ` exponent `r / η`).
-/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Finset BigOperators
open scoped Classical

noncomputable section

/-- Averaged lower-tail Chernoff sum `Σ(s') = ∑_{f ∈ C \ {0}} E_α[z(s')^{W_f(α) - δN}]`. -/
def chernoffSum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (δ s' : ℝ) : ℝ :=
  let FinMap : F → Fin m → ZMod 2 := fun a => innerEncode G (iso a)
  let Q : ℕ := Fintype.card F
  let N : ℝ := (n : ℝ) * (m : ℝ)
  ∑ f ∈ Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0),
    (((Q : ℝ) - 1) ^ n)⁻¹ *
      ∑ α : Fin n → {x : F // x ≠ 0},
        (zParam s') ^ ((concatWt FinMap (fun i => (α i).1) f : ℝ) - δ * N)

/-- Exact evaluation of `chernoffSum` at `s' = 0`: `Σ(0) = Q^K - 1 > 1`. -/
lemma chernoffSum_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (δ : ℝ) :
    chernoffSum iso G C δ 0 = (Fintype.card F : ℝ) ^ K - 1 := by
  have hQ2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hQm1_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hQ2
    linarith
  have hz0 : zParam 0 = 1 := by simp [zParam]
  simp only [chernoffSum, hz0, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_subtype_compl,
    show Fintype.card {x : F // x = 0} = 1 from Fintype.card_unique, nsmul_eq_mul, mul_one]
  have hcast : (((Fintype.card F - 1) ^ n : ℕ) : ℝ) = ((Fintype.card F : ℝ) - 1) ^ n := by
    rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast, inv_mul_cancel₀ (pow_ne_zero n hQm1_pos.ne')]
  have hcard : (Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0)).card =
      (Fintype.card F) ^ K - 1 := by
    have h1 := zeroSetCount_eq_small C ∅ (by simp)
    have h2 : Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0) =
        Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0 ∧ ∀ i ∈ (∅ : Finset (Fin n)), f i = 0) := by
      ext f; simp
    rw [h2]
    simpa [zeroSetCount] using h1
  rw [hcard, Nat.cast_sub (Nat.one_le_pow K _ (by omega)), Nat.cast_pow, Nat.cast_one, mul_one]

/-- Exact factorization `Σ(s') = z(s')^{-δN} ∑_{f ∈ C \ {0}} M(s')^{wt(f)}` for `s' ∈ (0, 1)`. -/
lemma chernoffSum_eq_outer_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (δ : ℝ) {s' : ℝ} (hs'0 : 0 < s') (hs'1 : s' < 1) :
    let Q : ℕ := Fintype.card F
    let N : ℝ := (n : ℝ) * (m : ℝ)
    let M : ℝ := ((Q : ℝ) * ZVal G s' - 1) / ((Q : ℝ) - 1)
    chernoffSum iso G C δ s' =
      (zParam s') ^ (-(δ * N)) *
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0), M ^ hammingWt f := by
  intro Q N M
  have hz0 : 0 < zParam s' := div_pos (by linarith) (by linarith)
  simp only [chernoffSum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hterm : ∀ α : Fin n → {x : F // x ≠ 0},
      (zParam s') ^ ((concatWt (fun a => innerEncode G (iso a)) (fun i => (α i).1) f : ℝ) - δ * N) =
        (zParam s') ^ (-(δ * N)) *
          (zParam s') ^ concatWt (fun a => innerEncode G (iso a)) (fun i => (α i).1) f := by
    intro α
    rw [sub_eq_add_neg, Real.rpow_add hz0, Real.rpow_natCast, mul_comm]
  rw [Finset.sum_congr rfl (fun α _ => hterm α), ← Finset.mul_sum, mul_left_comm]
  congr 1
  exact indep_nonzero_mgf iso G s' f

/-- Log-sum-exp convexity via Young's inequality: if `θ₁ < θ₂ < θ₃` and `L(θ₁) < L(θ₂)`,
    then `L(θ₂) < L(θ₃)`, where `L(θ) = ∑ i ∈ S, c_i * exp(θ * a_i)` (`c_i > 0`). -/
lemma log_sum_exp_strict_right {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (c a : ι → ℝ) (hc : ∀ i ∈ S, 0 < c i)
    {θ₁ θ₂ θ₃ : ℝ} (h12 : θ₁ < θ₂) (h23 : θ₂ < θ₃)
    (hinc : ∑ i ∈ S, c i * Real.exp (θ₁ * a i) < ∑ i ∈ S, c i * Real.exp (θ₂ * a i)) :
    ∑ i ∈ S, c i * Real.exp (θ₂ * a i) < ∑ i ∈ S, c i * Real.exp (θ₃ * a i) := by
  set U := ∑ i ∈ S, c i * Real.exp (θ₁ * a i)
  set V := ∑ i ∈ S, c i * Real.exp (θ₃ * a i)
  set W := ∑ i ∈ S, c i * Real.exp (θ₂ * a i)
  have hU : 0 < U := Finset.sum_pos (fun i hi => mul_pos (hc i hi) (Real.exp_pos _)) hS
  have hV : 0 < V := Finset.sum_pos (fun i hi => mul_pos (hc i hi) (Real.exp_pos _)) hS
  have hW : 0 < W := Finset.sum_pos (fun i hi => mul_pos (hc i hi) (Real.exp_pos _)) hS
  set lam : ℝ := (θ₂ - θ₁) / (θ₃ - θ₁)
  have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
  have hlam1 : lam < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h1lam : 0 < 1 - lam := by linarith
  have hθ2 : θ₂ = (1 - lam) * θ₁ + lam * θ₃ := by
    simp only [lam]; field_simp [(show θ₃ - θ₁ ≠ 0 by linarith)]; ring
  -- Hölder via Young's inequality: `W ≤ U^{1 - lam} * V^lam`
  have hholder : W ≤ U ^ (1 - lam) * V ^ lam := by
    have hnorm : ∑ i ∈ S, (c i * Real.exp (θ₁ * a i) / U) ^ (1 - lam) *
        (c i * Real.exp (θ₃ * a i) / V) ^ lam ≤ 1 := by
      calc ∑ i ∈ S, (c i * Real.exp (θ₁ * a i) / U) ^ (1 - lam) *
              (c i * Real.exp (θ₃ * a i) / V) ^ lam
          ≤ ∑ i ∈ S, ((1 - lam) * (c i * Real.exp (θ₁ * a i) / U) +
              lam * (c i * Real.exp (θ₃ * a i) / V)) := by
            apply Finset.sum_le_sum
            intro i hi
            exact Real.geom_mean_le_arith_mean2_weighted h1lam.le hlam0.le
              (div_nonneg (mul_nonneg (hc i hi).le (Real.exp_pos _).le) hU.le)
              (div_nonneg (mul_nonneg (hc i hi).le (Real.exp_pos _).le) hV.le) (by ring)
        _ = (1 - lam) * (U / U) + lam * (V / V) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              ← Finset.sum_div, ← Finset.sum_div]
        _ = 1 := by rw [div_self hU.ne', div_self hV.ne']; ring
    have hterm : ∀ i ∈ S, c i * Real.exp (θ₂ * a i) =
        (U ^ (1 - lam) * V ^ lam) *
          ((c i * Real.exp (θ₁ * a i) / U) ^ (1 - lam) *
           (c i * Real.exp (θ₃ * a i) / V) ^ lam) := by
      intro i hi
      have hci : 0 < c i := hc i hi
      rw [Real.div_rpow (mul_nonneg hci.le (Real.exp_pos _).le) hU.le,
        Real.div_rpow (mul_nonneg hci.le (Real.exp_pos _).le) hV.le]
      have hU_ne : U ^ (1 - lam) ≠ 0 := (Real.rpow_pos_of_pos hU _).ne'
      have hV_ne : V ^ lam ≠ 0 := (Real.rpow_pos_of_pos hV _).ne'
      have hcancel : (U ^ (1 - lam) * V ^ lam) *
          ((c i * Real.exp (θ₁ * a i)) ^ (1 - lam) / U ^ (1 - lam) *
           ((c i * Real.exp (θ₃ * a i)) ^ lam / V ^ lam)) =
          (c i * Real.exp (θ₁ * a i)) ^ (1 - lam) * (c i * Real.exp (θ₃ * a i)) ^ lam := by
        field_simp [hU_ne, hV_ne]
      rw [hcancel, Real.mul_rpow hci.le (Real.exp_pos _).le,
        Real.mul_rpow hci.le (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
      have hrearr : c i ^ (1 - lam) * Real.exp (θ₁ * a i * (1 - lam)) *
          (c i ^ lam * Real.exp (θ₃ * a i * lam)) =
          (c i ^ (1 - lam) * c i ^ lam) *
          (Real.exp (θ₁ * a i * (1 - lam)) * Real.exp (θ₃ * a i * lam)) := by ring
      rw [hrearr, ← Real.rpow_add hci, show 1 - lam + lam = 1 by ring, Real.rpow_one,
        ← Real.exp_add, hθ2]
      congr 2; ring
    calc W = (U ^ (1 - lam) * V ^ lam) *
            ∑ i ∈ S, (c i * Real.exp (θ₁ * a i) / U) ^ (1 - lam) *
              (c i * Real.exp (θ₃ * a i) / V) ^ lam := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm
      _ ≤ (U ^ (1 - lam) * V ^ lam) * 1 :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = U ^ (1 - lam) * V ^ lam := mul_one _
  -- If `V ≤ W`, then `W ≤ U^{1-lam} V^lam < W^{1-lam} W^lam = W`, contradiction!
  by_contra hle
  push Not at hle
  have h1 : U ^ (1 - lam) < W ^ (1 - lam) := Real.rpow_lt_rpow hU.le hinc h1lam
  have h2 : V ^ lam ≤ W ^ lam := Real.rpow_le_rpow hV.le hle hlam0.le
  have h3 : U ^ (1 - lam) * V ^ lam < W ^ (1 - lam) * W ^ lam := by
    calc U ^ (1 - lam) * V ^ lam
        ≤ U ^ (1 - lam) * W ^ lam := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hU _).le
      _ < W ^ (1 - lam) * W ^ lam := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hW _)
  rw [← Real.rpow_add hW, show 1 - lam + lam = 1 by ring, Real.rpow_one] at h3
  linarith

/-- Monotonicity of `chernoffSum` past `s_hi`: if `0 < s_opt < s_hi < s' < 1` and
    `Σ(s_opt) < Σ(s_hi)`, then `Σ(s_hi) < Σ(s')`. -/
lemma chernoffSum_strict_right {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (δ : ℝ)
    {s_opt s_hi s' : ℝ} (h0 : 0 < s_opt) (h12 : s_opt < s_hi) (h23 : s_hi < s') (h3 : s' < 1)
    (hinc : chernoffSum iso G C δ s_opt < chernoffSum iso G C δ s_hi) :
    chernoffSum iso G C δ s_hi < chernoffSum iso G C δ s' := by
  have hQ2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hQm1_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hQ2
    linarith
  -- Rewrite `chernoffSum` as a sum over `(f, α) ∈ nzCode ×ˢ univ` of `c * exp(θ * (δN - W_f(α)))`
  set nzCode := Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0)
  have hnz_ne : nzCode.Nonempty := by
    have hcard : Fintype.card C.code = (Fintype.card F) ^ K := by
      rw [Module.card_eq_pow_finrank (K := F), C.finrank_eq]
    have hgt1 : 1 < Fintype.card C.code := by
      rw [hcard]
      exact lt_of_lt_of_le (by norm_num) (le_trans hQ2 (Nat.le_self_pow (by have := C.hK_pos; omega) _))
    obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card hgt1 (0 : C.code)
    exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, fun h0 => hx (Subtype.ext h0)⟩⟩
  have halpha_ne : (Finset.univ : Finset (Fin n → {x : F // x ≠ 0})).Nonempty := by
    have : Nonempty {x : F // x ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
    exact Finset.univ_nonempty
  set S := nzCode ×ˢ (Finset.univ : Finset (Fin n → {x : F // x ≠ 0}))
  have hS_ne : S.Nonempty := Finset.Nonempty.product hnz_ne halpha_ne
  let c : (Fin n → F) × (Fin n → {x : F // x ≠ 0}) → ℝ := fun _ => (((Fintype.card F : ℝ) - 1) ^ n)⁻¹
  let a : (Fin n → F) × (Fin n → {x : F // x ≠ 0}) → ℝ := fun p =>
    δ * ((n : ℝ) * (m : ℝ)) - (concatWt (fun x => innerEncode G (iso x)) (fun i => (p.2 i).1) p.1 : ℝ)
  have hrepr : ∀ t : ℝ, 0 < t → t < 1 →
      chernoffSum iso G C δ t = ∑ p ∈ S, c p * Real.exp (thetaParam t * a p) := by
    intro t ht0 ht1
    have hzt : 0 < zParam t := div_pos (by linarith) (by linarith)
    simp only [chernoffSum, S, Finset.sum_product, c, a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun α _ => ?_
    congr 1
    rw [Real.rpow_def_of_pos hzt]
    congr 1
    have hlogz : Real.log (zParam t) = -thetaParam t := by
      simp only [thetaParam, one_div, Real.log_inv, neg_neg]
    rw [hlogz]; ring
  -- `thetaParam` is strictly increasing on `(0, 1)`
  have hθ_mono : ∀ {u v : ℝ}, 0 < u → u < v → v < 1 → thetaParam u < thetaParam v := by
    intro u v hu0 huv hv1
    simp only [thetaParam, zParam, one_div, inv_div]
    apply Real.log_lt_log (div_pos (by linarith) (by linarith))
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  rw [hrepr s_hi (lt_trans h0 h12) (lt_trans h23 h3), hrepr s' (lt_trans (lt_trans h0 h12) h23) h3]
  rw [hrepr s_opt h0 (lt_trans (lt_trans h12 h23) h3), hrepr s_hi (lt_trans h0 h12) (lt_trans h23 h3)] at hinc
  exact log_sum_exp_strict_right S hS_ne c a (fun _ _ => by simp only [c]; positivity)
    (hθ_mono h0 h12 (lt_trans h23 h3)) (hθ_mono (lt_trans h0 h12) h23 h3) hinc

/-! ### Theorem 4(b): Exact KL Identity `h(p₁(δ)) - r_crit(δ) = D(p₁(δ) ‖ p₂(δ))` (eq. `hp1-id`) -/

/-- **Theorem 4(b) (Exact KL Identity — eq. `hp1-id`).**
    For every `δ ∈ (0, 1/2)` with `s = 1 - 2δ`, `p₁ = collP1 s`, `p₂ = collP2 s`:
    `h(p₁) - r_crit(δ) = D(p₁ ‖ p₂) > 0`. -/
theorem theorem4b_hp1_identity {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let s := 1 - 2 * δ
    binEnt (collP1 s) - rCrit δ = binKL (collP1 s) (collP2 s) ∧
    0 < binKL (collP1 s) (collP2 s) := by
  intro s
  have hs0 : 0 < s := by simp only [s]; linarith
  have hs1 : s < 1 := by simp only [s]; linarith
  obtain ⟨ht0, ht1, _, h1t, hp2_pos, hp2_lt_p1, hp1_lt_half⟩ := prop1_algebraic_ids hs0 hs1
  set t := collT s
  set p1 := collP1 s
  set p2 := collP2 s
  have hp1_pos : 0 < p1 := lt_trans hp2_pos hp2_lt_p1
  have hp1_lt1 : p1 < 1 := by linarith
  have hp2_lt1 : p2 < 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1p1 : 1 - p1 = 1 / (1 + t) := by
    change 1 - t / (1 + t) = 1 / (1 + t)
    field_simp [(show 1 + t ≠ 0 by positivity)]; ring
  have h1p2 : 1 - p2 = 1 / (1 + t ^ 2) := by
    change 1 - t ^ 2 / (1 + t ^ 2) = 1 / (1 + t ^ 2)
    field_simp [(show 1 + t ^ 2 ≠ 0 by positivity)]; ring
  -- `rCrit δ = log2 (1 + s) = 2 log2 (1 + t) - log2 (1 + t^2)`
  have hrcrit_eq : rCrit δ = 2 * log2 (1 + t) - log2 (1 + t ^ 2) := by
    have h1s : 1 + s = 2 * (1 - δ) := by simp only [s]; ring
    have hr1 : rCrit δ = log2 (1 + s) := by
      rw [rCrit, h1s, log2, log2, Real.log_mul (by norm_num) (by linarith), add_div,
        div_self hlog2.ne']
    rw [hr1, ← h1t, log2, log2, log2, Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast; field_simp [hlog2.ne']
  -- `binEnt p1 = log2 (1 + t) - p1 * log2 t`
  have hbinEnt_p1 : binEnt p1 = log2 (1 + t) - p1 * log2 t := by
    have hdef : binEnt p1 = -p1 * log2 p1 - (1 - p1) * log2 (1 - p1) := by
      simp only [binEnt, not_or.mpr ⟨not_le.mpr hp1_pos, not_le.mpr hp1_lt1⟩, if_false]
    rw [hdef, h1p1]
    have hlp1 : log2 p1 = log2 t - log2 (1 + t) := by
      change log2 (t / (1 + t)) = log2 t - log2 (1 + t)
      rw [log2, log2, log2, Real.log_div ht0.ne' (show 1 + t ≠ 0 by positivity), sub_div]
    have hl1p1 : log2 (1 / (1 + t)) = -log2 (1 + t) := by
      simp only [log2, one_div, Real.log_inv, neg_div]
    rw [hlp1, hl1p1]
    have hsum1 : p1 + 1 / (1 + t) = 1 := by linarith [h1p1]
    linear_combination hsum1 * log2 (1 + t)
  -- `binKL p1 p2 = -binEnt p1 - 2 p1 log2 t + log2 (1 + t^2)`
  have hKL_eq : binKL p1 p2 = -binEnt p1 - 2 * p1 * log2 t + log2 (1 + t ^ 2) := by
    have hdef : binEnt p1 = -p1 * log2 p1 - (1 - p1) * log2 (1 - p1) := by
      simp only [binEnt, not_or.mpr ⟨not_le.mpr hp1_pos, not_le.mpr hp1_lt1⟩, if_false]
    rw [binKL, hdef]
    have h1 : log2 (p1 / p2) = log2 p1 - log2 p2 := by
      simp only [log2, Real.log_div hp1_pos.ne' hp2_pos.ne', sub_div]
    have h2 : log2 ((1 - p1) / (1 - p2)) = log2 (1 - p1) - log2 (1 - p2) := by
      rw [log2, log2, log2, Real.log_div (show 1 - p1 ≠ 0 by linarith [hp1_lt1])
        (show 1 - p2 ≠ 0 by linarith [hp2_lt1]), sub_div]
    have hlp2 : log2 p2 = 2 * log2 t - log2 (1 + t ^ 2) := by
      change log2 (t ^ 2 / (1 + t ^ 2)) = 2 * log2 t - log2 (1 + t ^ 2)
      rw [log2, log2, log2, Real.log_div (sq_pos_of_pos ht0).ne' (by positivity),
        Real.log_pow, sub_div]
      push_cast; ring
    have hl1p2 : log2 (1 - p2) = -log2 (1 + t ^ 2) := by
      rw [h1p2]; simp only [log2, one_div, Real.log_inv, neg_div]
    rw [h1, h2, hlp2, hl1p2]; ring
  constructor
  · linarith [hrcrit_eq, hbinEnt_p1, hKL_eq]
  · -- Strict positivity of `D(p₁ ‖ p₂)` since `p₁ ≠ p₂` (Gibbs strict inequality)
    have h1 := Real.log_lt_sub_one_of_pos (div_pos hp2_pos hp1_pos)
      (by intro heq; have := (div_eq_one_iff_eq hp1_pos.ne').mp heq; linarith)
    have h2 := Real.log_lt_sub_one_of_pos (div_pos (show 0 < 1 - p2 by linarith) (show 0 < 1 - p1 by linarith))
      (by intro heq; have := (div_eq_one_iff_eq (show 1 - p1 ≠ 0 by linarith)).mp heq; linarith)
    have hm1 : p1 * Real.log (p2 / p1) < p1 * (p2 / p1 - 1) := mul_lt_mul_of_pos_left h1 hp1_pos
    have hm2 : (1 - p1) * Real.log ((1 - p2) / (1 - p1)) < (1 - p1) * ((1 - p2) / (1 - p1) - 1) :=
      mul_lt_mul_of_pos_left h2 (by linarith)
    have hcancel : p1 * (p2 / p1 - 1) + (1 - p1) * ((1 - p2) / (1 - p1) - 1) = 0 := by
      field_simp [hp1_pos.ne', (show 1 - p1 ≠ 0 by linarith)]; ring
    have hneg : p1 * Real.log (p2 / p1) + (1 - p1) * Real.log ((1 - p2) / (1 - p1)) < 0 := by linarith
    have hinv1 : Real.log (p1 / p2) = -Real.log (p2 / p1) := by rw [← Real.log_inv, inv_div]
    have hinv2 : Real.log ((1 - p1) / (1 - p2)) = -Real.log ((1 - p2) / (1 - p1)) := by
      rw [← Real.log_inv, inv_div]
    rw [binKL, log2, log2, hinv1, hinv2]
    have hnum : 0 < p1 * -Real.log (p2 / p1) + (1 - p1) * -Real.log ((1 - p2) / (1 - p1)) := by linarith
    have hcomb : p1 * (-Real.log (p2 / p1) / Real.log 2) +
        (1 - p1) * (-Real.log ((1 - p2) / (1 - p1)) / Real.log 2) =
        (p1 * -Real.log (p2 / p1) + (1 - p1) * -Real.log ((1 - p2) / (1 - p1))) / Real.log 2 := by ring
    rw [hcomb]
    exact div_pos hnum hlog2

/-! ### Unified Three-Region Averaged-Chernoff Converse (Theorem 4(a) & 4(b)) -/

/-- Lower bound on `log₂ Σ(s') / N` for any `s' ∈ (0, 1)` via Lemma 2 and Lemma 1. -/
lemma chernoffSum_lower_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (hm : 1 ≤ m) (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (hg_half : g ≤ (K + 1) / 2)
    {δ s' : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hs'0 : 0 < s') (hs'1 : s' < 1)
    (hM_pos : 0 < ((Fintype.card F : ℝ) * ZVal G s' - 1) / ((Fintype.card F : ℝ) - 1))
    (hM_lt1 : ((Fintype.card F : ℝ) * ZVal G s' - 1) / ((Fintype.card F : ℝ) - 1) < 1)
    {c_low : ℝ} (hc_pos : 0 < c_low)
    (hc_le : c_low ≤ (1 - ((Fintype.card F : ℝ) ^ ((K : ℝ) / 2))⁻¹) *
      binTailLe n (q0Param (Fintype.card F) (((Fintype.card F : ℝ) * ZVal G s' - 1) / ((Fintype.card F : ℝ) - 1))) (K / 2)) :
    let N : ℝ := (n : ℝ) * (m : ℝ)
    (k : ℝ) / (m : ℝ) * ((K : ℝ) / (n : ℝ)) + Bdelta δ s' +
      log2 (1 + EsVal G s') / (m : ℝ) + log2 c_low / N ≤
      log2 (chernoffSum iso G C δ s') / N := by
  intro N
  have hQ_eq : Fintype.card F = 2 ^ k := by
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hQ2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by have := C.hmu_lt; omega
    positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hN_pos : 0 < N := mul_pos hn_pos hm_pos
  have hz0 : 0 < zParam s' := div_pos (by linarith) (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M := ((Fintype.card F : ℝ) * ZVal G s' - 1) / ((Fintype.card F : ℝ) - 1)
  have hZtM : Ztilde (Fintype.card F) M = ZVal G s' := Ztilde_M_eq_Z hQ2 (ZVal G s')
  have hL2 := lemma2_outer_count_half C hM_pos hM_lt1 hg_half
  dsimp only at hL2
  rw [hZtM] at hL2
  have hZ_pos : 0 < ZVal G s' := by rw [← hZtM]; exact Ztilde_pos hQ2 hM_pos hM_lt1
  have hden_pos : 0 < (Fintype.card F : ℝ) ^ K * (ZVal G s') ^ n := by positivity
  have hsum_ge : c_low * ((Fintype.card F : ℝ) ^ K * (ZVal G s') ^ n) ≤
      ∑ f ∈ Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0), M ^ hammingWt f := by
    have h1 := (le_div_iff₀ hden_pos).mp (le_trans hc_le hL2)
    exact h1
  have hSum_ge : c_low * ((zParam s') ^ (-(δ * N)) * ((Fintype.card F : ℝ) ^ K * (ZVal G s') ^ n)) ≤
      chernoffSum iso G C δ s' := by
    rw [chernoffSum_eq_outer_sum iso G C δ hs'0 hs'1]
    have h1 := mul_le_mul_of_nonneg_left hsum_ge (Real.rpow_pos_of_pos hz0 (-(δ * N))).le
    linarith
  have hprod_pos : 0 < c_low * ((zParam s') ^ (-(δ * N)) * ((Fintype.card F : ℝ) ^ K * (ZVal G s') ^ n)) := by
    positivity
  have hlog_ge : log2 (c_low * ((zParam s') ^ (-(δ * N)) * ((Fintype.card F : ℝ) ^ K * (ZVal G s') ^ n))) ≤
      log2 (chernoffSum iso G C δ s') := by
    rw [log2, log2]
    exact div_le_div_of_nonneg_right (Real.log_le_log hprod_pos hSum_ge) hlog2.le
  -- Expand the log of the product using Lemma 1 (`ZVal G s' = UParam m s' * (1 + EsVal G s')`)
  have hwalsh := lemma1_walsh_Z G (show 1 + s' ≠ 0 by linarith)
  have hE_nn : 0 ≤ EsVal G s' := EsVal_nonneg G hs'0.le
  have hlog_exp : log2 (c_low * ((zParam s') ^ (-(δ * N)) * ((Fintype.card F : ℝ) ^ K * (ZVal G s') ^ n))) / N =
      (k : ℝ) / (m : ℝ) * ((K : ℝ) / (n : ℝ)) + Bdelta δ s' +
      log2 (1 + EsVal G s') / (m : ℝ) + log2 c_low / N := by
    have hlogQ : log2 (Fintype.card F : ℝ) = (k : ℝ) := by
      rw [hQ_eq, Nat.cast_pow, Nat.cast_ofNat, log2, Real.log_pow, mul_div_cancel_right₀ _ hlog2.ne']
    have hlogU : log2 (UParam m s') = -(m : ℝ) * log2 (1 + s') := by
      rw [UParam, log2, log2, Real.log_inv, Real.log_pow]; ring
    have hlogZ : log2 (ZVal G s') = -(m : ℝ) * log2 (1 + s') + log2 (1 + EsVal G s') := by
      rw [hwalsh, log2, Real.log_mul (by rw [UParam]; positivity) (by linarith), add_div]
      change log2 (UParam m s') + log2 (1 + EsVal G s') = _
      rw [hlogU]
    have hlogz : log2 (zParam s') = log2 (1 - s') - log2 (1 + s') := by
      rw [zParam, log2, log2, log2, Real.log_div (by linarith) (by linarith), sub_div]
    have hlog_all : log2 (c_low * ((zParam s') ^ (-(δ * N)) * ((Fintype.card F : ℝ) ^ K * (ZVal G s') ^ n))) =
        log2 c_low + (-(δ * N)) * log2 (zParam s') +
        (K : ℝ) * log2 (Fintype.card F : ℝ) + (n : ℝ) * log2 (ZVal G s') := by
      rw [log2, Real.log_mul hc_pos.ne' (by positivity),
        Real.log_mul (Real.rpow_pos_of_pos hz0 _).ne' (by positivity),
        Real.log_mul (by positivity) (pow_pos hZ_pos n).ne',
        Real.log_rpow hz0, Real.log_pow, Real.log_pow]
      simp only [log2]; ring
    rw [hlog_all, hlogQ, hlogZ, hlogz, Bdelta]
    simp only [N]
    field_simp [hn_pos.ne', hm_pos.ne']
    ring
  rw [← hlog_exp]
  exact div_le_div_of_nonneg_right hlog_ge hN_pos.le

/-- **Theorem 4 (Unified Three-Region Averaged-Chernoff Converse).**
    Covers both Theorem 4(a) (low-rate `1 < D < 3`, with `γ_gap = x^4`) and Theorem 4(b)
    (constant-`δ` exponent `r / η`, with `γ_gap = ε`):
    whenever `s_lo < s_opt < s_hi` in `(0, 1)` satisfy the three-region exponent conditions
    (curvature outside `[s_lo, s_hi]`, Proposition 1 collision lower bound inside `[s_lo, s_hi]`,
    and outer-code tail control at `s_opt`), every `s' ∈ [0, 1)` satisfies
    `chernoffSum iso G C δ s' ≥ 2^(γ_gap * N / 2) > 1`. -/
theorem theorem4_three_region_converse {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (hm : 1 ≤ m) (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (hg_half : g ≤ (K + 1) / 2)
    {δ s_lo s_hi γ_gap : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hγ_pos : 0 < γ_gap)
    (hslo0 : 0 < s_lo) (hslo_lt : s_lo < 1 - 2 * δ)
    (hshi_gt : 1 - 2 * δ < s_hi) (hshi1 : s_hi < 1)
    -- Rate offset: `r K / n + B_δ(s_opt) ≥ -γ_gap - γ_gap / 4` (e.g. `= -γ_gap - O(1/n)`)
    (hrate_low : -γ_gap - γ_gap / 4 ≤
      (k : ℝ) / (m : ℝ) * ((K : ℝ) / (n : ℝ)) + Bdelta δ (1 - 2 * δ))
    -- Upper bound at `s_opt` (for the right-region convexity comparison)
    (hupper_opt : log2 (chernoffSum iso G C δ (1 - 2 * δ)) / ((n : ℝ) * (m : ℝ)) ≤
      (k : ℝ) / (m : ℝ) * ((K : ℝ) / (n : ℝ)) + Bdelta δ (1 - 2 * δ) +
        log2 (1 + EsVal G (1 - 2 * δ)) / (m : ℝ) + γ_gap / 2)
    -- Uniform `M(s') ∈ (0, 1)` and outer lower-tail factor `c_low` on `(0, s_hi]`
    {c_low : ℝ} (hc_pos : 0 < c_low)
    (hc_err : -(γ_gap / 4) ≤ log2 c_low / ((n : ℝ) * (m : ℝ)))
    (hM_range : ∀ s' : ℝ, 0 < s' → s' ≤ s_hi →
      0 < ((Fintype.card F : ℝ) * ZVal G s' - 1) / ((Fintype.card F : ℝ) - 1) ∧
      ((Fintype.card F : ℝ) * ZVal G s' - 1) / ((Fintype.card F : ℝ) - 1) < 1 ∧
      c_low ≤ (1 - ((Fintype.card F : ℝ) ^ ((K : ℝ) / 2))⁻¹) *
        binTailLe n (q0Param (Fintype.card F)
          (((Fintype.card F : ℝ) * ZVal G s' - 1) / ((Fintype.card F : ℝ) - 1))) (K / 2))
    -- Region 1 (left) and boundary `s_hi`: `B_δ` curvature `≥ 2 γ_gap`
    (hB_left : ∀ s' : ℝ, 0 < s' → s' ≤ s_lo → 2 * γ_gap ≤ Bdelta δ s' - Bdelta δ (1 - 2 * δ))
    (hB_hi : 2 * γ_gap ≤ Bdelta δ s_hi - Bdelta δ (1 - 2 * δ))
    -- Region 2 (middle `[s_lo, s_hi]`): Proposition 1 collision lower bound `≥ 2 γ_gap`
    (hcoll_mid : ∀ s' : ℝ, s_lo ≤ s' → s' ≤ s_hi → 2 * γ_gap ≤ log2 (1 + EsVal G s') / (m : ℝ))
    -- Boundary `s' = 0`: `Q^K - 1 ≥ 2^{γ_gap * N / 2}`
    (hzero_ge : (2 : ℝ) ^ (γ_gap * ((n : ℝ) * (m : ℝ)) / 2) ≤ (Fintype.card F : ℝ) ^ K - 1) :
    ∀ s' : ℝ, 0 ≤ s' → s' < 1 →
      (2 : ℝ) ^ (γ_gap * ((n : ℝ) * (m : ℝ)) / 2) ≤ chernoffSum iso G C δ s' := by
  intro s' hs'0 hs'1
  set s_opt := 1 - 2 * δ
  set N := (n : ℝ) * (m : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by have := C.hmu_lt; omega
    positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hN_pos : 0 < N := mul_pos hn_pos hm_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Helper: convert `γ_gap / 2 ≤ log2 x / N` into `2^{γ_gap * N / 2} ≤ x`
  have hfrom_log : ∀ x : ℝ, 0 < x → γ_gap / 2 ≤ log2 x / N →
      (2 : ℝ) ^ (γ_gap * N / 2) ≤ x := by
    intro x hx hle
    rw [le_div_iff₀ hN_pos, log2, le_div_iff₀ hlog2] at hle
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc Real.exp (Real.log 2 * (γ_gap * N / 2))
        ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by linarith)
      _ = x := Real.exp_log hx
  have hSum_pos : ∀ t : ℝ, 0 < t → t < 1 → 0 < chernoffSum iso G C δ t := by
    intro t ht0 ht1
    have hzt : 0 < zParam t := div_pos (by linarith) (by linarith)
    rw [chernoffSum_eq_outer_sum iso G C δ ht0 ht1]
    have hQ2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hQm1_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hQ2
      linarith
    have hnz_ne : (Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0)).Nonempty := by
      have hcard : Fintype.card C.code = (Fintype.card F) ^ K := by
        rw [Module.card_eq_pow_finrank (K := F), C.finrank_eq]
      have hgt1 : 1 < Fintype.card C.code := by
        rw [hcard]
        exact lt_of_lt_of_le (by norm_num) (le_trans hQ2 (Nat.le_self_pow (by have := C.hK_pos; omega) _))
      obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card hgt1 (0 : C.code)
      exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, fun h0 => hx (Subtype.ext h0)⟩⟩
    apply mul_pos (Real.rpow_pos_of_pos hzt _)
    apply Finset.sum_pos _ hnz_ne
    intro f _
    -- Even without `M > 0`, `∑_{α} z^{W_f(α)} > 0` directly from `indep_nonzero_mgf`!
    rw [← indep_nonzero_mgf iso G t f]
    apply mul_pos (by positivity)
    apply Finset.sum_pos (fun _ _ => pow_pos hzt _)
    have : Nonempty {x : F // x ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
    exact Finset.univ_nonempty
  -- Case 0: `s' = 0`
  by_cases h0 : s' = 0
  · subst h0
    rw [chernoffSum_zero]
    exact hzero_ge
  have hs'_pos : 0 < s' := lt_of_le_of_ne hs'0 (Ne.symm h0)
  -- Case 1: `0 < s' ≤ s_lo`
  by_cases hleft : s' ≤ s_lo
  · obtain ⟨hMpos, hMlt1, hc⟩ := hM_range s' hs'_pos (le_trans hleft (le_trans hslo_lt.le hshi_gt.le))
    have hlb := chernoffSum_lower_bound hm iso G C hg_half hδ0 hδ1 hs'_pos hs'1 hMpos hMlt1 hc_pos hc
    have hE_nn : 0 ≤ EsVal G s' := EsVal_nonneg G hs'_pos.le
    have hlogE_nn : 0 ≤ log2 (1 + EsVal G s') / (m : ℝ) := by
      rw [log2]
      exact div_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le) hm_pos.le
    have hB := hB_left s' hs'_pos hleft
    exact hfrom_log _ (hSum_pos s' hs'_pos hs'1) (by linarith)
  push Not at hleft
  -- Case 2: `s_lo < s' ≤ s_hi`
  by_cases hmid : s' ≤ s_hi
  · obtain ⟨hMpos, hMlt1, hc⟩ := hM_range s' hs'_pos hmid
    have hlb := chernoffSum_lower_bound hm iso G C hg_half hδ0 hδ1 hs'_pos hs'1 hMpos hMlt1 hc_pos hc
    have hB_nn : 0 ≤ Bdelta δ s' - Bdelta δ s_opt := by
      have h1 := Bdelta_sub_opt_ge hδ0 hδ1 hs'_pos.le hs'1
      have h2 : 0 ≤ (1 - (1 - 2 * δ) ^ 2) / (2 * Real.log 2) * (s' - (1 - 2 * δ)) ^ 2 := by
        have : 0 < 1 - (1 - 2 * δ) ^ 2 := by nlinarith
        positivity
      linarith
    have hcoll := hcoll_mid s' hleft.le hmid
    exact hfrom_log _ (hSum_pos s' hs'_pos hs'1) (by linarith)
  push Not at hmid
  -- Case 3: `s_hi < s' < 1` — use monotonicity of `E_s(G)` + log-sum-exp convexity in `θ`!
  have hsopt_pos : 0 < s_opt := by simp only [s_opt]; linarith
  have hshi_pos : 0 < s_hi := lt_trans hsopt_pos hshi_gt
  obtain ⟨hMpos, hMlt1, hc⟩ := hM_range s_hi hshi_pos le_rfl
  have hlb_hi := chernoffSum_lower_bound hm iso G C hg_half hδ0 hδ1 hshi_pos hshi1 hMpos hMlt1 hc_pos hc
  -- Monotonicity of `E_s(G)`: `EsVal G s_opt ≤ EsVal G s_hi`
  have hE_mono : EsVal G s_opt ≤ EsVal G s_hi := by
    apply Finset.sum_le_sum
    intro v _
    exact pow_le_pow_left₀ hsopt_pos.le hshi_gt.le _
  have hlogE_mono : log2 (1 + EsVal G s_opt) / (m : ℝ) ≤ log2 (1 + EsVal G s_hi) / (m : ℝ) := by
    have hE_nn : 0 ≤ EsVal G s_opt := EsVal_nonneg G hsopt_pos.le
    rw [log2, log2]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) hlog2.le) hm_pos.le
  -- Therefore `log2 Σ(s_opt) / N < log2 Σ(s_hi) / N`, so `Σ(s_opt) < Σ(s_hi)`
  have hlog_inc : log2 (chernoffSum iso G C δ s_opt) / N < log2 (chernoffSum iso G C δ s_hi) / N := by
    linarith [hupper_opt, hlb_hi, hB_hi, hc_err, hlogE_mono]
  have hSum_inc : chernoffSum iso G C δ s_opt < chernoffSum iso G C δ s_hi := by
    have h1 : log2 (chernoffSum iso G C δ s_opt) < log2 (chernoffSum iso G C δ s_hi) :=
      (div_lt_div_iff_of_pos_right hN_pos).mp hlog_inc
    have h2 : Real.log (chernoffSum iso G C δ s_opt) < Real.log (chernoffSum iso G C δ s_hi) :=
      (div_lt_div_iff_of_pos_right hlog2).mp h1
    exact (Real.log_lt_log_iff (hSum_pos s_opt hsopt_pos (by simp only [s_opt]; linarith))
      (hSum_pos s_hi hshi_pos hshi1)).mp h2
  -- By convexity in `θ`, `Σ(s_hi) < Σ(s')`, and `Σ(s_hi) ≥ 2^{γ_gap * N / 2}`!
  have hSum_s'_gt : chernoffSum iso G C δ s_hi < chernoffSum iso G C δ s' :=
    chernoffSum_strict_right iso G C δ hsopt_pos hshi_gt hmid hs'1 hSum_inc
  have hE_hi_nn : 0 ≤ log2 (1 + EsVal G s_hi) / (m : ℝ) := by
    have h1 : 0 ≤ EsVal G s_hi := EsVal_nonneg G hshi_pos.le
    rw [log2]
    exact div_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le) hm_pos.le
  have hSum_hi_ge : (2 : ℝ) ^ (γ_gap * N / 2) ≤ chernoffSum iso G C δ s_hi :=
    hfrom_log _ (hSum_pos s_hi hshi_pos hshi1) (by linarith [hlb_hi, hB_hi, hrate_low, hc_err, hE_hi_nn])
  exact le_trans hSum_hi_ge hSum_s'_gt.le

end

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation
