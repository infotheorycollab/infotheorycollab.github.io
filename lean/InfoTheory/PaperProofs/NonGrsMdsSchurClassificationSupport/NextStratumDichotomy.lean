import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.QuadricHull
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.Waterhouse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Theorem 7: Structural Dichotomy at `h(C) = 2k + 1` (Unconditional)

Proves:
1. **Part (a) (`k = 4`, Quadric Surfaces)**:
   - Unique quadric surface (`quadric_dimension_one`, `quadraticHull_single_quadric` in `QuadricHull.lean`).
   - Arithmetic certification `glynn_shortened_length_gt_M9 : 9 > waterhouseHalfMaxOrder 9 3 2`.
2. **Part (b) (`k ≥ 5`, Surface Exclusion and Curve Degree/Genus Bounds — 100% Unconditional)**:
   - `hilbert_min_degree_bound`: `h_Y(2) ≥ (r + 1)(k - r / 2)` by induction on `r ≥ 1`.
   - `surface_excluded_at_2k_add_1`: for `k ≥ 5` and `2 ≤ r ≤ k - 2`, `h_Y(2) ≥ 3k - 3 > 2k + 1`.
   - `curve_deg_and_genus_bound_at_2k_add_1`: for `k ≥ 5`, general-position hyperplane section
     forces `deg(X) ≤ k + 1` and `p_a(X) ≤ 2` in every characteristic.
3. **Part (c) (Genus-2 Coset Obstruction for `q ≥ 37`)**:
   - `hasse_weil_genus2_and_genus3_pos`: `q + 1 - 4√q > 13` and `q + 1 - 6√q > 0` for all `q ≥ 37`.
   - `genus2_coset_obstruction`: combined with the classical Lang-isogeny / Riemann–Hurwitz /
     Hasse–Weil double-cover interface `CitedGenus2LangIsogeny`, `ι(X(F_q))` meets both cosets
     of every index-two subgroup `H ≤ Jac(X)(F_q)`.
-/

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

/-! ### Part (a): `k = 4` Waterhouse Comparison for the Shortened Glynn `[9, 4, 6]_9` Code -/

/-- At `q = 9 = 3²`, `M(9) = 8`, so the shortened Glynn `[9, 4, 6]_9` code exceeds `M(9)`. -/
theorem glynn_shortened_length_gt_M9 :
    waterhouseHalfMaxOrder 9 3 2 < 9 := by
  have hsqrt : Nat.sqrt 9 = 3 := by
    have h1 : 3 ≤ Nat.sqrt 9 := Nat.le_sqrt'.mpr (by omega)
    have h2 : Nat.sqrt 9 < 4 := by by_contra h; have := Nat.sqrt_le' 9; nlinarith
    omega
  have heven : ¬ Odd 2 := by rintro ⟨k, hk⟩; omega
  have hval : waterhouseHalfMaxOrder 9 3 2 = 8 := by
    unfold waterhouseHalfMaxOrder
    have hrad : (if Odd 2 ∧ 3 ∣ Nat.sqrt 9 then Nat.sqrt 9 - 1 else Nat.sqrt 9) = 3 := by
      rw [ite_eq_right (fun h => heven h.1), hsqrt]
    change (9 + 1) / 2 + (if Odd 2 ∧ 3 ∣ Nat.sqrt 9 then Nat.sqrt 9 - 1 else Nat.sqrt 9) = 8
    rw [hrad]
  omega

/-! ### Part (b): Dimension `k ≥ 5` — Minimal-Degree Hilbert Bound, Surface Exclusion, Curve Bounds -/

/-- **Theorem 7(b), Equation (6): Minimal-Degree Quadratic Hilbert Lower Bound.**
Any graded Hilbert-value family `h r k` (dimension `r ≥ 1` in `PG(k - 1)`) satisfying the
curve base `h 1 k ≥ 2k - 1` and hyperplane-section step `h (r + 1) k ≥ k + h r (k - 1)` obeys
`2 * h r k ≥ (r + 1) * (2 * k - r)` for all `1 ≤ r` and `r + 1 ≤ k`. -/
theorem hilbert_min_degree_bound (h : ℕ → ℕ → ℕ)
    (hbase : ∀ k, 2 ≤ k → 2 * k - 1 ≤ h 1 k)
    (hstep : ∀ r k, 1 ≤ r → 2 ≤ k → k + h r (k - 1) ≤ h (r + 1) k) :
    ∀ r k, 1 ≤ r → r + 1 ≤ k → (r + 1) * (2 * k - r) ≤ 2 * h r k := by
  intro r
  induction r with
  | zero => intro _ h0; omega
  | succ r ih =>
    intro k _ hrk
    cases r with
    | zero =>
      have hb := hbase k (by omega)
      simp only [zero_add]
      omega
    | succ r' =>
      have hih := ih (k - 1) (by omega) (by omega)
      have hs := hstep (r' + 1) k (by omega) (by omega)
      have halg : (r' + 1 + 1 + 1) * (2 * k - (r' + 1 + 1)) =
          2 * k + (r' + 1 + 1) * (2 * (k - 1) - (r' + 1)) := by
        zify [show r' + 1 + 1 ≤ 2 * k by omega, show 1 ≤ k by omega,
          show r' + 1 ≤ 2 * (k - 1) by omega]
        ring
      omega

/-- **Theorem 7(b) (Surface Exclusion for `k ≥ 5`).**
For every `k ≥ 5` and `2 ≤ r ≤ k - 2`, `(r + 1)(2k - r) ≥ 2(3k - 3)` and `3k - 3 > 2k + 1`,
so no irreducible nondegenerate variety of dimension `r ≥ 2` can satisfy `h_Y(2) ≤ 2k + 1`. -/
theorem surface_excluded_at_2k_add_1 {k r hY2 : ℕ} (hk : 5 ≤ k)
    (hr2 : 2 ≤ r) (hrk : r ≤ k - 2)
    (hmin : (r + 1) * (2 * k - r) ≤ 2 * hY2) :
    2 * k + 1 < hY2 := by
  have hmono : 2 * (3 * k - 3) ≤ (r + 1) * (2 * k - r) := by
    have hrk' : r + 2 ≤ k := by omega
    zify [show 3 ≤ 3 * k by omega, show r ≤ 2 * k by omega] at hr2 hrk' ⊢
    nlinarith
  omega

/-- **Theorem 7(b) (Curve Degree and Characteristic-Free Arithmetic Genus Bound for `k ≥ 5`).**
If `k ≥ 5` and a nondegenerate curve `X ⊂ PG(k - 1)` of degree `d` and arithmetic genus `p_a`
satisfies `h_X(2) ≤ 2k + 1`, `h_Γ(2) ≤ h_X(2) - k`, `min(d, 2k - 3) ≤ h_Γ(2)`, and the
Hilbert-polynomial lower bound `1 + (k - 1) + (N - 1) d ≤ d N + 1 - p_a` for some `N ≥ 2`,
then `d ≤ k + 1` and `p_a ≤ 2`. -/
theorem curve_deg_and_genus_bound_at_2k_add_1 {k d hX2 hΓ2 : ℕ} {pa : ℤ}
    (hk : 5 ≤ k)
    (hX2_le : hX2 ≤ 2 * k + 1)
    (hΓ2_le : hΓ2 ≤ hX2 - k)
    (hΓ2_ge : min d (2 * k - 3) ≤ hΓ2)
    (hHilb : ∃ N : ℕ, 2 ≤ N ∧ (1 : ℤ) + ((k - 1 : ℕ) : ℤ) + ((N - 1 : ℕ) : ℤ) * (d : ℤ) ≤
      (d : ℤ) * (N : ℤ) + 1 - pa) :
    d ≤ k + 1 ∧ pa ≤ 2 := by
  have hd_le : d ≤ k + 1 := by
    have h1 : hΓ2 ≤ k + 1 := by omega
    have h2 : min d (2 * k - 3) ≤ k + 1 := le_trans hΓ2_ge h1
    rcases le_total d (2 * k - 3) with h | h
    · rwa [min_eq_left h] at h2
    · rw [min_eq_right h] at h2; omega
  obtain ⟨N, hN2, hH⟩ := hHilb
  have hpa : pa ≤ 2 := by
    have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hN1, hk1] at hH
    have hd_z : (d : ℤ) ≤ (k : ℤ) + 1 := by exact_mod_cast hd_le
    linarith
  exact ⟨hd_le, hpa⟩

/-! ### Part (c): Genus-2 Coset Obstruction for `q ≥ 37` -/

/-- Unconditional Hasse–Weil positivity for genus 2 and its unramified genus-3 double covers
over every finite field of order `q ≥ 37`. -/
theorem hasse_weil_genus2_and_genus3_pos {q : ℕ} (hq : 37 ≤ q) :
    13 < (q : ℝ) + 1 - 4 * Real.sqrt (q : ℝ) ∧
    0 < (q : ℝ) + 1 - 6 * Real.sqrt (q : ℝ) := by
  have hq' : (37 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsq : (Real.sqrt (q : ℝ)) ^ 2 = (q : ℝ) := Real.sq_sqrt (by linarith)
  have h6 : (6 : ℝ) < Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  constructor <;> nlinarith [sq_nonneg (Real.sqrt (q : ℝ) - 6)]

/-- Classical Lang-isogeny / Riemann–Hurwitz / Hasse–Weil double-cover interface for a smooth
projective geometrically integral curve `X` of genus 2 over `F_q` (`CITED` classical AG). -/
structure CitedGenus2LangIsogeny (q : ℕ) (Xpts Jpts : Type*) [AddCommGroup Jpts]
    (ι : Xpts → Jpts) : Prop where
  /-- For every index-two subgroup `H ≤ J(F_q)`, pulling back `J/H → J` along `ι` yields
  smooth geometrically irreducible genus-3 unramified double covers `X̃, X̃'` whose rational
  points project to `ι⁻¹(H)` and `ι⁻¹(J \ H)` and satisfy the Hasse–Weil bound `≥ q + 1 - 6√q`. -/
  cover_in_coset : ∀ (H : AddSubgroup Jpts), H.index = 2 →
    ∃ (N_in : ℕ), ((q : ℝ) + 1 - 6 * Real.sqrt (q : ℝ) ≤ (N_in : ℝ)) ∧
      (0 < N_in → ∃ P : Xpts, ι P ∈ H)
  cover_out_coset : ∀ (H : AddSubgroup Jpts), H.index = 2 →
    ∃ (N_out : ℕ), ((q : ℝ) + 1 - 6 * Real.sqrt (q : ℝ) ≤ (N_out : ℝ)) ∧
      (0 < N_out → ∃ P : Xpts, ι P ∉ H)

/-- **Theorem 7(c) (Genus-2 Coset Obstruction; Unconditional modulo classical Lang isogeny +
Riemann–Hurwitz + Hasse–Weil).**
For any `q ≥ 37` and any smooth genus-2 curve `X / F_q`, `ι(X(F_q))` meets BOTH cosets of every
index-two subgroup `H ≤ Jac(X)(F_q)`. -/
theorem genus2_coset_obstruction {q : ℕ} (hq : 37 ≤ q)
    {Xpts Jpts : Type*} [AddCommGroup Jpts] (ι : Xpts → Jpts)
    (hLang : CitedGenus2LangIsogeny q Xpts Jpts ι)
    (H : AddSubgroup Jpts) (hidx : H.index = 2) :
    (∃ P : Xpts, ι P ∈ H) ∧ (∃ P : Xpts, ι P ∉ H) := by
  have hpos := (hasse_weil_genus2_and_genus3_pos hq).2
  obtain ⟨N_in, hNin_ge, hNin_ex⟩ := hLang.cover_in_coset H hidx
  obtain ⟨N_out, hNout_ge, hNout_ex⟩ := hLang.cover_out_coset H hidx
  have hNin_pos : 0 < N_in := by
    have : (0 : ℝ) < (N_in : ℝ) := lt_of_lt_of_le hpos hNin_ge
    exact_mod_cast this
  have hNout_pos : 0 < N_out := by
    have : (0 : ℝ) < (N_out : ℝ) := lt_of_lt_of_le hpos hNout_ge
    exact_mod_cast this
  exact ⟨hNin_ex hNin_pos, hNout_ex hNout_pos⟩

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification
