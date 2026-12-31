module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.CompactTransfer

/-!
# Steps 1–3 of Theorem 2: Discrete CdC Zero-Tail, Summation-by-Parts Tail Bounds, and Bulk Convergence

Formalizes Steps 1, 2, and 3 of Theorem 2 (`thm:asymptotic`) of
*Permutation-Invariant Quantum Codes: Length Bounds and Transversal Phase Gates*:
- **Step 1:** Discrete radial profiles `alphaDisc`, `betaDisc`, cutoffs `aMaxDisc`, `LstarDisc`,
  test functions `G0Disc`, `G1Disc`, `FDisc`, and exact zero-tail property
  `step1_discrete_cdc_zero_tail`.
- **Step 2:** Exact `D_a` and `D_a^2` summation-by-parts bounds (`racahD_alphaDisc_bound`,
  `racahD_betaDisc_bound`, `racahD2_betaDisc_bound`), telescoping tail sum
  `step2_telescoping_tail`, and uniform `O(d^{-2/5})` discrete tail bound (`step2_tail_bound`).
- **Step 3:** Bulk convergence on `0 ≤ L' ≤ M` (`step3_G0_conv`, `step3_G1_conv`,
  `step3_inner_ptwise`, `step3_unif_compact`), completely discharging `CompactWindowTransfer`
  for the concrete continuous Hankel pair `(HCont, hCont)` of Lemma 1.
-/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Finset MeasureTheory

/-! ### Step 1: Discrete Carré-du-Champ Test Function and Zero-Tail Cutoff -/

/-- Discrete radial profiles `α_a` and `β_a` (Step 1 of Theorem 2). -/
def alphaDisc (d n : ℕ) (a : Fin (n + 1)) : ℝ :=
  let s := max 0 (1 - ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1)))
  a2Param * s ^ 2 + a3Param * s ^ 3

def betaDisc (d n : ℕ) (a : Fin (n + 1)) : ℝ :=
  let s := max 0 (1 - ((a.val : ℝ) * ((a.val : ℝ) + 1)) / ((d : ℝ) * ((d : ℝ) + 1)))
  b2Param * s ^ 2

/-- Discrete support cutoff `a_max = max {a : a(a+1) < ρ₀² d(d+1)}`. -/
def aMaxDisc (d : ℕ) : ℕ :=
  Nat.findGreatest (fun a => 9801 * (a * (a + 1)) < 4900 * (d * (d + 1))) d

/-- Discrete zero-tail threshold `L_* = max {L : L(L+1) ≤ 2 d(d+1)}`. -/
def LstarDisc (d : ℕ) : ℕ :=
  Nat.findGreatest (fun L => L * (L + 1) ≤ 2 * d * (d + 1)) (2 * d)

lemma aMaxDisc_spec (d : ℕ) (hd : 1 ≤ d) :
    9801 * (aMaxDisc d * (aMaxDisc d + 1)) < 4900 * (d * (d + 1)) ∧
    ∀ a : ℕ, 9801 * (a * (a + 1)) < 4900 * (d * (d + 1)) → a ≤ aMaxDisc d := by
  have h0 : 9801 * (0 * (0 + 1)) < 4900 * (d * (d + 1)) := by nlinarith
  constructor
  · exact Nat.findGreatest_spec (P := fun a => 9801 * (a * (a + 1)) < 4900 * (d * (d + 1)))
      (m := 0) (Nat.zero_le d) h0
  · intro a ha
    have had : a ≤ d := by
      by_contra hlt
      push Not at hlt
      have : d * (d + 1) ≤ a * (a + 1) := Nat.mul_le_mul hlt.le (by omega)
      nlinarith
    exact Nat.le_findGreatest had ha

lemma aMaxDisc_cutoff (d : ℕ) (hd : 1 ≤ d) :
    (2 * aMaxDisc d) * (2 * aMaxDisc d + 1) < 2 * d * (d + 1) := by
  have h := (aMaxDisc_spec d hd).1
  nlinarith

lemma LstarDisc_spec (d : ℕ) :
    LstarDisc d * (LstarDisc d + 1) ≤ 2 * d * (d + 1) ∧
    ∀ L : ℕ, L * (L + 1) ≤ 2 * d * (d + 1) → L ≤ LstarDisc d := by
  have h0 : 0 * (0 + 1) ≤ 2 * d * (d + 1) := by omega
  constructor
  · exact Nat.findGreatest_spec (P := fun L => L * (L + 1) ≤ 2 * d * (d + 1))
      (m := 0) (Nat.zero_le (2 * d)) h0
  · intro L hL
    have hL2d : L ≤ 2 * d := by
      by_contra hlt
      push Not at hlt
      have : (2 * d + 1) * (2 * d + 2) ≤ L * (L + 1) := Nat.mul_le_mul hlt (by omega)
      nlinarith
    exact Nat.le_findGreatest hL2d hL

/-- For every `d ≥ 6`, `L_* / d < 1.45`. -/
lemma LstarDisc_ratio_lt {d : ℕ} (hd : 6 ≤ d) :
    (LstarDisc d : ℝ) / (d : ℝ) < 1.45 := by
  have hL := (LstarDisc_spec d).1
  have hLr : (LstarDisc d : ℝ) * ((LstarDisc d : ℝ) + 1) ≤ 2 * (d : ℝ) * ((d : ℝ) + 1) := by
    exact_mod_cast hL
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [div_lt_iff₀ hd_pos]
  by_contra hge
  push Not at hge
  nlinarith

/-- Discrete test functions `G₀`, `G₁`, and `F = G₀^2 + (n(n+1)/d^2) Γ(G₁, G₁)`. -/
def G0Disc (d n : ℕ) (L' : Fin (n + 1)) : ℝ :=
  (1 / (d : ℝ)) * ∑ a : Fin (n + 1),
    (2 * (a.val : ℝ) + 1) * alphaDisc d n a * racahP n a.val (racahX n L'.val)

def G1Disc (d n : ℕ) (L' : Fin (n + 1)) : ℝ :=
  (1 / (d : ℝ)) * ∑ a : Fin (n + 1),
    (2 * (a.val : ℝ) + 1) * betaDisc d n a * racahP n a.val (racahX n L'.val)

def FDisc (d n : ℕ) (L' : Fin (n + 1)) : ℝ :=
  G0Disc d n L' ^ 2 + (((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) * racahGamma n (G1Disc d n) L'

/-- **Step 1 of Theorem 2 (Exact Algebraic Zero-Tail Property of `FDisc`):** -/
theorem step1_discrete_cdc_zero_tail {d n : ℕ} (hd : 1 ≤ d) (S : SphericalTensorSystem n) :
    (∀ L' : Fin (n + 1), 0 ≤ FDisc d n L') ∧
    (∀ L : Fin (n + 1), LstarDisc d < L.val → racahHat n (FDisc d n) L ≤ 0) ∧
    (∀ L : Fin (n + 1), 2 * d < L.val → racahHat n (FDisc d n) L = 0) := by
  let α : Row n := fun a => (1 / (d : ℝ)) * alphaDisc d n a
  let β : Row n := fun a => (1 / (d : ℝ)) * betaDisc d n a
  have hG0_eq : ∀ L', G0Disc d n L' = ∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * α a * racahP n a.val (racahX n L'.val) := by
    intro L'; unfold G0Disc; dsimp [α]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  have hG1_eq : ∀ L', G1Disc d n L' = ∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * β a * racahP n a.val (racahX n L'.val) := by
    intro L'; unfold G1Disc; dsimp [β]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  have hα_supp : ∀ a : Fin (n + 1), aMaxDisc d < a.val → α a = 0 := by
    intro a ha
    have hnot : ¬ (9801 * (a.val * (a.val + 1)) < 4900 * (d * (d + 1))) := fun h =>
      absurd ((aMaxDisc_spec d hd).2 a.val h) (not_le.mpr ha)
    push Not at hnot
    have hreal : 4900 * ((d : ℝ) * ((d : ℝ) + 1)) ≤ 9801 * ((a.val : ℝ) * ((a.val : ℝ) + 1)) := by
      exact_mod_cast hnot
    have hdiv : 1 ≤ ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1)) := by
      unfold rho0
      have hd_pos : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 1) := by positivity
      rw [one_le_div (by positivity)]
      linarith
    have hmax : max 0 (1 - ((a.val : ℝ) * ((a.val : ℝ) + 1)) / (rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1))) = 0 :=
      max_eq_left (by linarith)
    simp [α, alphaDisc, hmax]
  have hβ_supp : ∀ a : Fin (n + 1), d < a.val → β a = 0 := by
    intro a ha
    have hnat : d * (d + 1) ≤ a.val * (a.val + 1) := Nat.mul_le_mul ha.le (by omega)
    have hreal : (d : ℝ) * ((d : ℝ) + 1) ≤ (a.val : ℝ) * ((a.val : ℝ) + 1) := by exact_mod_cast hnat
    have hdiv : 1 ≤ ((a.val : ℝ) * ((a.val : ℝ) + 1)) / ((d : ℝ) * ((d : ℝ) + 1)) := by
      rw [one_le_div (by positivity)]
      exact hreal
    have hmax : max 0 (1 - ((a.val : ℝ) * ((a.val : ℝ) + 1)) / ((d : ℝ) * ((d : ℝ) + 1))) = 0 :=
      max_eq_left (by linarith)
    simp [β, betaDisc, hmax]
  have hβ_nn : ∀ a : Fin (n + 1), 0 ≤ β a := fun a => by
    dsimp [β]; unfold betaDisc b2Param; positivity
  have hlam : 0 < ((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2 := by
    have := S.hn; positivity
  have hzt := thm_cdc_part4_zero_tail S α β (aMaxDisc d) d
    (((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) hlam hα_supp hβ_supp hβ_nn
    (aMaxDisc_cutoff d hd).le
  have hF_eq : FDisc d n = fun L' =>
      (∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * α a * racahP n a.val (racahX n L'.val)) ^ 2 +
      (((n : ℝ) * ((n : ℝ) + 1)) / (d : ℝ) ^ 2) *
        racahGamma n (fun L' => ∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * β a * racahP n a.val (racahX n L'.val)) L' := by
    have hG1_fun : G1Disc d n = fun L' => ∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * β a * racahP n a.val (racahX n L'.val) :=
      funext hG1_eq
    funext L'; unfold FDisc; rw [hG0_eq L', hG1_fun]
  rw [hF_eq]
  refine ⟨hzt.1, ?_, hzt.2.2⟩
  intro L hL
  have hcas : 2 * d * (d + 1) < L.val * (L.val + 1) := by
    by_contra hle
    push Not at hle
    exact absurd ((LstarDisc_spec d).2 L.val hle) (not_le.mpr hL)
  exact hzt.2.1 L hcas

/-! ### Step 2: Telescoping Tail Sum & Discrete `D_a` / `D_a^2` Summation-by-Parts Bounds -/

/-- Exact telescoping tail sum used in Step 2 of Theorem 2 (`eq:tail_bnd`):
`∑_{L'=M+1}^N (2 L' + 1) / (L' (L' + 1))^2 = 1/(M + 1)^2 - 1/(N + 1)^2 ≤ 1/(M + 1)^2`. -/
theorem step2_telescoping_tail (M N : ℕ) (hMN : M ≤ N) :
    ∑ L' ∈ Finset.Ioc M N,
      (2 * (L' : ℝ) + 1) / ((L' : ℝ) * ((L' : ℝ) + 1)) ^ 2 ≤
    1 / ((M : ℝ) + 1) ^ 2 := by
  have hterm : ∀ L' ∈ Finset.Ioc M N,
      (2 * (L' : ℝ) + 1) / ((L' : ℝ) * ((L' : ℝ) + 1)) ^ 2 =
      1 / (L' : ℝ) ^ 2 - 1 / ((L' : ℝ) + 1) ^ 2 := by
    intro L' hL'
    have hpos : 1 ≤ L' := by have := (Finset.mem_Ioc.mp hL').1; omega
    have hLr : (0 : ℝ) < (L' : ℝ) := by positivity
    have hL1 : (0 : ℝ) < (L' : ℝ) + 1 := by positivity
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm]
  have htele : ∀ k : ℕ,
      ∑ L' ∈ Finset.Ioc M (M + k), (1 / (L' : ℝ) ^ 2 - 1 / ((L' : ℝ) + 1) ^ 2) =
      1 / ((M : ℝ) + 1) ^ 2 - 1 / ((M : ℝ) + (k : ℝ) + 1) ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      have hsplit : Finset.Ioc M (M + (r + 1)) = insert (M + r + 1) (Finset.Ioc M (M + r)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnotmem : M + r + 1 ∉ Finset.Ioc M (M + r) := by
        simp only [Finset.mem_Ioc]; omega
      rw [hsplit, Finset.sum_insert hnotmem, ih]
      push_cast
      ring
  obtain ⟨k, rfl⟩ : ∃ k, N = M + k := ⟨N - M, by omega⟩
  rw [htele k]
  have hnn : 0 ≤ 1 / ((M : ℝ) + (k : ℝ) + 1) ^ 2 := by positivity
  linarith

/-- Key algebraic identity for `racahA`:
`2 (a+1) racahA n (a+1) - 2 a racahA n a = (2a + 1) ((n+1)^2 - (2a^2 + 2a + 1)) / (n(n+1))`. -/
lemma racahA_first_diff {n a : ℕ} (hn : 1 ≤ n) (_ha : a < n) :
    2 * ((a : ℝ) + 1) * racahA n (a + 1) - 2 * (a : ℝ) * racahA n a =
      (2 * (a : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 - (2 * (a : ℝ) ^ 2 + 2 * (a : ℝ) + 1)) /
        ((n : ℝ) * ((n : ℝ) + 1)) := by
  unfold racahA
  push_cast
  have hden : (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Key algebraic identity for `racahA` (fourth-power moment):
`4 (a+1)^3 racahA n (a+1) - 4 a^3 racahA n a = 2 (2a + 1) ((n+1)^2 (2a(a+1) + 1) - (3(a(a+1))^2 + 4a(a+1) + 1)) / (n(n+1))`. -/
lemma racahA_third_diff {n a : ℕ} (hn : 1 ≤ n) (_ha : a < n) :
    4 * ((a : ℝ) + 1) ^ 3 * racahA n (a + 1) - 4 * (a : ℝ) ^ 3 * racahA n a =
      2 * (2 * (a : ℝ) + 1) *
        (((n : ℝ) + 1) ^ 2 * (2 * (a : ℝ) * ((a : ℝ) + 1) + 1) -
          (3 * ((a : ℝ) * ((a : ℝ) + 1)) ^ 2 + 4 * (a : ℝ) * ((a : ℝ) + 1) + 1)) /
        ((n : ℝ) * ((n : ℝ) + 1)) := by
  unfold racahA
  push_cast
  have hden : (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Uniform bound on `racahA n k ≤ (k : ℝ) * (1 + 1 / n) / 2 ≤ k`. -/
lemma racahA_le_val {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    racahA n k ≤ (k : ℝ) := by
  unfold racahA
  have hden : 0 < 2 * (n : ℝ) * ((n : ℝ) + 1) := by positivity
  rw [div_le_iff₀ hden]
  have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hprod : ((n : ℝ) + 1) ^ 2 - (k : ℝ) ^ 2 ≤ 2 * (n : ℝ) * ((n : ℝ) + 1) := by
    nlinarith
  nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]

/-- General `D_a` bound for a `C^{1,1}` profile `f(a) = φ(a(a+1) / R^2)` with `|φ'| ≤ M1`
and Taylor remainder `|φ(t) - φ(s) - φ'(s)(t - s)| ≤ M2 (t - s)^2`. -/
lemma racahD_profile_bound {n : ℕ} (hn : 1 ≤ n) {Rsq M1 M2 : ℝ}
    (hR : 0 < Rsq) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (φ φ' : ℝ → ℝ)
    (hφ' : ∀ s, 0 ≤ s → |φ' s| ≤ M1)
    (htaylor : ∀ s t, 0 ≤ s → 0 ≤ t → |φ t - φ s - φ' s * (t - s)| ≤ M2 * (t - s) ^ 2)
    (a : Fin (n + 1)) (ha_lt : a.val < n) :
    |racahD n (fun k => φ (((k.val : ℝ) * ((k.val : ℝ) + 1)) / Rsq)) a| ≤
      2 * M1 / Rsq + 4 * M2 * ((a.val : ℝ) + 1) ^ 2 / Rsq ^ 2 := by
  unfold racahD
  have ha1 : a.val + 1 ≤ n := by omega
  rw [dite_eq_left ha1]
  set t0 : ℝ := ((a.val : ℝ) * ((a.val : ℝ) + 1)) / Rsq
  set tp : ℝ := (((a.val + 1 : ℕ) : ℝ) * (((a.val + 1 : ℕ) : ℝ) + 1)) / Rsq
  have ht0_nn : 0 ≤ t0 := by dsimp [t0]; positivity
  have htp_nn : 0 ≤ tp := by dsimp [tp]; positivity
  have hdtp : tp - t0 = 2 * ((a.val : ℝ) + 1) / Rsq := by
    dsimp [tp, t0]; push_cast; field_simp; ring
  have herr_p : |φ t0 - φ tp + φ' t0 * (2 * ((a.val : ℝ) + 1) / Rsq)| ≤
      M2 * (2 * ((a.val : ℝ) + 1) / Rsq) ^ 2 := by
    have h := htaylor t0 tp ht0_nn htp_nn
    rw [hdtp] at h
    rw [← abs_neg]
    convert h using 2; ring
  by_cases ha0 : 1 ≤ a.val
  · rw [dite_eq_left ha0]
    set tm : ℝ := (((a.val - 1 : ℕ) : ℝ) * (((a.val - 1 : ℕ) : ℝ) + 1)) / Rsq
    have htm_nn : 0 ≤ tm := by dsimp [tm]; positivity
    have hdtm : tm - t0 = -(2 * (a.val : ℝ) / Rsq) := by
      dsimp [tm, t0]
      have hcast : ((a.val - 1 : ℕ) : ℝ) = (a.val : ℝ) - 1 := by rw [Nat.cast_sub ha0]; norm_num
      rw [hcast]; field_simp; ring
    have herr_m : |φ t0 - φ tm - φ' t0 * (2 * (a.val : ℝ) / Rsq)| ≤
        M2 * (2 * (a.val : ℝ) / Rsq) ^ 2 := by
      have h := htaylor t0 tm ht0_nn htm_nn
      rw [hdtm] at h
      have heq : -(φ tm - φ t0 - φ' t0 * -(2 * (a.val : ℝ) / Rsq)) =
          φ t0 - φ tm - φ' t0 * (2 * (a.val : ℝ) / Rsq) := by ring
      rw [← abs_neg, heq] at h
      simpa [neg_sq] using h
    -- Split `racahD` into leading `φ'(t0)` term + remainder terms.
    have hlead : |racahA n (a.val + 1) * (-(φ' t0 * (2 * ((a.val : ℝ) + 1) / Rsq))) +
        racahA n a.val * (φ' t0 * (2 * (a.val : ℝ) / Rsq))| ≤
        (2 * (a.val : ℝ) + 1) * (2 * M1 / Rsq) := by
      have hfac : racahA n (a.val + 1) * (-(φ' t0 * (2 * ((a.val : ℝ) + 1) / Rsq))) +
          racahA n a.val * (φ' t0 * (2 * (a.val : ℝ) / Rsq)) =
          -(φ' t0 / Rsq) * (2 * ((a.val : ℝ) + 1) * racahA n (a.val + 1) - 2 * (a.val : ℝ) * racahA n a.val) := by
        ring
      rw [hfac, racahA_first_diff hn ha_lt, abs_mul, abs_neg, abs_div, abs_of_pos hR, abs_div,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * (a.val : ℝ) + 1),
        abs_of_pos (by positivity : 0 < (n : ℝ) * ((n : ℝ) + 1))]
      have hratio : |((n : ℝ) + 1) ^ 2 - (2 * (a.val : ℝ) ^ 2 + 2 * (a.val : ℝ) + 1)| /
          ((n : ℝ) * ((n : ℝ) + 1)) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have han : (a.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha_lt.le
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [abs_le]; constructor <;> nlinarith
      calc |φ' t0| / Rsq * ((2 * (a.val : ℝ) + 1) *
            |((n : ℝ) + 1) ^ 2 - (2 * (a.val : ℝ) ^ 2 + 2 * (a.val : ℝ) + 1)| / ((n : ℝ) * ((n : ℝ) + 1)))
          = (2 * (a.val : ℝ) + 1) * ((|φ' t0| / Rsq) *
            (|((n : ℝ) + 1) ^ 2 - (2 * (a.val : ℝ) ^ 2 + 2 * (a.val : ℝ) + 1)| / ((n : ℝ) * ((n : ℝ) + 1)))) := by ring
        _ ≤ (2 * (a.val : ℝ) + 1) * ((M1 / Rsq) * 2) := by
            gcongr; exact hφ' t0 ht0_nn
        _ = (2 * (a.val : ℝ) + 1) * (2 * M1 / Rsq) := by ring
    have hrem : |racahA n (a.val + 1) * (φ t0 - φ tp + φ' t0 * (2 * ((a.val : ℝ) + 1) / Rsq)) +
        racahA n a.val * (φ t0 - φ tm - φ' t0 * (2 * (a.val : ℝ) / Rsq))| ≤
        (2 * (a.val : ℝ) + 1) * (4 * M2 * ((a.val : ℝ) + 1) ^ 2 / Rsq ^ 2) := by
      have ha_p := racahA_le_val hn ha1
      have ha_m := racahA_le_val hn ha_lt.le
      have ha_p_nn := racahA_nonneg (n := n) (k := a.val + 1) (by omega)
      have ha_m_nn := racahA_nonneg (n := n) (k := a.val) (by omega)
      calc |racahA n (a.val + 1) * (φ t0 - φ tp + φ' t0 * (2 * ((a.val : ℝ) + 1) / Rsq)) +
            racahA n a.val * (φ t0 - φ tm - φ' t0 * (2 * (a.val : ℝ) / Rsq))|
          ≤ |racahA n (a.val + 1) * (φ t0 - φ tp + φ' t0 * (2 * ((a.val : ℝ) + 1) / Rsq))| +
            |racahA n a.val * (φ t0 - φ tm - φ' t0 * (2 * (a.val : ℝ) / Rsq))| := abs_add_le _ _
        _ = racahA n (a.val + 1) * |φ t0 - φ tp + φ' t0 * (2 * ((a.val : ℝ) + 1) / Rsq)| +
            racahA n a.val * |φ t0 - φ tm - φ' t0 * (2 * (a.val : ℝ) / Rsq)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha_p_nn, abs_of_nonneg ha_m_nn]
        _ ≤ (((a.val + 1 : ℕ) : ℝ)) * (M2 * (2 * ((a.val : ℝ) + 1) / Rsq) ^ 2) +
            (a.val : ℝ) * (M2 * (2 * (a.val : ℝ) / Rsq) ^ 2) := by
              gcongr
        _ ≤ (((a.val : ℝ) + 1) + (a.val : ℝ)) * (M2 * (2 * ((a.val : ℝ) + 1) / Rsq) ^ 2) := by
              push_cast
              have hsq : (2 * (a.val : ℝ) / Rsq) ^ 2 ≤ (2 * ((a.val : ℝ) + 1) / Rsq) ^ 2 := by
                gcongr; linarith
              have hterm_le : (a.val : ℝ) * (M2 * (2 * (a.val : ℝ) / Rsq) ^ 2) ≤
                  (a.val : ℝ) * (M2 * (2 * ((a.val : ℝ) + 1) / Rsq) ^ 2) := by
                gcongr
              linarith
        _ = (2 * (a.val : ℝ) + 1) * (4 * M2 * ((a.val : ℝ) + 1) ^ 2 / Rsq ^ 2) := by ring
    have hsplit : racahA n (a.val + 1) * (φ t0 - φ tp) + racahA n a.val * (φ t0 - φ tm) =
        (racahA n (a.val + 1) * (-(φ' t0 * (2 * ((a.val : ℝ) + 1) / Rsq))) +
          racahA n a.val * (φ' t0 * (2 * (a.val : ℝ) / Rsq))) +
        (racahA n (a.val + 1) * (φ t0 - φ tp + φ' t0 * (2 * ((a.val : ℝ) + 1) / Rsq)) +
          racahA n a.val * (φ t0 - φ tm - φ' t0 * (2 * (a.val : ℝ) / Rsq))) := by ring
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (a.val : ℝ) + 1), div_le_iff₀ (by positivity)]
    change |racahA n (a.val + 1) * (φ t0 - φ tp) + racahA n a.val * (φ t0 - φ tm)| ≤ _
    rw [hsplit]
    calc |(_ + _)| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ (2 * (a.val : ℝ) + 1) * (2 * M1 / Rsq) +
          (2 * (a.val : ℝ) + 1) * (4 * M2 * ((a.val : ℝ) + 1) ^ 2 / Rsq ^ 2) := add_le_add hlead hrem
      _ = (2 * M1 / Rsq + 4 * M2 * ((a.val : ℝ) + 1) ^ 2 / Rsq ^ 2) * (2 * (a.val : ℝ) + 1) := by ring
  · -- `a.val = 0`:
    rw [dite_eq_right ha0]
    have ha_eq0 : a.val = 0 := by omega
    dsimp only
    rw [add_zero, abs_div, abs_of_pos (by positivity : 0 < 2 * (a.val : ℝ) + 1), div_le_iff₀ (by positivity)]
    change |racahA n (a.val + 1) * (φ t0 - φ tp)| ≤ _
    rw [abs_mul, abs_of_nonneg (racahA_nonneg (by omega))]
    have hdiff : |φ t0 - φ tp| ≤ M1 * (2 * ((a.val : ℝ) + 1) / Rsq) + M2 * (2 * ((a.val : ℝ) + 1) / Rsq) ^ 2 := by
      have h1 : φ t0 - φ tp = -(φ' t0 * (2 * ((a.val : ℝ) + 1) / Rsq)) +
          (φ t0 - φ tp + φ' t0 * (2 * ((a.val : ℝ) + 1) / Rsq)) := by ring
      rw [h1]
      calc |-(φ' t0 * (2 * ((a.val : ℝ) + 1) / Rsq)) +
              (φ t0 - φ tp + φ' t0 * (2 * ((a.val : ℝ) + 1) / Rsq))|
          ≤ |-(φ' t0 * (2 * ((a.val : ℝ) + 1) / Rsq))| +
            |φ t0 - φ tp + φ' t0 * (2 * ((a.val : ℝ) + 1) / Rsq)| := abs_add_le _ _
        _ ≤ M1 * (2 * ((a.val : ℝ) + 1) / Rsq) + M2 * (2 * ((a.val : ℝ) + 1) / Rsq) ^ 2 := by
            rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * ((a.val : ℝ) + 1) / Rsq)]
            exact add_le_add (mul_le_mul_of_nonneg_right (hφ' t0 ht0_nn) (by positivity)) herr_p
    have ha1_le : racahA n 1 ≤ 1 := by
      have := racahA_le_val hn ha1
      simp only [ha_eq0, Nat.zero_add, Nat.cast_one] at this
      exact this
    simp only [ha_eq0, Nat.cast_zero, zero_add, mul_zero, mul_one, one_pow] at hdiff ⊢
    calc racahA n 1 * |φ t0 - φ tp|
        ≤ 1 * (M1 * (2 / Rsq) + M2 * (2 / Rsq) ^ 2) := mul_le_mul ha1_le hdiff (abs_nonneg _) (by norm_num)
      _ = 2 * M1 / Rsq + 4 * M2 / Rsq ^ 2 := by ring

/-- Concrete `D_a` bound for `alphaDisc`: `|racahD n (alphaDisc d n) a| ≤ 20000 / d^2` for `a ≤ d`
and `0` for `a > d`. -/
lemma racahD_alphaDisc_bound {d n : ℕ} (hd : 32 ≤ d) (hn : d + 2 ≤ n) (a : Fin (n + 1)) :
    |racahD n (alphaDisc d n) a| ≤ if a.val ≤ d then 20000 / (d : ℝ) ^ 2 else 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hRsq : (0 : ℝ) < rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1) := by unfold rho0; positivity
  by_cases had : a.val ≤ d
  · rw [ite_eq_left had]
    let φ : ℝ → ℝ := fun t => a2Param * (max 0 (1 - t)) ^ 2 + a3Param * (max 0 (1 - t)) ^ 3
    let φ' : ℝ → ℝ := fun t => -(2 * a2Param * max 0 (1 - t) + 3 * a3Param * (max 0 (1 - t)) ^ 2)
    have hφ' : ∀ s, 0 ≤ s → |φ' s| ≤ 110 := by
      intro s hs
      dsimp [φ', a2Param, a3Param]
      set u := max 0 (1 - s)
      have hu0 : 0 ≤ u := le_max_left _ _
      have hu1 : u ≤ 1 := max_le (by norm_num) (by linarith)
      rw [abs_le]; constructor <;> nlinarith
    have htaylor : ∀ s t, 0 ≤ s → 0 ≤ t → |φ t - φ s - φ' s * (t - s)| ≤ 200 * (t - s) ^ 2 := by
      intro s t hs ht
      dsimp [φ, φ', a2Param, a3Param]
      by_cases hs1 : s ≤ 1 <;> by_cases ht1 : t ≤ 1
      · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - t), max_eq_right (by linarith : (0 : ℝ) ≤ 1 - s)]
        have hid : 25 * (1 - t) ^ 2 + -18 * (1 - t) ^ 3 - (25 * (1 - s) ^ 2 + -18 * (1 - s) ^ 3) -
            -(2 * 25 * (1 - s) + 3 * -18 * (1 - s) ^ 2) * (t - s) =
            (t - s) ^ 2 * (25 - 18 * (3 - 2 * s - t)) := by ring
        rw [hid, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hfac : |25 - 18 * (3 - 2 * s - t)| ≤ 200 := by rw [abs_le]; constructor <;> linarith
        nlinarith [sq_nonneg (t - s)]
      · push Not at ht1
        rw [max_eq_left (by linarith : 1 - t ≤ 0), max_eq_right (by linarith : (0 : ℝ) ≤ 1 - s)]
        have h0 : 0 ≤ 1 - s := by linarith
        have hle : 1 - s ≤ t - s := by linarith
        have h1 : |25 * (1 - s) ^ 2 + -18 * (1 - s) ^ 3| ≤ 43 * (1 - s) ^ 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (1 - s)]
        have h2 : |(2 * 25 * (1 - s) + 3 * -18 * (1 - s) ^ 2) * (t - s)| ≤ 104 * (t - s) ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ t - s)]
          have h3 : |2 * 25 * (1 - s) + 3 * -18 * (1 - s) ^ 2| ≤ 104 * (1 - s) := by
            rw [abs_le]; constructor <;> nlinarith
          nlinarith
        have hsq : (1 - s) ^ 2 ≤ (t - s) ^ 2 := by nlinarith
        have h3 : |0 - (25 * (1 - s) ^ 2 + -18 * (1 - s) ^ 3) -
            -(2 * 25 * (1 - s) + 3 * -18 * (1 - s) ^ 2) * (t - s)| ≤
            |25 * (1 - s) ^ 2 + -18 * (1 - s) ^ 3| + |(2 * 25 * (1 - s) + 3 * -18 * (1 - s) ^ 2) * (t - s)| := by
          have := abs_sub ((2 * 25 * (1 - s) + 3 * -18 * (1 - s) ^ 2) * (t - s))
            (25 * (1 - s) ^ 2 + -18 * (1 - s) ^ 3)
          convert this using 1
          · congr 1; ring
          · ring
        simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero]
        nlinarith
      · push Not at hs1
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - t), max_eq_left (by linarith : 1 - s ≤ 0)]
        simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero,
          neg_zero, zero_mul, sub_zero]
        have h1 : |25 * (1 - t) ^ 2 + -18 * (1 - t) ^ 3| ≤ 43 * (1 - t) ^ 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (1 - t)]
        have hsq : (1 - t) ^ 2 ≤ (t - s) ^ 2 := by nlinarith
        nlinarith
      · push Not at hs1 ht1
        rw [max_eq_left (by linarith : 1 - t ≤ 0), max_eq_left (by linarith : 1 - s ≤ 0)]
        simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero,
          neg_zero, zero_mul, sub_zero, abs_zero]
        positivity
    have hfun : alphaDisc d n = fun k => φ (((k.val : ℝ) * ((k.val : ℝ) + 1)) / (rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1))) := by
      funext k; rfl
    rw [hfun]
    have hbd := racahD_profile_bound (by omega : 1 ≤ n) hRsq (by norm_num) (by norm_num) φ φ' hφ' htaylor a (by omega)
    have hR_lo : (49 / 100 : ℝ) * (d : ℝ) ^ 2 ≤ rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1) := by
      unfold rho0; nlinarith [sq_nonneg (d : ℝ)]
    have ha1_le : ((a.val : ℝ) + 1) ≤ (33 / 32 : ℝ) * (d : ℝ) := by
      have : (a.val : ℝ) ≤ (d : ℝ) := by exact_mod_cast had
      have : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have h1 : 2 * 110 / (rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1)) ≤ 500 / (d : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hRsq (by positivity)]; nlinarith
    have h2 : 4 * 200 * ((a.val : ℝ) + 1) ^ 2 / (rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1)) ^ 2 ≤ 19500 / (d : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq_a : ((a.val : ℝ) + 1) ^ 2 ≤ (33 / 32 : ℝ) ^ 2 * (d : ℝ) ^ 2 := by nlinarith
      have hsq_R : ((49 / 100 : ℝ) * (d : ℝ) ^ 2) ^ 2 ≤ (rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (d : ℝ)]
    have hsum : (500 : ℝ) / (d : ℝ) ^ 2 + 19500 / (d : ℝ) ^ 2 = 20000 / (d : ℝ) ^ 2 := by ring
    linarith
  · push Not at had
    rw [ite_eq_right (not_le.mpr had)]
    have hzero : ∀ k : Fin (n + 1), d ≤ k.val → alphaDisc d n k = 0 := by
      intro k hk
      have hnat : d * (d + 1) ≤ k.val * (k.val + 1) := Nat.mul_le_mul hk (by omega)
      have hreal : (d : ℝ) * ((d : ℝ) + 1) ≤ (k.val : ℝ) * ((k.val : ℝ) + 1) := by exact_mod_cast hnat
      have hrho1 : rho0 ^ 2 ≤ 1 := by unfold rho0; norm_num
      have hdiv : 1 ≤ ((k.val : ℝ) * ((k.val : ℝ) + 1)) / (rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1)) := by
        rw [one_le_div hRsq]
        have : rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1) ≤ (d : ℝ) * ((d : ℝ) + 1) := by nlinarith [show (0 : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1) by positivity]
        linarith
      simp [alphaDisc, max_eq_left (by linarith : 1 - ((k.val : ℝ) * ((k.val : ℝ) + 1)) / (rho0 ^ 2 * (d : ℝ) * ((d : ℝ) + 1)) ≤ 0)]
    unfold racahD
    have h1 : alphaDisc d n a = 0 := hzero a had.le
    split_ifs with hp hm
    · rw [h1, hzero ⟨a.val + 1, _⟩ (by simp; omega), hzero ⟨a.val - 1, _⟩ (by simp; omega)]; simp
    · rw [h1, hzero ⟨a.val + 1, _⟩ (by simp; omega)]; simp
    · rw [h1, hzero ⟨a.val - 1, _⟩ (by simp; omega)]; simp
    · simp

/-- Concrete `D_a` bound for `betaDisc`: `|racahD n (betaDisc d n) a| ≤ 2000 / d^2` for `a ≤ d`
and `0` for `a > d`. -/
lemma racahD_betaDisc_bound {d n : ℕ} (hd : 32 ≤ d) (hn : d + 2 ≤ n) (a : Fin (n + 1)) :
    |racahD n (betaDisc d n) a| ≤ if a.val ≤ d then 2000 / (d : ℝ) ^ 2 else 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hRsq : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 1) := by positivity
  by_cases had : a.val ≤ d
  · rw [ite_eq_left had]
    let φ : ℝ → ℝ := fun t => b2Param * (max 0 (1 - t)) ^ 2
    let φ' : ℝ → ℝ := fun t => -(2 * b2Param * max 0 (1 - t))
    have hφ' : ∀ s, 0 ≤ s → |φ' s| ≤ 20 := by
      intro s hs
      dsimp [φ', b2Param]
      set u := max 0 (1 - s)
      have hu0 : 0 ≤ u := le_max_left _ _
      have hu1 : u ≤ 1 := max_le (by norm_num) (by linarith)
      rw [abs_le]; constructor <;> nlinarith
    have htaylor : ∀ s t, 0 ≤ s → 0 ≤ t → |φ t - φ s - φ' s * (t - s)| ≤ 30 * (t - s) ^ 2 := by
      intro s t hs ht
      dsimp [φ, φ', b2Param]
      by_cases hs1 : s ≤ 1 <;> by_cases ht1 : t ≤ 1
      · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - t), max_eq_right (by linarith : (0 : ℝ) ≤ 1 - s)]
        have hid : 46 / 5 * (1 - t) ^ 2 - 46 / 5 * (1 - s) ^ 2 - -(2 * (46 / 5) * (1 - s)) * (t - s) =
            46 / 5 * (t - s) ^ 2 := by ring
        rw [hid, abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg (t - s)]
      · push Not at ht1
        rw [max_eq_left (by linarith : 1 - t ≤ 0), max_eq_right (by linarith : (0 : ℝ) ≤ 1 - s)]
        simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero]
        have h0 : 0 ≤ 1 - s := by linarith
        have hle : 1 - s ≤ t - s := by linarith
        rw [abs_le]; constructor <;> nlinarith
      · push Not at hs1
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - t), max_eq_left (by linarith : 1 - s ≤ 0)]
        simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, neg_zero, zero_mul, sub_zero]
        rw [abs_of_nonneg (by positivity)]; nlinarith
      · push Not at hs1 ht1
        rw [max_eq_left (by linarith : 1 - t ≤ 0), max_eq_left (by linarith : 1 - s ≤ 0)]
        simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, neg_zero, zero_mul, sub_zero, abs_zero]
        positivity
    have hfun : betaDisc d n = fun k => φ (((k.val : ℝ) * ((k.val : ℝ) + 1)) / ((d : ℝ) * ((d : ℝ) + 1))) := by
      funext k; rfl
    rw [hfun]
    have hbd := racahD_profile_bound (by omega : 1 ≤ n) hRsq (by norm_num) (by norm_num) φ φ' hφ' htaylor a (by omega)
    have hR_lo : (d : ℝ) ^ 2 ≤ (d : ℝ) * ((d : ℝ) + 1) := by nlinarith
    have ha1_le : ((a.val : ℝ) + 1) ≤ (33 / 32 : ℝ) * (d : ℝ) := by
      have : (a.val : ℝ) ≤ (d : ℝ) := by exact_mod_cast had
      have : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have h1 : 2 * 20 / ((d : ℝ) * ((d : ℝ) + 1)) ≤ 40 / (d : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hRsq (by positivity)]; nlinarith
    have h2 : 4 * 30 * ((a.val : ℝ) + 1) ^ 2 / ((d : ℝ) * ((d : ℝ) + 1)) ^ 2 ≤ 200 / (d : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq_a : ((a.val : ℝ) + 1) ^ 2 ≤ (33 / 32 : ℝ) ^ 2 * (d : ℝ) ^ 2 := by nlinarith
      have hsq_R : ((d : ℝ) ^ 2) ^ 2 ≤ ((d : ℝ) * ((d : ℝ) + 1)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (d : ℝ)]
    have hsum : (40 : ℝ) / (d : ℝ) ^ 2 + 200 / (d : ℝ) ^ 2 ≤ 2000 / (d : ℝ) ^ 2 := by
      rw [← add_div]; gcongr; norm_num
    linarith
  · push Not at had
    rw [ite_eq_right (not_le.mpr had)]
    have hzero : ∀ k : Fin (n + 1), d ≤ k.val → betaDisc d n k = 0 := by
      intro k hk
      have hnat : d * (d + 1) ≤ k.val * (k.val + 1) := Nat.mul_le_mul hk (by omega)
      have hreal : (d : ℝ) * ((d : ℝ) + 1) ≤ (k.val : ℝ) * ((k.val : ℝ) + 1) := by exact_mod_cast hnat
      have hdiv : 1 ≤ ((k.val : ℝ) * ((k.val : ℝ) + 1)) / ((d : ℝ) * ((d : ℝ) + 1)) := by
        rw [one_le_div hRsq]; exact hreal
      simp [betaDisc, max_eq_left (by linarith : 1 - ((k.val : ℝ) * ((k.val : ℝ) + 1)) / ((d : ℝ) * ((d : ℝ) + 1)) ≤ 0)]
    unfold racahD
    have h1 : betaDisc d n a = 0 := hzero a had.le
    split_ifs with hp hm
    · rw [h1, hzero ⟨a.val + 1, _⟩ (by simp; omega), hzero ⟨a.val - 1, _⟩ (by simp; omega)]; simp
    · rw [h1, hzero ⟨a.val + 1, _⟩ (by simp; omega)]; simp
    · rw [h1, hzero ⟨a.val - 1, _⟩ (by simp; omega)]; simp
    · simp

/-- Exact formula for `racahD n (betaDisc d n) a` on the interior `a ≤ d - 1`:
it is a polynomial of degree 2 in `t_a = a(a+1)` with coefficients `O(d^{-2})` and `O(d^{-4})`! -/
lemma racahD_betaDisc_interior {d n : ℕ} (hd : 32 ≤ d) (hn : d + 2 ≤ n) (a : Fin (n + 1)) (ha : a.val + 1 ≤ d) :
    let Rsq := (d : ℝ) * ((d : ℝ) + 1)
    let t := (a.val : ℝ) * ((a.val : ℝ) + 1)
    let N := (n : ℝ) * ((n : ℝ) + 1)
    racahD n (betaDisc d n) a =
      b2Param * (
        (2 / Rsq) * (((n : ℝ) + 1) ^ 2 - (2 * t + 1)) / N -
        (2 / Rsq ^ 2) * (((n : ℝ) + 1) ^ 2 * (2 * t + 1) - (3 * t ^ 2 + 4 * t + 1)) / N) := by
  intro Rsq t N
  have hR : 0 < Rsq := by dsimp [Rsq]; positivity
  have hN : 0 < N := by
    dsimp [N]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    positivity
  have hpoly : ∀ k : Fin (n + 1), k.val ≤ d →
      betaDisc d n k = b2Param * (1 - 2 * ((k.val : ℝ) * ((k.val : ℝ) + 1)) / Rsq +
        ((k.val : ℝ) * ((k.val : ℝ) + 1)) ^ 2 / Rsq ^ 2) := by
    intro k hk
    have hnat : k.val * (k.val + 1) ≤ d * (d + 1) := Nat.mul_le_mul hk (by omega)
    have hreal : (k.val : ℝ) * ((k.val : ℝ) + 1) ≤ Rsq := by dsimp [Rsq]; exact_mod_cast hnat
    have hdiv : ((k.val : ℝ) * ((k.val : ℝ) + 1)) / Rsq ≤ 1 := (div_le_one hR).mpr hreal
    unfold betaDisc
    rw [max_eq_right (by dsimp [Rsq] at hdiv; linarith)]
    dsimp [Rsq]; field_simp; ring
  unfold racahD
  have ha1 : a.val + 1 ≤ n := by omega
  rw [dite_eq_left ha1, hpoly a (by omega), hpoly ⟨a.val + 1, _⟩ (by simp; omega)]
  have h1 := racahA_first_diff (by omega : 1 ≤ n) (by omega : a.val < n)
  have h3 := racahA_third_diff (by omega : 1 ≤ n) (by omega : a.val < n)
  have h2a1 : (2 * (a.val : ℝ) + 1) ≠ 0 := by positivity
  by_cases ha0 : 1 ≤ a.val
  · rw [dite_eq_left ha0, hpoly ⟨a.val - 1, _⟩ (by simp; omega)]
    have hcast_m : ((a.val - 1 : ℕ) : ℝ) = (a.val : ℝ) - 1 := by rw [Nat.cast_sub ha0]; norm_num
    simp only [Nat.cast_add, Nat.cast_one, hcast_m]
    have hnum :
        racahA n (a.val + 1) *
          (b2Param * (1 - 2 * t / Rsq + t ^ 2 / Rsq ^ 2) -
           b2Param * (1 - 2 * (((a.val : ℝ) + 1) * (((a.val : ℝ) + 1) + 1)) / Rsq +
             (((a.val : ℝ) + 1) * (((a.val : ℝ) + 1) + 1)) ^ 2 / Rsq ^ 2)) +
        racahA n a.val *
          (b2Param * (1 - 2 * t / Rsq + t ^ 2 / Rsq ^ 2) -
           b2Param * (1 - 2 * (((a.val : ℝ) - 1) * (((a.val : ℝ) - 1) + 1)) / Rsq +
             (((a.val : ℝ) - 1) * (((a.val : ℝ) - 1) + 1)) ^ 2 / Rsq ^ 2)) =
        b2Param * ((2 / Rsq) * (2 * ((a.val : ℝ) + 1) * racahA n (a.val + 1) - 2 * (a.val : ℝ) * racahA n a.val) -
          (1 / Rsq ^ 2) * (4 * ((a.val : ℝ) + 1) ^ 3 * racahA n (a.val + 1) - 4 * (a.val : ℝ) ^ 3 * racahA n a.val)) := by
      dsimp [t]; ring
    change _ / (2 * (a.val : ℝ) + 1) = _
    rw [hnum, h1, h3]
    dsimp [t, N]; field_simp
  · rw [dite_eq_right ha0]
    have ha_eq0 : a.val = 0 := by omega
    dsimp only
    rw [add_zero]
    dsimp [t, N] at h1 h3 ⊢
    simp only [ha_eq0, Nat.cast_zero, zero_add, mul_zero, zero_mul, add_zero, div_one] at h1 h3 ⊢
    have h1' : 2 * 1 * racahA n 1 = 1 * (((n : ℝ) + 1) ^ 2 - 1) / ((n : ℝ) * ((n : ℝ) + 1)) := by
      simpa using h1
    have h3' : 4 * 1 ^ 3 * racahA n 1 = 2 * 1 * (((n : ℝ) + 1) ^ 2 * 1 - 1) / ((n : ℝ) * ((n : ℝ) + 1)) := by
      simpa using h3
    have hnum : racahA n 1 *
        (b2Param * (1 - 0 / Rsq + 0 ^ 2 / Rsq ^ 2) -
         b2Param * (1 - 2 * (1 * (1 + 1)) / Rsq + (1 * (1 + 1)) ^ 2 / Rsq ^ 2)) =
        b2Param * ((2 / Rsq) * (2 * 1 * racahA n 1) - (1 / Rsq ^ 2) * (4 * 1 ^ 3 * racahA n 1)) := by
      ring
    simp only [Nat.cast_one]
    rw [hnum, h1', h3']
    field_simp; ring

set_option maxHeartbeats 600000 in
/-- Step 2 `D_a^2` summation bound for `betaDisc`:
`∑_a (2 a + 1) |racahD n (racahD n (betaDisc d n)) a| ≤ 100000 / d`. -/
lemma racahD2_betaDisc_sum_bound {d n : ℕ} (hd : 32 ≤ d) (hn : d ^ 2 / 2 ≤ n) :
    ∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * |racahD n (racahD n (betaDisc d n)) a| ≤
      100000 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hn_ge : d + 2 ≤ n := by
    have : 32 * d ≤ d ^ 2 := by nlinarith
    omega
  have hRsq : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 1) := by positivity
  have hN : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    positivity
  -- Split into interior `a ≤ d - 2`, boundary `d - 1 ≤ a ≤ d + 1`, and zero tail `a ≥ d + 2`.
  have hpt : ∀ a : Fin (n + 1),
      (2 * (a.val : ℝ) + 1) * |racahD n (racahD n (betaDisc d n)) a| ≤
        if a.val ≤ d - 2 then (2 * (a.val : ℝ) + 1) * (20000 / (d : ℝ) ^ 4)
        else if a.val ≤ d + 1 then (2 * (a.val : ℝ) + 1) * (8000 / (d : ℝ) ^ 2)
        else 0 := by
    intro a
    by_cases hint : a.val ≤ d - 2
    · rw [ite_eq_left hint]
      gcongr
      -- On `a ≤ d - 2`, `a - 1, a, a + 1` all satisfy `≤ d - 1`, so `racahD_betaDisc_interior` applies!
      let Rsq := (d : ℝ) * ((d : ℝ) + 1)
      let N := (n : ℝ) * ((n : ℝ) + 1)
      let ψ : ℝ → ℝ := fun u =>
        b2Param * ((2 / Rsq) * (((n : ℝ) + 1) ^ 2 - (2 * (Rsq * u) + 1)) / N -
          (2 / Rsq ^ 2) * (((n : ℝ) + 1) ^ 2 * (2 * (Rsq * u) + 1) -
            (3 * (Rsq * u) ^ 2 + 4 * (Rsq * u) + 1)) / N)
      let ψ' : ℝ → ℝ := fun u =>
        b2Param * (-4 / N - (2 / Rsq) * (2 * ((n : ℝ) + 1) ^ 2 - 6 * Rsq * u - 4) / N)
      have heq_D : racahD n (racahD n (betaDisc d n)) a =
          racahD n (fun k => ψ (((k.val : ℝ) * ((k.val : ℝ) + 1)) / Rsq)) a := by
        set g := racahD n (betaDisc d n)
        have ha1 : a.val + 1 ≤ n := by omega
        have h0 : g a = ψ (((a.val : ℝ) * ((a.val : ℝ) + 1)) / Rsq) := by
          dsimp [g]; rw [racahD_betaDisc_interior hd hn_ge a (by omega)]
          dsimp [ψ, Rsq, N]; rw [mul_div_cancel₀ _ hRsq.ne']
        have hp : g ⟨a.val + 1, by omega⟩ =
            ψ ((((⟨a.val + 1, by omega⟩ : Fin (n + 1)).val : ℝ) * (((⟨a.val + 1, by omega⟩ : Fin (n + 1)).val : ℝ) + 1)) / Rsq) := by
          dsimp [g]; rw [racahD_betaDisc_interior hd hn_ge ⟨a.val + 1, by omega⟩ (by simp; omega)]
          dsimp [ψ, Rsq, N]; rw [mul_div_cancel₀ _ hRsq.ne']
        unfold racahD
        by_cases ha0 : 1 ≤ a.val
        · have hm : g ⟨a.val - 1, by omega⟩ =
              ψ ((((⟨a.val - 1, by omega⟩ : Fin (n + 1)).val : ℝ) * (((⟨a.val - 1, by omega⟩ : Fin (n + 1)).val : ℝ) + 1)) / Rsq) := by
            dsimp [g]; rw [racahD_betaDisc_interior hd hn_ge ⟨a.val - 1, by omega⟩ (by simp; omega)]
            dsimp [ψ, Rsq, N]; rw [mul_div_cancel₀ _ hRsq.ne']
          simp only [ha1, ha0, ↓reduceDIte, h0, hp, hm]
        · simp only [ha1, ha0, ↓reduceDIte, h0, hp]
      rw [heq_D]
      let c1 : ℝ := b2Param * (-4 / N - 4 * ((n : ℝ) + 1) ^ 2 / (Rsq * N) + 8 / (Rsq * N))
      let c2 : ℝ := b2Param * (6 / N)
      have hc1 : |c1| ≤ 100 / (d : ℝ) ^ 2 := by
        have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hn_lo : (d : ℝ) ^ 2 / 3 ≤ (n : ℝ) := by
          have : d ^ 2 ≤ 2 * n + 1 := by omega
          have hcast : (d : ℝ) ^ 2 ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast this
          nlinarith
        have hN_lo : (d : ℝ) ^ 4 / 9 ≤ N := by dsimp [N]; nlinarith
        have hR_lo : (d : ℝ) ^ 2 ≤ Rsq := by dsimp [Rsq]; nlinarith
        have hd2 : (1024 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        have h1 : 4 / N ≤ 1 / (d : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ hN (by positivity)]
          have : 4 * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 / 9 := by nlinarith
          linarith
        have h2 : 4 * ((n : ℝ) + 1) ^ 2 / (Rsq * N) ≤ 6 / (d : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by nlinarith
          have hrat : ((n : ℝ) + 1) ^ 2 ≤ (3 / 2 : ℝ) * N := by dsimp [N]; nlinarith
          have hmul1 : 4 * ((n : ℝ) + 1) ^ 2 * (d : ℝ) ^ 2 ≤ 6 * N * (d : ℝ) ^ 2 := by nlinarith
          have hmul2 : 6 * N * (d : ℝ) ^ 2 ≤ 6 * (Rsq * N) := by nlinarith
          linarith
        have h3 : 8 / (Rsq * N) ≤ 1 / (d : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hRN : (d : ℝ) ^ 6 / 9 ≤ Rsq * N := by nlinarith
          have hd4 : (1024 : ℝ) ≤ (d : ℝ) ^ 4 := by nlinarith
          have : 8 * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 6 / 9 := by nlinarith
          linarith
        dsimp [c1, b2Param]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 46 / 5)]
        have hinner : |-4 / N - 4 * ((n : ℝ) + 1) ^ 2 / (Rsq * N) + 8 / (Rsq * N)| ≤ 8 / (d : ℝ) ^ 2 := by
          have hsum8 : (1 : ℝ) / (d : ℝ) ^ 2 + 6 / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 2 = 8 / (d : ℝ) ^ 2 := by ring
          rw [neg_div, abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ 4 / N by positivity,
            show (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) ^ 2 / (Rsq * N) by positivity,
            show (0 : ℝ) ≤ 8 / (Rsq * N) by positivity]
        have h9 : (46 / 5 : ℝ) * (8 / (d : ℝ) ^ 2) ≤ 100 / (d : ℝ) ^ 2 := by
          rw [show (46 / 5 : ℝ) * (8 / (d : ℝ) ^ 2) = (368 / 5) / (d : ℝ) ^ 2 by ring]
          gcongr; norm_num
        nlinarith
      have hc2 : |c2| ≤ 600 / (d : ℝ) ^ 4 := by
        have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hn_lo : (d : ℝ) ^ 2 / 3 ≤ (n : ℝ) := by
          have : d ^ 2 ≤ 2 * n + 1 := by omega
          have hcast : (d : ℝ) ^ 2 ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast this
          nlinarith
        have hN_lo : (d : ℝ) ^ 4 / 9 ≤ N := by dsimp [N]; nlinarith
        dsimp [c2, b2Param]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 46 / 5), abs_of_pos (by positivity)]
        rw [show (46 / 5 : ℝ) * (6 / N) = (276 / 5) / N by ring, div_le_div_iff₀ hN (by positivity)]
        nlinarith [sq_nonneg (d : ℝ)]
      have hψ_diff : ∀ s t : ℝ, ψ s - ψ t = c1 * (s - t) + c2 * (s ^ 2 - t ^ 2) := by
        intro s t
        have hR_ne : Rsq ≠ 0 := hRsq.ne'
        have hN_ne : N ≠ 0 := hN.ne'
        dsimp [ψ, c1, c2]; field_simp; ring
      have h1 := racahA_first_diff (by omega : 1 ≤ n) (by omega : a.val < n)
      have h3 := racahA_third_diff (by omega : 1 ≤ n) (by omega : a.val < n)
      have hD_eq : racahD n (fun k => ψ (((k.val : ℝ) * ((k.val : ℝ) + 1)) / Rsq)) a =
          -(c1 / Rsq) * ((((n : ℝ) + 1) ^ 2 - (2 * (a.val : ℝ) ^ 2 + 2 * (a.val : ℝ) + 1)) / N) -
          (c2 / Rsq ^ 2) * (2 * (((n : ℝ) + 1) ^ 2 * (2 * (a.val : ℝ) * ((a.val : ℝ) + 1) + 1) -
            (3 * ((a.val : ℝ) * ((a.val : ℝ) + 1)) ^ 2 + 4 * (a.val : ℝ) * ((a.val : ℝ) + 1) + 1)) / N) := by
        unfold racahD
        have ha1 : a.val + 1 ≤ n := by omega
        rw [dite_eq_left ha1]
        have h2a1 : (2 * (a.val : ℝ) + 1) ≠ 0 := by positivity
        by_cases ha0 : 1 ≤ a.val
        · rw [dite_eq_left ha0, hψ_diff, hψ_diff]
          have hcast_m : ((a.val - 1 : ℕ) : ℝ) = (a.val : ℝ) - 1 := by rw [Nat.cast_sub ha0]; norm_num
          simp only [Nat.cast_add, Nat.cast_one, hcast_m]
          have hnum :
              racahA n (a.val + 1) *
                (c1 * ((a.val : ℝ) * ((a.val : ℝ) + 1) / Rsq -
                  ((a.val : ℝ) + 1) * ((a.val : ℝ) + 1 + 1) / Rsq) +
                 c2 * (((a.val : ℝ) * ((a.val : ℝ) + 1) / Rsq) ^ 2 -
                  (((a.val : ℝ) + 1) * ((a.val : ℝ) + 1 + 1) / Rsq) ^ 2)) +
              racahA n a.val *
                (c1 * ((a.val : ℝ) * ((a.val : ℝ) + 1) / Rsq -
                  ((a.val : ℝ) - 1) * ((a.val : ℝ) - 1 + 1) / Rsq) +
                 c2 * (((a.val : ℝ) * ((a.val : ℝ) + 1) / Rsq) ^ 2 -
                  (((a.val : ℝ) - 1) * ((a.val : ℝ) - 1 + 1) / Rsq) ^ 2)) =
              -(c1 / Rsq) * (2 * ((a.val : ℝ) + 1) * racahA n (a.val + 1) - 2 * (a.val : ℝ) * racahA n a.val) -
              (c2 / Rsq ^ 2) * (4 * ((a.val : ℝ) + 1) ^ 3 * racahA n (a.val + 1) - 4 * (a.val : ℝ) ^ 3 * racahA n a.val) := by
            ring
          change _ / (2 * (a.val : ℝ) + 1) = _
          rw [hnum, h1, h3]
          dsimp [N]; field_simp
        · rw [dite_eq_right ha0]
          have ha_eq0 : a.val = 0 := by omega
          dsimp only
          rw [add_zero]
          simp only [ha_eq0, Nat.cast_zero, zero_add, mul_zero, zero_mul, add_zero, div_one, Nat.cast_one] at h1 h3 ⊢
          have h1' : 2 * 1 * racahA n 1 = 1 * (((n : ℝ) + 1) ^ 2 - 1) / N := by simpa [N] using h1
          have h3' : 4 * 1 ^ 3 * racahA n 1 = 2 * 1 * (((n : ℝ) + 1) ^ 2 * 1 - 1) / N := by simpa [N] using h3
          rw [hψ_diff]
          have hnum : racahA n 1 *
              (c1 * (0 / Rsq - 1 * (1 + 1) / Rsq) + c2 * ((0 / Rsq) ^ 2 - (1 * (1 + 1) / Rsq) ^ 2)) =
              -(c1 / Rsq) * (2 * 1 * racahA n 1) - (c2 / Rsq ^ 2) * (4 * 1 ^ 3 * racahA n 1) := by ring
          rw [hnum, h1', h3']
          field_simp; ring
      rw [hD_eq]
      have hrat1 : |(((n : ℝ) + 1) ^ 2 - (2 * (a.val : ℝ) ^ 2 + 2 * (a.val : ℝ) + 1)) / N| ≤ 2 := by
        rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
        have han : (a.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : a.val ≤ n)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have ha_nn : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
        rw [abs_le]; constructor <;> nlinarith
      have hrat2 : |2 * (((n : ℝ) + 1) ^ 2 * (2 * (a.val : ℝ) * ((a.val : ℝ) + 1) + 1) -
          (3 * ((a.val : ℝ) * ((a.val : ℝ) + 1)) ^ 2 + 4 * (a.val : ℝ) * ((a.val : ℝ) + 1) + 1)) / N| ≤ 10 * Rsq := by
        rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
        have hat_le : (a.val : ℝ) * ((a.val : ℝ) + 1) ≤ Rsq := by
          dsimp [Rsq]; exact_mod_cast Nat.mul_le_mul (by omega : a.val ≤ d) (by omega : a.val + 1 ≤ d + 1)
        have hR_le_N : Rsq ≤ N := by
          dsimp [Rsq, N]; exact_mod_cast Nat.mul_le_mul (by omega : d ≤ n) (by omega : d + 1 ≤ n + 1)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hR_ge10 : 10 ≤ Rsq := by dsimp [Rsq]; nlinarith
        have hN_ge : ((n : ℝ) + 1) ^ 2 ≤ 2 * N := by dsimp [N]; nlinarith
        set t := (a.val : ℝ) * ((a.val : ℝ) + 1)
        have ht_nn : 0 ≤ t := by dsimp [t]; positivity
        have h1' : 2 * (((n : ℝ) + 1) ^ 2 * (2 * t + 1)) ≤ 10 * Rsq * N := by nlinarith
        have h2' : 2 * (3 * t ^ 2 + 4 * t + 1) ≤ 10 * Rsq * N := by nlinarith
        rw [abs_le]; constructor <;> nlinarith
      have hterm1 : |-(c1 / Rsq) * ((((n : ℝ) + 1) ^ 2 - (2 * (a.val : ℝ) ^ 2 + 2 * (a.val : ℝ) + 1)) / N)| ≤
          200 / (d : ℝ) ^ 4 := by
        rw [abs_mul, abs_neg, abs_div, abs_of_pos hRsq]
        have hR_lo : (d : ℝ) ^ 2 ≤ Rsq := by dsimp [Rsq]; nlinarith
        have hle : |c1| / Rsq ≤ 100 / (d : ℝ) ^ 4 := by
          calc |c1| / Rsq ≤ (100 / (d : ℝ) ^ 2) / (d : ℝ) ^ 2 :=
                div_le_div₀ (by positivity) hc1 (by positivity) hR_lo
            _ = 100 / (d : ℝ) ^ 4 := by ring
        calc |c1| / Rsq * |(((n : ℝ) + 1) ^ 2 - (2 * (a.val : ℝ) ^ 2 + 2 * (a.val : ℝ) + 1)) / N|
            ≤ (100 / (d : ℝ) ^ 4) * 2 := mul_le_mul hle hrat1 (abs_nonneg _) (by positivity)
          _ = 200 / (d : ℝ) ^ 4 := by ring
      have hterm2 : |(c2 / Rsq ^ 2) * (2 * (((n : ℝ) + 1) ^ 2 * (2 * (a.val : ℝ) * ((a.val : ℝ) + 1) + 1) -
          (3 * ((a.val : ℝ) * ((a.val : ℝ) + 1)) ^ 2 + 4 * (a.val : ℝ) * ((a.val : ℝ) + 1) + 1)) / N)| ≤
          6000 / (d : ℝ) ^ 4 := by
        rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < Rsq ^ 2)]
        have hR_lo : (d : ℝ) ^ 2 ≤ Rsq := by dsimp [Rsq]; nlinarith
        have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hR_ge1 : 1 ≤ Rsq := by nlinarith
        calc |c2| / Rsq ^ 2 * |2 * (((n : ℝ) + 1) ^ 2 * (2 * (a.val : ℝ) * ((a.val : ℝ) + 1) + 1) -
              (3 * ((a.val : ℝ) * ((a.val : ℝ) + 1)) ^ 2 + 4 * (a.val : ℝ) * ((a.val : ℝ) + 1) + 1)) / N|
            ≤ (600 / (d : ℝ) ^ 4 / Rsq ^ 2) * (10 * Rsq) :=
              mul_le_mul (div_le_div_of_nonneg_right hc2 (by positivity)) hrat2 (abs_nonneg _) (by positivity)
          _ = (6000 / (d : ℝ) ^ 4) / Rsq := by field_simp; ring
          _ ≤ 6000 / (d : ℝ) ^ 4 := div_le_self (by positivity) hR_ge1
      calc |-(c1 / Rsq) * _ - (c2 / Rsq ^ 2) * _|
          ≤ |-(c1 / Rsq) * _| + |(c2 / Rsq ^ 2) * _| := abs_sub _ _
        _ ≤ 200 / (d : ℝ) ^ 4 + 6000 / (d : ℝ) ^ 4 := add_le_add hterm1 hterm2
        _ ≤ 20000 / (d : ℝ) ^ 4 := by rw [← add_div]; gcongr; norm_num
    · push Not at hint
      rw [ite_eq_right (not_le.mpr hint)]
      by_cases hbdry : a.val ≤ d + 1
      · rw [ite_eq_left hbdry]
        gcongr
        set g := racahD n (betaDisc d n)
        unfold racahD
        have ha1 : a.val + 1 ≤ n := by omega
        have ha0 : 1 ≤ a.val := by omega
        rw [dite_eq_left ha1, dite_eq_left ha0, abs_div, abs_of_pos (by positivity : 0 < 2 * (a.val : ℝ) + 1),
          div_le_iff₀ (by positivity)]
        have h0 := racahD_betaDisc_bound hd hn_ge a
        have hp := racahD_betaDisc_bound hd hn_ge ⟨a.val + 1, by omega⟩
        have hm := racahD_betaDisc_bound hd hn_ge ⟨a.val - 1, by omega⟩
        have h0' : |g a| ≤ 2000 / (d : ℝ) ^ 2 := by
          dsimp [g]; split_ifs at h0 <;> linarith [show (0 : ℝ) ≤ 2000 / (d : ℝ) ^ 2 by positivity]
        have hp' : |g ⟨a.val + 1, by omega⟩| ≤ 2000 / (d : ℝ) ^ 2 := by
          dsimp [g]; split_ifs at hp <;> linarith [show (0 : ℝ) ≤ 2000 / (d : ℝ) ^ 2 by positivity]
        have hm' : |g ⟨a.val - 1, by omega⟩| ≤ 2000 / (d : ℝ) ^ 2 := by
          dsimp [g]; split_ifs at hm <;> linarith [show (0 : ℝ) ≤ 2000 / (d : ℝ) ^ 2 by positivity]
        have hAp := racahA_le_val (by omega : 1 ≤ n) ha1
        have hAm := racahA_le_val (by omega : 1 ≤ n) (by omega : a.val ≤ n)
        have hAp_nn := racahA_nonneg (n := n) (k := a.val + 1) (by omega)
        have hAm_nn := racahA_nonneg (n := n) (k := a.val) (by omega)
        have h4k : (2000 : ℝ) / (d : ℝ) ^ 2 + 2000 / (d : ℝ) ^ 2 = 4000 / (d : ℝ) ^ 2 := by ring
        calc |racahA n (a.val + 1) * (g a - g ⟨a.val + 1, by omega⟩) +
              racahA n a.val * (g a - g ⟨a.val - 1, by omega⟩)|
            ≤ racahA n (a.val + 1) * |g a - g ⟨a.val + 1, by omega⟩| +
              racahA n a.val * |g a - g ⟨a.val - 1, by omega⟩| := by
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul, abs_of_nonneg hAp_nn, abs_of_nonneg hAm_nn]
          _ ≤ (((a.val + 1 : ℕ) : ℝ)) * (4000 / (d : ℝ) ^ 2) + (a.val : ℝ) * (4000 / (d : ℝ) ^ 2) := by
                gcongr
                · exact (abs_sub _ _).trans (by linarith)
                · exact (abs_sub _ _).trans (by linarith)
          _ = (4000 / (d : ℝ) ^ 2) * (2 * (a.val : ℝ) + 1) := by push_cast; ring
          _ ≤ (8000 / (d : ℝ) ^ 2) * (2 * (a.val : ℝ) + 1) := by gcongr; norm_num
      · push Not at hbdry
        rw [ite_eq_right (not_le.mpr hbdry)]
        set g := racahD n (betaDisc d n)
        have hzero : ∀ k : Fin (n + 1), d < k.val → g k = 0 := by
          intro k hk
          have h := racahD_betaDisc_bound hd hn_ge k
          rw [ite_eq_right (not_le.mpr hk)] at h
          exact abs_nonpos_iff.mp h
        unfold racahD
        have h0 := hzero a (by omega)
        split_ifs with hp hm
        · rw [h0, hzero ⟨a.val + 1, _⟩ (by simp; omega), hzero ⟨a.val - 1, _⟩ (by simp; omega)]; simp
        · rw [h0, hzero ⟨a.val + 1, _⟩ (by simp; omega)]; simp
        · rw [h0, hzero ⟨a.val - 1, _⟩ (by simp; omega)]; simp
        · simp
  -- Sum `hpt` over `Fin (n + 1)`: interior `≤ d^2 * (20000 / d^4)`, boundary `≤ 3 * (2d + 3) * (8000 / d^2)`.
  have hsum_le : ∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * |racahD n (racahD n (betaDisc d n)) a| ≤
      ∑ a : Fin (n + 1),
        (if a.val ≤ d - 2 then (2 * (a.val : ℝ) + 1) * (20000 / (d : ℝ) ^ 4) else 0) +
      ∑ a : Fin (n + 1),
        (if d - 1 ≤ a.val ∧ a.val ≤ d + 1 then (2 * (a.val : ℝ) + 1) * (8000 / (d : ℝ) ^ 2) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have h := hpt a
    by_cases h1 : a.val ≤ d - 2
    · have hnot : ¬ (d - 1 ≤ a.val ∧ a.val ≤ d + 1) := by omega
      simp only [h1, hnot, ↓reduceIte, add_zero] at h ⊢; exact h
    · by_cases h2 : a.val ≤ d + 1
      · have h2' : d - 1 ≤ a.val ∧ a.val ≤ d + 1 := by omega
        simp only [h1, h2, h2', ↓reduceIte, zero_add] at h ⊢; exact h
      · simp [h1, h2] at h ⊢; exact h
  have hs1 : ∑ a : Fin (n + 1), (if a.val ≤ d - 2 then (2 * (a.val : ℝ) + 1) * (20000 / (d : ℝ) ^ 4) else 0) ≤
      40000 / (d : ℝ) ^ 2 := by
    rw [← Finset.sum_filter]
    have hcard : (Finset.univ.filter fun a : Fin (n + 1) => a.val ≤ d - 2).card ≤ d := by
      have hinj : Set.InjOn (fun a : Fin (n + 1) => a.val) (Finset.univ.filter fun a : Fin (n + 1) => a.val ≤ d - 2 : Set (Fin (n + 1))) :=
        fun _ _ _ _ h => Fin.ext h
      have hsub : (Finset.univ.filter fun a : Fin (n + 1) => a.val ≤ d - 2).image (fun a : Fin (n + 1) => a.val) ⊆ Finset.range d := by
        intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        have := (Finset.mem_filter.mp ha).2; exact Finset.mem_range.mpr (by omega)
      calc (Finset.univ.filter fun a : Fin (n + 1) => a.val ≤ d - 2).card
          = ((Finset.univ.filter fun a : Fin (n + 1) => a.val ≤ d - 2).image (fun a : Fin (n + 1) => a.val)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range d).card := Finset.card_le_card hsub
        _ = d := Finset.card_range d
    calc ∑ a ∈ Finset.univ.filter fun a : Fin (n + 1) => a.val ≤ d - 2, (2 * (a.val : ℝ) + 1) * (20000 / (d : ℝ) ^ 4)
        ≤ ∑ _a ∈ Finset.univ.filter fun a : Fin (n + 1) => a.val ≤ d - 2, (2 * (d : ℝ)) * (20000 / (d : ℝ) ^ 4) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hle : (a.val : ℝ) ≤ (d : ℝ) - 1 := by
            have := (Finset.mem_filter.mp ha).2
            have : a.val + 1 ≤ d := by omega
            have : (a.val : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
            linarith
          gcongr; linarith
      _ = ((Finset.univ.filter fun a : Fin (n + 1) => a.val ≤ d - 2).card : ℝ) * ((2 * (d : ℝ)) * (20000 / (d : ℝ) ^ 4)) := by simp
      _ ≤ (d : ℝ) * ((2 * (d : ℝ)) * (20000 / (d : ℝ) ^ 4)) := by gcongr
      _ = 40000 / (d : ℝ) ^ 2 := by ring_nf; field_simp
  have hs2 : ∑ a : Fin (n + 1),
      (if d - 1 ≤ a.val ∧ a.val ≤ d + 1 then (2 * (a.val : ℝ) + 1) * (8000 / (d : ℝ) ^ 2) else 0) ≤
      72000 / (d : ℝ) := by
    rw [← Finset.sum_filter]
    have hcard : (Finset.univ.filter fun a : Fin (n + 1) => d - 1 ≤ a.val ∧ a.val ≤ d + 1).card ≤ 3 := by
      have hinj : Set.InjOn (fun a : Fin (n + 1) => a.val)
          (Finset.univ.filter fun a : Fin (n + 1) => d - 1 ≤ a.val ∧ a.val ≤ d + 1 : Set (Fin (n + 1))) :=
        fun _ _ _ _ h => Fin.ext h
      have hsub : (Finset.univ.filter fun a : Fin (n + 1) => d - 1 ≤ a.val ∧ a.val ≤ d + 1).image (fun a : Fin (n + 1) => a.val) ⊆
          {d - 1, d, d + 1} := by
        intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        have := (Finset.mem_filter.mp ha).2
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      calc (Finset.univ.filter fun a : Fin (n + 1) => d - 1 ≤ a.val ∧ a.val ≤ d + 1).card
          = ((Finset.univ.filter fun a : Fin (n + 1) => d - 1 ≤ a.val ∧ a.val ≤ d + 1).image (fun a : Fin (n + 1) => a.val)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ({d - 1, d, d + 1} : Finset ℕ).card := Finset.card_le_card hsub
        _ ≤ 3 := by
            calc ({d - 1, d, d + 1} : Finset ℕ).card ≤ ({d, d + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({d + 1} : Finset ℕ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
              _ = 3 := by simp
    calc ∑ a ∈ Finset.univ.filter fun a : Fin (n + 1) => d - 1 ≤ a.val ∧ a.val ≤ d + 1,
            (2 * (a.val : ℝ) + 1) * (8000 / (d : ℝ) ^ 2)
        ≤ ∑ _a ∈ Finset.univ.filter fun a : Fin (n + 1) => d - 1 ≤ a.val ∧ a.val ≤ d + 1,
            (3 * (d : ℝ)) * (8000 / (d : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hle : (a.val : ℝ) ≤ (d : ℝ) + 1 := by
            have := (Finset.mem_filter.mp ha).2.2; exact_mod_cast this
          have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          gcongr; linarith
      _ = ((Finset.univ.filter fun a : Fin (n + 1) => d - 1 ≤ a.val ∧ a.val ≤ d + 1).card : ℝ) *
            ((3 * (d : ℝ)) * (8000 / (d : ℝ) ^ 2)) := by simp
      _ ≤ (3 : ℝ) * ((3 * (d : ℝ)) * (8000 / (d : ℝ) ^ 2)) := by
          gcongr; exact_mod_cast hcard
      _ = 72000 / (d : ℝ) := by field_simp; ring
  have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1d : 40000 / (d : ℝ) ^ 2 ≤ 28000 / (d : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hd_pos]; nlinarith
  have hsum : (28000 : ℝ) / (d : ℝ) + 72000 / (d : ℝ) = 100000 / (d : ℝ) := by ring
  linarith

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
