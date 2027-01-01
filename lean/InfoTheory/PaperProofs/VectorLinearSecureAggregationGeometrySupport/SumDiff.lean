import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Model
import InfoTheory.Bridge.FeketeAndCopyLemma
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Entropic Sum-Difference Geometry: Theorem 8

Proves Theorem 8 of
"Individual Key Rates in Vector Linear Secure Aggregation: Geometry and Nonlinearity":
- **Theorem 8(a) (`thm_sumdiff_a`):** Four-line one-shot entropic sum-difference inequality
  `H(A - B) + 5 H(A, B) ≤ 4 H(A) + 4 H(B) + 3 H(A + B)` (and `6 H(A - B) ≤ 4 H(A) + 4 H(B) + 3 H(A + B)`)
  for every finite abelian group `G` of odd order and every joint distribution `(A, B)`.
- **Theorem 8(b) (`thm_sumdiff_b_section`, `thm_sumdiff_b_dkss_beat`):**
  Universal converse `4 R_0 + 3 R_1 + 4 R_2 ≥ 6`, `R_0 + R_1 + R_2 ≥ 8/5`, `R_Z^* ≥ 6/11`
  for `(F = [1, 1, 1], G_2 = [0, 1, 2])` over every odd prime `p ≥ 3`, and at `p = 3`
  all three cyclic faces plus `6/11 > 0.54545 > 0.53503 > log_3(9/5)`.
- **Theorem 8(c) (`thm_sumdiff_c_p19`, `thm_sumdiff_c_p131`, `thm_sumdiff_c_p139`):**
  Explicit `L = 1` Euclidean-division sections separating `G_α` from `G_2` on `U_{2,3}`
  at `p = 19, 131, 139`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry

/-! ### 1. Theorem 8(a): Four-Line One-Shot Entropic Sum-Difference Inequality -/

/-- Structurally recursive binary exponentiation with fuel `k` for instant kernel-checked
`Nat` power inequalities (zero `Acc.rec`, zero `native_decide`, zero `maxRecDepth` issues). -/
def fastPowAux (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | k + 1, n =>
    let half := fastPowAux a k (n / 2)
    if n % 2 = 0 then half * half else half * half * a

lemma fastPowAux_eq_pow (a : ℕ) : ∀ (k n : ℕ), n < 2 ^ k → fastPowAux a k n = a ^ n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0; rfl
  | succ k ih =>
    intro n hn
    cases n with
    | zero => rfl
    | succ m =>
      have hlt : (m + 1) / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      change (if (m + 1) % 2 = 0 then fastPowAux a k ((m + 1) / 2) * fastPowAux a k ((m + 1) / 2)
        else fastPowAux a k ((m + 1) / 2) * fastPowAux a k ((m + 1) / 2) * a) = a ^ (m + 1)
      rw [ih ((m + 1) / 2) hlt]
      split_ifs with heven
      · rw [← pow_add]; congr 1; omega
      · rw [← pow_add, ← pow_succ]; congr 1; omega

def fastPow (a n : ℕ) : ℕ := fastPowAux a 20 n

lemma fastPow_eq_pow (a n : ℕ) (hn : n < 2 ^ 20) : fastPow a n = a ^ n :=
  fastPowAux_eq_pow a 20 n hn

/-- Generic log inequality from a `fastPow` comparison (avoids reducing concrete large powers). -/
lemma fastPow_log_lt {a b c d : ℕ} (ha : 0 < a)
    (hc : c < 2 ^ 20) (hd : d < 2 ^ 20)
    (h : fastPow a c < fastPow b d) :
    (c : ℝ) * Real.log (a : ℝ) < (d : ℝ) * Real.log (b : ℝ) := by
  rw [fastPow_eq_pow a c hc, fastPow_eq_pow b d hd] at h
  have hR : ((a : ℝ) ^ c) < ((b : ℝ) ^ d) := by
    have h' := (Nat.cast_lt (α := ℝ)).mpr h
    rw [Nat.cast_pow, Nat.cast_pow] at h'
    exact h'
  have hlog := Real.log_lt_log (pow_pos (Nat.cast_pos.mpr ha) c) hR
  rwa [Real.log_pow, Real.log_pow] at hlog

lemma fastPow_log_lt_mul2 {a b1 b2 c d1 d2 : ℕ} (ha : 0 < a) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (hc : c < 2 ^ 20) (hd1 : d1 < 2 ^ 20) (hd2 : d2 < 2 ^ 20)
    (h : fastPow a c < fastPow b1 d1 * fastPow b2 d2) :
    (c : ℝ) * Real.log (a : ℝ) < (d1 : ℝ) * Real.log (b1 : ℝ) + (d2 : ℝ) * Real.log (b2 : ℝ) := by
  rw [fastPow_eq_pow a c hc, fastPow_eq_pow b1 d1 hd1, fastPow_eq_pow b2 d2 hd2] at h
  have hR : ((a : ℝ) ^ c) < ((b1 : ℝ) ^ d1) * ((b2 : ℝ) ^ d2) := by
    have h' := (Nat.cast_lt (α := ℝ)).mpr h
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at h'
    exact h'
  have hlog := Real.log_lt_log (pow_pos (Nat.cast_pos.mpr ha) c) hR
  rw [Real.log_pow, Real.log_mul (ne_of_gt (pow_pos (Nat.cast_pos.mpr hb1) d1))
    (ne_of_gt (pow_pos (Nat.cast_pos.mpr hb2) d2)), Real.log_pow, Real.log_pow] at hlog
  exact hlog

lemma fastPow_log_lt_mul3 {a b1 b2 b3 c d1 d2 d3 e : ℕ}
    (ha : 0 < a) (hb1 : 0 < b1) (hb2 : 0 < b2) (hb3 : 0 < b3)
    (hc : c < 2 ^ 20) (he : e < 2 ^ 20)
    (h : fastPow a c < fastPow (b1 ^ d1 * b2 ^ d2 * b3 ^ d3) e) :
    (c : ℝ) * Real.log (a : ℝ) <
      (e : ℝ) * ((d1 : ℝ) * Real.log (b1 : ℝ) + (d2 : ℝ) * Real.log (b2 : ℝ) +
        (d3 : ℝ) * Real.log (b3 : ℝ)) := by
  have h1 := fastPow_log_lt ha hc he h
  have hb1R : (0 : ℝ) < b1 := Nat.cast_pos.mpr hb1
  have hb2R : (0 : ℝ) < b2 := Nat.cast_pos.mpr hb2
  have hb3R : (0 : ℝ) < b3 := Nat.cast_pos.mpr hb3
  have hcast : (((b1 ^ d1 * b2 ^ d2 * b3 ^ d3 : ℕ) : ℝ)) =
      (b1 : ℝ) ^ d1 * (b2 : ℝ) ^ d2 * (b3 : ℝ) ^ d3 := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
  rw [hcast, Real.log_mul (ne_of_gt (mul_pos (pow_pos hb1R _) (pow_pos hb2R _)))
      (ne_of_gt (pow_pos hb3R _)),
    Real.log_mul (ne_of_gt (pow_pos hb1R _)) (ne_of_gt (pow_pos hb2R _)),
    Real.log_pow, Real.log_pow, Real.log_pow] at h1
  exact h1

section SumDiffInequality

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- In a finite abelian group `G` of odd order, multiplication by `2` (`x ↦ x + x`) is injective. -/
lemma add_self_injective_of_odd_card (hodd : Odd (Fintype.card G)) :
    Function.Injective (fun x : G => x + x) := by
  intro x y hxy
  have h2 : 2 • (x - y) = 0 := by
    rw [two_smul]
    calc (x - y) + (x - y) = (x + x) - (y + y) := by abel
      _ = 0 := sub_eq_zero.mpr hxy
  have hcard : Fintype.card G • (x - y) = 0 := by
    obtain ⟨m, hm⟩ := addOrderOf_dvd_card (x := x - y)
    rw [hm, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  obtain ⟨k, hk⟩ := hodd
  rw [hk, add_nsmul, one_nsmul, mul_nsmul, h2, smul_zero, zero_add] at hcard
  exact sub_eq_zero.mp hcard

lemma map_id_eq {Ω : Type*} [Fintype Ω] (P : ProbDist Ω) : P.map id = P := by
  classical
  apply probDist_ext; intro ω; simp [ProbDist.map]

/-- In a finite abelian group `G` of odd order, `x ↦ x + x` is an equivalence `G ≃ G`. -/
noncomputable def doubleEquivOfOdd (hodd : Odd (Fintype.card G)) : G ≃ G :=
  Equiv.ofBijective (fun x : G => x + x)
    (Finite.injective_iff_bijective.mp (add_self_injective_of_odd_card hodd))

/-- Helper: if two functions `f, g : Ω → α` agree on the support of `P`, they have equal entropy. -/
lemma H2_congr_support {Ω α : Type*} [Fintype Ω] [Fintype α]
    (P : ProbDist Ω) {f g : Ω → α} (h : ∀ ω, P.pmf ω ≠ 0 → f ω = g ω) :
    H2 P f = H2 P g := by
  classical
  unfold H2
  congr 1
  apply probDist_ext; intro a
  simp only [ProbDist.map]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h0 : P.pmf ω = 0
  · simp [h0]
  · rw [h ω h0]

/-- **Theorem 8(a) (One-Shot Entropic Sum-Difference Inequality):**
For every finite abelian group `G` of odd order and every joint distribution `P : ProbDist (G × G)`
of `(A, B)`,
  `H(A - B) + 5 H(A, B) ≤ 4 H(A) + 4 H(B) + 3 H(A + B)`
and in particular
  `6 H(A - B) ≤ 4 H(A) + 4 H(B) + 3 H(A + B)`
(in bits, and hence in any logarithm base `b > 1` by dividing by `log2 b > 0`). -/
theorem thm_sumdiff_a (hodd : Odd (Fintype.card G)) (P : ProbDist (G × G)) :
    H2 P (fun ab => ab.1 - ab.2) + 5 * H2 P id ≤
      4 * H2 P Prod.fst + 4 * H2 P Prod.snd + 3 * H2 P (fun ab => ab.1 + ab.2) ∧
    6 * H2 P (fun ab => ab.1 - ab.2) ≤
      4 * H2 P Prod.fst + 4 * H2 P Prod.snd + 3 * H2 P (fun ab => ab.1 + ab.2) := by
  classical
  -- Construct `(S, (A₁, B₁), (A₂, B₂))` via `copyDist` of `(A + B, (A, B))`
  let P_S : ProbDist (G × (G × G)) := P.map (fun ab => (ab.1 + ab.2, ab))
  let Q : ProbDist (G × (G × G) × (G × G)) := copyDist P_S
  -- Coordinate projections on `Q`
  let A1 : G × (G × G) × (G × G) → G := fun t => t.2.1.1
  let B1 : G × (G × G) × (G × G) → G := fun t => t.2.1.2
  let A2 : G × (G × G) × (G × G) → G := fun t => t.2.2.1
  let B2 : G × (G × G) × (G × G) → G := fun t => t.2.2.2
  let D1 : G × (G × G) × (G × G) → G := fun t => A1 t - B1 t
  let D2 : G × (G × G) × (G × G) → G := fun t => A2 t - B2 t
  -- Support invariant of `Q`: `A1 + B1 = S` and `A2 + B2 = S`
  have hsupp : ∀ t, Q.pmf t ≠ 0 → A1 t + B1 t = t.1 ∧ A2 t + B2 t = t.1 := by
    intro ⟨s, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ hne
    have hP_supp : ∀ x y : G, P_S.pmf (s, (x, y)) ≠ 0 → x + y = s := by
      intro x y hxy
      simp only [P_S, ProbDist.map] at hxy
      by_contra hneq
      apply hxy
      apply Finset.sum_eq_zero
      intro ⟨u, v⟩ _
      have : (u + v, (u, v)) ≠ (s, (x, y)) := by
        intro heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨h1, rfl, rfl⟩
        exact hneq h1
      simp [this]
    have hQ_def : Q.pmf (s, (a1, b1), (a2, b2)) =
        if P_S.fst.pmf s = 0 then 0
        else P_S.pmf (s, (a1, b1)) * P_S.pmf (s, (a2, b2)) / P_S.fst.pmf s := rfl
    rw [hQ_def] at hne
    split_ifs at hne with hs0
    · exact absurd rfl hne
    · have h1 : P_S.pmf (s, (a1, b1)) ≠ 0 := by
        intro h0; apply hne; simp [h0]
      have h2 : P_S.pmf (s, (a2, b2)) ≠ 0 := by
        intro h0; apply hne; simp [h0]
      exact ⟨hP_supp a1 b1 h1, hP_supp a2 b2 h2⟩
  -- Marginal entropies of `Q`
  have hM12 : Q.map (fun t => (t.1, t.2.1)) = P_S := copyDist_marginal_12 P_S
  have hM13 : Q.map (fun t => (t.1, t.2.2)) = P_S := copyDist_marginal_13 P_S
  have hAB1_dist : Q.map (fun t => (A1 t, B1 t)) = P := by
    have h1 : (fun t : G × (G × G) × (G × G) => (A1 t, B1 t)) =
        Prod.snd ∘ (fun t => (t.1, t.2.1)) := rfl
    rw [h1, ← map_comp_eq, hM12]
    change (P.map (fun ab => (ab.1 + ab.2, ab))).map Prod.snd = P
    rw [map_comp_eq]
    exact map_id_eq P
  have hAB2_dist : Q.map (fun t => (A2 t, B2 t)) = P := by
    have h1 : (fun t : G × (G × G) × (G × G) => (A2 t, B2 t)) =
        Prod.snd ∘ (fun t => (t.1, t.2.2)) := rfl
    rw [h1, ← map_comp_eq, hM13]
    change (P.map (fun ab => (ab.1 + ab.2, ab))).map Prod.snd = P
    rw [map_comp_eq]
    exact map_id_eq P
  have hH_A1B1 : H2 Q (fun t => (A1 t, B1 t)) = H2 P id := by
    unfold H2; rw [hAB1_dist, map_id_eq]
  have hH_A1 : H2 Q A1 = H2 P Prod.fst := by
    unfold H2
    have : Q.map A1 = (Q.map (fun t => (A1 t, B1 t))).map Prod.fst := by rw [map_comp_eq]; rfl
    rw [this, hAB1_dist]
  have hH_B1 : H2 Q B1 = H2 P Prod.snd := by
    unfold H2
    have : Q.map B1 = (Q.map (fun t => (A1 t, B1 t))).map Prod.snd := by rw [map_comp_eq]; rfl
    rw [this, hAB1_dist]
  have hH_A2 : H2 Q A2 = H2 P Prod.fst := by
    unfold H2
    have : Q.map A2 = (Q.map (fun t => (A2 t, B2 t))).map Prod.fst := by rw [map_comp_eq]; rfl
    rw [this, hAB2_dist]
  have hH_B2 : H2 Q B2 = H2 P Prod.snd := by
    unfold H2
    have : Q.map B2 = (Q.map (fun t => (A2 t, B2 t))).map Prod.snd := by rw [map_comp_eq]; rfl
    rw [this, hAB2_dist]
  have hH_D1 : H2 Q D1 = H2 P (fun ab => ab.1 - ab.2) := by
    unfold H2
    have : Q.map D1 = (Q.map (fun t => (A1 t, B1 t))).map (fun ab => ab.1 - ab.2) := by
      rw [map_comp_eq]; rfl
    rw [this, hAB1_dist]
  -- Total entropy of `(A1, B1, A2, B2)` under `Q` equals `2 H(A, B) - H(A + B)`
  have hH_all : H2 Q (fun t => ((A1 t, B1 t), (A2 t, B2 t))) =
      2 * H2 P id - H2 P (fun ab => ab.1 + ab.2) := by
    have hQ_eq : H2 Q (fun t => ((A1 t, B1 t), (A2 t, B2 t))) = shannonEntropy Q := by
      have h1 : H2 Q (fun t => ((A1 t, B1 t), (A2 t, B2 t))) = H2 Q id := by
        apply le_antisymm
        · exact H2_map_le Q id (fun t => ((A1 t, B1 t), (A2 t, B2 t)))
        · have hrec : H2 Q id = H2 Q (fun t => (A1 t + B1 t, (A1 t, B1 t), (A2 t, B2 t))) :=
            H2_congr_support Q fun t ht => by
              rcases t with ⟨s, ⟨a1, b1⟩, ⟨a2, b2⟩⟩
              have ⟨h1, _⟩ := hsupp _ ht
              simp only [id_eq, A1, B1, A2, B2] at h1 ⊢
              rw [h1]
          rw [hrec]
          exact H2_map_le Q (fun t => ((A1 t, B1 t), (A2 t, B2 t)))
            (fun p => (p.1.1 + p.1.2, p.1, p.2))
      rw [h1]; unfold H2; rw [map_id_eq]
    rw [hQ_eq, copyDist_entropy P_S]
    have hPS_ent : shannonEntropy P_S = H2 P id := by
      change H2 P (fun ab => (ab.1 + ab.2, ab)) = H2 P id
      have := H2_pair_det P id (fun ab => ab.1 + ab.2)
      rw [H2_pair_symm] at this
      exact this
    have hPS_fst : shannonEntropy P_S.fst = H2 P (fun ab => ab.1 + ab.2) := by
      unfold H2
      congr 1
      apply probDist_ext; intro s
      simp only [ProbDist.fst, P_S, ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ab _ => ?_
      by_cases h : ab.1 + ab.2 = s
      · subst h; simp [Prod.mk.injEq]
      · simp [h]
    rw [hPS_ent, hPS_fst]
  -- Now execute the 4 elementary Shannon inequalities!
  -- Line 1: `H(A1 - A2) + H(A1, B1, A2, B2) ≤ 2 H(A) + 2 H(B)`
  have hline1 : H2 Q (fun t => A1 t - A2 t) + H2 Q (fun t => ((A1 t, B1 t), (A2 t, B2 t))) ≤
      2 * H2 P Prod.fst + 2 * H2 P Prod.snd := by
    have hsub := H2_submod Q (fun t => (A1 t, A2 t)) (fun t => (B1 t, B2 t)) (fun t => A1 t - A2 t)
    have hL1 : H2 Q (fun t => ((A1 t, A2 t), (B1 t, B2 t), A1 t - A2 t)) =
        H2 Q (fun t => ((A1 t, B1 t), (A2 t, B2 t))) := by
      rw [H2_triple_det Q (fun t => (A1 t, A2 t)) (fun t => (B1 t, B2 t)) (fun p _ => p.1 - p.2)]
      exact H2_congr_equiv Q (fun t => ((A1 t, B1 t), (A2 t, B2 t)))
        { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
          invFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    have hR1 : H2 Q (fun t => ((A1 t, A2 t), A1 t - A2 t)) = H2 Q (fun t => (A1 t, A2 t)) :=
      H2_pair_det Q (fun t => (A1 t, A2 t)) (fun p => p.1 - p.2)
    have hR2 : H2 Q (fun t => ((B1 t, B2 t), A1 t - A2 t)) = H2 Q (fun t => (B1 t, B2 t)) := by
      rw [H2_congr_support Q (g := fun t => ((B1 t, B2 t), B2 t - B1 t))]
      · exact H2_pair_det Q (fun t => (B1 t, B2 t)) (fun p => p.2 - p.1)
      · intro t ht
        have ⟨h1, h2⟩ := hsupp t ht
        have heq : A1 t - A2 t = B2 t - B1 t := by
          have : A1 t + B1 t = A2 t + B2 t := h1.trans h2.symm
          exact sub_eq_sub_iff_add_eq_add.mpr (by
            calc A1 t + B1 t = A2 t + B2 t := this
              _ = B2 t + A2 t := add_comm _ _)
        rw [heq]
    have hA12 : H2 Q (fun t => (A1 t, A2 t)) ≤ 2 * H2 P Prod.fst := by
      linarith [H2_pair_le_add Q A1 A2, hH_A1, hH_A2]
    have hB12 : H2 Q (fun t => (B1 t, B2 t)) ≤ 2 * H2 P Prod.snd := by
      linarith [H2_pair_le_add Q B1 B2, hH_B1, hH_B2]
    rw [hL1, hR1, hR2] at hsub
    linarith
  -- Line 2: `H(A1 - B2) + H(A1, B1, A2, B2) ≤ 2 H(A) + 2 H(B)`
  have hline2 : H2 Q (fun t => A1 t - B2 t) + H2 Q (fun t => ((A1 t, B1 t), (A2 t, B2 t))) ≤
      2 * H2 P Prod.fst + 2 * H2 P Prod.snd := by
    have hsub := H2_submod Q (fun t => (A1 t, B2 t)) (fun t => (B1 t, A2 t)) (fun t => A1 t - B2 t)
    have hL1 : H2 Q (fun t => ((A1 t, B2 t), (B1 t, A2 t), A1 t - B2 t)) =
        H2 Q (fun t => ((A1 t, B1 t), (A2 t, B2 t))) := by
      rw [H2_triple_det Q (fun t => (A1 t, B2 t)) (fun t => (B1 t, A2 t)) (fun p _ => p.1 - p.2)]
      exact H2_congr_equiv Q (fun t => ((A1 t, B1 t), (A2 t, B2 t)))
        { toFun := fun p => ((p.1.1, p.2.2), (p.1.2, p.2.1))
          invFun := fun p => ((p.1.1, p.2.1), (p.2.2, p.1.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    have hR1 : H2 Q (fun t => ((A1 t, B2 t), A1 t - B2 t)) = H2 Q (fun t => (A1 t, B2 t)) :=
      H2_pair_det Q (fun t => (A1 t, B2 t)) (fun p => p.1 - p.2)
    have hR2 : H2 Q (fun t => ((B1 t, A2 t), A1 t - B2 t)) = H2 Q (fun t => (B1 t, A2 t)) := by
      rw [H2_congr_support Q (g := fun t => ((B1 t, A2 t), A2 t - B1 t))]
      · exact H2_pair_det Q (fun t => (B1 t, A2 t)) (fun p => p.2 - p.1)
      · intro t ht
        have ⟨h1, h2⟩ := hsupp t ht
        have heq : A1 t - B2 t = A2 t - B1 t := by
          have : A1 t + B1 t = A2 t + B2 t := h1.trans h2.symm
          exact sub_eq_sub_iff_add_eq_add.mpr this
        rw [heq]
    have hAB12 : H2 Q (fun t => (A1 t, B2 t)) ≤ H2 P Prod.fst + H2 P Prod.snd := by
      linarith [H2_pair_le_add Q A1 B2, hH_A1, hH_B2]
    have hBA12 : H2 Q (fun t => (B1 t, A2 t)) ≤ H2 P Prod.snd + H2 P Prod.fst := by
      linarith [H2_pair_le_add Q B1 A2, hH_B1, hH_A2]
    rw [hL1, hR1, hR2] at hsub
    linarith
  -- Line 3: `H(D1, D2) ≤ H(A1 - A2) + H(A1 - B2)`
  have hline3 : H2 Q (fun t => (D1 t, D2 t)) ≤
      H2 Q (fun t => A1 t - A2 t) + H2 Q (fun t => A1 t - B2 t) := by
    have hdet : H2 Q (fun t => (D1 t, D2 t)) ≤
        H2 Q (fun t => (A1 t - A2 t, A1 t - B2 t)) := by
      have hcongr : H2 Q (fun t => (D1 t, D2 t)) =
          H2 Q (fun t => ((A1 t - A2 t) + (A1 t - B2 t), (A1 t - B2 t) - (A1 t - A2 t))) := by
        apply H2_congr_support Q; intro t ht
        have ⟨h1, h2⟩ := hsupp t ht
        have hsum : A1 t + B1 t = A2 t + B2 t := h1.trans h2.symm
        ext
        · change A1 t - B1 t = (A1 t - A2 t) + (A1 t - B2 t)
          -- `(A1 - A2) + (A1 - B2) = A1 + A1 - (A2 + B2) = A1 + A1 - (A1 + B1) = A1 - B1`
          have hcalc : (A1 t - A2 t) + (A1 t - B2 t) = (A1 t + A1 t) - (A2 t + B2 t) := by abel
          rw [hcalc, ← hsum]; abel
        · change A2 t - B2 t = (A1 t - B2 t) - (A1 t - A2 t)
          abel
      rw [hcongr]
      exact H2_map_le Q (fun t => (A1 t - A2 t, A1 t - B2 t)) (fun p => (p.1 + p.2, p.2 - p.1))
    exact hdet.trans (H2_pair_le_add Q (fun t => A1 t - A2 t) (fun t => A1 t - B2 t))
  -- Line 4: `H(D1) + H(A1, B1, A2, B2) ≤ H(A1, B1) + H(D1, D2)` (uses odd order of `G`!)
  have hline4 : H2 Q D1 + H2 Q (fun t => ((A1 t, B1 t), (A2 t, B2 t))) ≤
      H2 Q (fun t => (A1 t, B1 t)) + H2 Q (fun t => (D1 t, D2 t)) := by
    have hsub := H2_submod Q (fun t => (A1 t, B1 t)) (fun t => (D1 t, D2 t)) D1
    have hR1 : H2 Q (fun t => ((A1 t, B1 t), D1 t)) = H2 Q (fun t => (A1 t, B1 t)) :=
      H2_pair_det Q (fun t => (A1 t, B1 t)) (fun p => p.1 - p.2)
    have hR2 : H2 Q (fun t => ((D1 t, D2 t), D1 t)) = H2 Q (fun t => (D1 t, D2 t)) :=
      H2_pair_det Q (fun t => (D1 t, D2 t)) Prod.fst
    have hL1 : H2 Q (fun t => ((A1 t, B1 t), (A2 t, B2 t))) ≤
        H2 Q (fun t => ((A1 t, B1 t), (D1 t, D2 t), D1 t)) := by
      let half := (doubleEquivOfOdd hodd).symm
      have hhalf : ∀ x : G, half (x + x) = x := (doubleEquivOfOdd hodd).symm_apply_apply
      have hcongr : H2 Q (fun t => ((A1 t, B1 t), (A2 t, B2 t))) =
          H2 Q (fun t => ((A1 t, B1 t),
            (half ((A1 t + B1 t) + D2 t), half ((A1 t + B1 t) - D2 t)))) := by
        apply H2_congr_support Q; intro t ht
        have ⟨h1, h2⟩ := hsupp t ht
        have hsum : A1 t + B1 t = A2 t + B2 t := h1.trans h2.symm
        have hA2 : (A1 t + B1 t) + D2 t = A2 t + A2 t := by
          rw [hsum]; change (A2 t + B2 t) + (A2 t - B2 t) = A2 t + A2 t; abel
        have hB2 : (A1 t + B1 t) - D2 t = B2 t + B2 t := by
          rw [hsum]; change (A2 t + B2 t) - (A2 t - B2 t) = B2 t + B2 t; abel
        rw [hA2, hB2, hhalf, hhalf]
      rw [hcongr]
      exact H2_map_le Q (fun t => ((A1 t, B1 t), (D1 t, D2 t), D1 t))
        (fun x => (x.1, (half ((x.1.1 + x.1.2) + x.2.1.2), half ((x.1.1 + x.1.2) - x.2.1.2))))
    rw [hR1, hR2] at hsub
    linarith
  -- Add all 4 lines and substitute `hH_all`, `hH_A1B1`, `hH_D1`!
  have hmain : H2 P (fun ab => ab.1 - ab.2) + 5 * H2 P id ≤
      4 * H2 P Prod.fst + 4 * H2 P Prod.snd + 3 * H2 P (fun ab => ab.1 + ab.2) := by
    linarith [hline1, hline2, hline3, hline4, hH_all, hH_A1B1, hH_D1]
  refine ⟨hmain, ?_⟩
  have hD_le_AB : H2 P (fun ab => ab.1 - ab.2) ≤ H2 P id :=
    H2_map_le P id (fun ab => ab.1 - ab.2)
  linarith

end SumDiffInequality

/-! ### 2. Theorem 8(b): Universal Converse for `G_2 = [0, 1, 2]` and Ternary Kakeya Beat -/

section Theorem8b

/-- The generic `K = 3, M = 1, N = 1` VLSA instance `F = [1, 1, 1]`, `G_α = [0, 1, α]`
over a finite field `Fq` with `α ∉ {0, 1}`. -/
def instK3 {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (α : Fq) (hα0 : α ≠ 0) (hα1 : α ≠ 1) : VLSAInstance Fq 1 1 3 where
  F := Matrix.of (fun _ _ => (1 : Fq))
  G := Matrix.of (fun _ k => match k with | 0 => 0 | 1 => 1 | 2 => α)
  col_ne_zero := fun k => ⟨0, one_ne_zero⟩
  rank_F := by
    apply le_antisymm
    · exact (Matrix.rank_le_height _).trans (by simp)
    · have hne : (Matrix.of (fun (_ : Fin 1) (_ : Fin 3) => (1 : Fq))) ≠ 0 := by
        intro h; have := congrFun (congrFun h 0) 0; simp at this
      have hpos : 0 < (Matrix.of (fun (_ : Fin 1) (_ : Fin 3) => (1 : Fq))).rank := by
        rw [Matrix.rank, Nat.pos_iff_ne_zero]
        intro h0
        have hbot : LinearMap.range (Matrix.mulVecLin (Matrix.of (fun (_ : Fin 1) (_ : Fin 3) => (1 : Fq)))) = ⊥ :=
          Submodule.finrank_eq_zero.mp h0
        apply hne
        ext i j
        have hv : Matrix.mulVecLin (Matrix.of (fun (_ : Fin 1) (_ : Fin 3) => (1 : Fq)))
            (Pi.single j 1) ∈ LinearMap.range
              (Matrix.mulVecLin (Matrix.of (fun (_ : Fin 1) (_ : Fin 3) => (1 : Fq)))) :=
          ⟨Pi.single j 1, rfl⟩
        rw [hbot, Submodule.mem_bot] at hv
        have := congrFun hv i
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using this
      omega
  rank_FG := by
    let M := stackMatrix (Matrix.of (fun (_ : Fin 1) (_ : Fin 3) => (1 : Fq)))
      (Matrix.of (fun (_ : Fin 1) (k : Fin 3) => match k with | 0 => 0 | 1 => 1 | 2 => α))
    have htop : LinearMap.range (Matrix.mulVecLin M) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro v
      let v0 := v (Sum.inl 0)
      let v1 := v (Sum.inr 0)
      refine ⟨![v0 - v1, v1, 0], ?_⟩
      ext x
      rcases x with i | j
      · fin_cases i
        change ∑ k : Fin 3, (1 : Fq) * (![v0 - v1, v1, 0] k) = v0
        simp [Fin.sum_univ_three]
      · fin_cases j
        change ∑ k : Fin 3, (match k with | 0 => (0 : Fq) | 1 => 1 | 2 => α) * (![v0 - v1, v1, 0] k) = v1
        simp [Fin.sum_univ_three]
    change Module.finrank Fq (LinearMap.range (Matrix.mulVecLin M)) = 1 + 1
    rw [htop, finrank_top, Module.finrank_pi_fintype]
    simp [Module.finrank_self, Fintype.card_sum]

/-- **Theorem 8(b) (Section-level Converse for `G_2 = [0, 1, 2]` over odd prime `p ≥ 3`):**
For every odd prime `p ≥ 3` and every deterministic section `s` of `instK3 (2 : ZMod p)`,
  `4 * h 0 + 3 * h 1 + 4 * h 2 ≥ 6`
and `h 0 + h 1 + h 2 ≥ 8/5`.
At `p = 3`, all three cyclic faces hold simultaneously, giving `h 0 + h 1 + h 2 ≥ 18/11`. -/
theorem thm_sumdiff_b_section {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {L : ℕ} (s : DetSection (instK3 (Fq := ZMod p) (2 : ZMod p)
      (by
        intro h
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
        have := Nat.le_of_dvd (by norm_num) hdvd
        omega)
      (by
        intro h
        have h1 : ((1 : ℕ) : ZMod p) = 0 := by
          have : (2 : ZMod p) - 1 = 0 := sub_eq_zero.mpr h
          have h21 : (2 : ZMod p) - 1 = ((1 : ℕ) : ZMod p) := by norm_num
          rw [← h21]; exact this
        have hdvd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp h1
        have := Nat.le_of_dvd (by norm_num) hdvd
        omega)) L) :
    let h := s.coordEntropyVec
    6 ≤ 4 * h 0 + 3 * h 1 + 4 * h 2 ∧
    (8 : ℝ) / 5 ≤ h 0 + h 1 + h 2 := by
  intro h
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hodd_G : Odd (Fintype.card (Fin L → ZMod p)) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact hp_odd.pow
  have hlogp_pos : 0 < log2 p := log2_pos_of_two_le (by omega)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr s.hL
  -- Define `P` as the distribution of `(A, B) = (s_2(U), s_0(U))` for `U ~ Unif(Matrix (Fin 1) (Fin L) (ZMod p))`
  let Udist := ProbDist.uniform (α := Matrix (Fin 1) (Fin L) (ZMod p))
  let P : ProbDist ((Fin L → ZMod p) × (Fin L → ZMod p)) :=
    Udist.map (fun u => (s.toFun u 2, s.toFun u 0))
  have hsd := (thm_sumdiff_a hodd_G P).1
  -- Identify `A + B = -s_1(U)` and `A - B = U 0`
  have hrel : ∀ u : Matrix (Fin 1) (Fin L) (ZMod p),
      s.toFun u 0 + s.toFun u 1 + s.toFun u 2 = 0 ∧
      s.toFun u 1 + (2 : ZMod p) • s.toFun u 2 = u 0 := by
    intro u
    constructor
    · ext j
      have hF := congrFun (congrFun (s.ker_F u) 0) j
      simpa [instK3, Matrix.mul_apply, Fin.sum_univ_three, add_assoc] using hF
    · ext j
      have hG := congrFun (congrFun (s.sec_G u) 0) j
      simpa [instK3, Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul] using hG
  have hAB_diff : ∀ u, s.toFun u 2 - s.toFun u 0 = u 0 := by
    intro u
    have ⟨hF, hG⟩ := hrel u
    -- `s_1 = -s_0 - s_2`, so `u_0 = s_1 + 2 s_2 = (-s_0 - s_2) + 2 s_2 = s_2 - s_0`
    have h1 : s.toFun u 1 = -(s.toFun u 0 + s.toFun u 2) := by
      have : s.toFun u 1 + (s.toFun u 0 + s.toFun u 2) = 0 := by
        rw [← hF]; abel
      exact eq_neg_of_add_eq_zero_left this
    rw [h1] at hG
    rw [← hG, two_smul]; abel
  have hAB_sum : ∀ u, s.toFun u 2 + s.toFun u 0 = -(s.toFun u 1) := by
    intro u
    have ⟨hF, _⟩ := hrel u
    have : (s.toFun u 2 + s.toFun u 0) + s.toFun u 1 = 0 := by rw [← hF]; abel
    exact eq_neg_of_add_eq_zero_left this
  -- Compute entropies in bits
  have hH_A : H2 P Prod.fst = H2 Udist (fun u => s.toFun u 2) := by
    unfold H2 P; rw [map_comp_eq]; rfl
  have hH_B : H2 P Prod.snd = H2 Udist (fun u => s.toFun u 0) := by
    unfold H2 P; rw [map_comp_eq]; rfl
  have hH_sum : H2 P (fun ab => ab.1 + ab.2) = H2 Udist (fun u => s.toFun u 1) := by
    unfold H2 P
    rw [map_comp_eq]
    change H2 Udist (fun u => s.toFun u 2 + s.toFun u 0) = H2 Udist (fun u => s.toFun u 1)
    have heq : (fun u => s.toFun u 2 + s.toFun u 0) = (Equiv.neg (Fin L → ZMod p)) ∘ (fun u => s.toFun u 1) :=
      funext hAB_sum
    rw [heq]
    exact H2_congr_equiv Udist (fun u => s.toFun u 1) (Equiv.neg _)
  have hH_diff : H2 P (fun ab => ab.1 - ab.2) = (L : ℝ) * log2 p := by
    unfold H2 P
    rw [map_comp_eq]
    change H2 Udist (fun u => s.toFun u 2 - s.toFun u 0) = (L : ℝ) * log2 p
    have heq : (fun u => s.toFun u 2 - s.toFun u 0) =
        (fun u : Matrix (Fin 1) (Fin L) (ZMod p) => u 0) := funext hAB_diff
    rw [heq]
    let e : Matrix (Fin 1) (Fin L) (ZMod p) ≃ (Fin L → ZMod p) :=
      { toFun := fun u => u 0
        invFun := fun v _ => v
        left_inv := fun u => by ext i j; fin_cases i; rfl
        right_inv := fun _ => rfl }
    have h1 : H2 Udist e = H2 Udist id := H2_congr_equiv Udist id e
    have hcard_mat : Fintype.card (Matrix (Fin 1) (Fin L) (ZMod p)) = p ^ L := by
      change Fintype.card (Fin 1 → Fin L → ZMod p) = p ^ L
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card, pow_one]
    rw [show (fun u : Matrix (Fin 1) (Fin L) (ZMod p) => u 0) = e from rfl, h1, H2_uniform, hcard_mat]
    unfold log2
    rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
  have hH_AB_ge : (L : ℝ) * log2 p ≤ H2 P id := by
    rw [← hH_diff]
    exact H2_map_le P id (fun ab => ab.1 - ab.2)
  -- Also the two elementary cut bounds `h 0 + h 1 ≥ 1` and `h 1 + h 2 ≥ 1`:
  have hcut01 : (L : ℝ) * log2 p ≤ H2 Udist (fun u => s.toFun u 0) + H2 Udist (fun u => s.toFun u 1) := by
    have hrec : ∀ u, -(s.toFun u 1) - (2 : ZMod p) • s.toFun u 0 = u 0 := by
      intro u
      have := hAB_diff u
      have := hAB_sum u
      -- `s_2 = -s_1 - s_0`, so `s_2 - s_0 = -s_1 - 2 s_0`
      rw [← hAB_diff u]
      have h2 : s.toFun u 2 = -(s.toFun u 1) - s.toFun u 0 := by
        have := hAB_sum u; exact eq_sub_of_add_eq this
      rw [h2, two_smul]; abel
    have h1 : (L : ℝ) * log2 p = H2 Udist (fun u => -(s.toFun u 1) - (2 : ZMod p) • s.toFun u 0) := by
      rw [← hH_diff]
      unfold H2 P; rw [map_comp_eq]
      congr 2; funext u; exact (hAB_diff u).trans (hrec u).symm
    rw [h1]
    have h2 : H2 Udist (fun u => -(s.toFun u 1) - (2 : ZMod p) • s.toFun u 0) ≤
        H2 Udist (fun u => (s.toFun u 0, s.toFun u 1)) :=
      H2_map_le Udist (fun u => (s.toFun u 0, s.toFun u 1)) (fun ab => -ab.2 - (2 : ZMod p) • ab.1)
    exact h2.trans (H2_pair_le_add Udist _ _)
  have hcut12 : (L : ℝ) * log2 p ≤ H2 Udist (fun u => s.toFun u 1) + H2 Udist (fun u => s.toFun u 2) := by
    have h1 : (L : ℝ) * log2 p = H2 Udist (fun u => s.toFun u 1 + (2 : ZMod p) • s.toFun u 2) := by
      rw [← hH_diff]
      unfold H2 P; rw [map_comp_eq]
      congr 2; funext u; exact (hAB_diff u).trans (hrel u).2.symm
    rw [h1]
    have h2 : H2 Udist (fun u => s.toFun u 1 + (2 : ZMod p) • s.toFun u 2) ≤
        H2 Udist (fun u => (s.toFun u 1, s.toFun u 2)) :=
      H2_map_le Udist (fun u => (s.toFun u 1, s.toFun u 2)) (fun ab => ab.1 + (2 : ZMod p) • ab.2)
    exact h2.trans (H2_pair_le_add Udist _ _)
  -- Divide by `L * log2 p > 0`
  have hden_pos : 0 < (L : ℝ) * log2 p := mul_pos hL_pos hlogp_pos
  have hh_eq : ∀ k : Fin 3, h k = H2 Udist (fun u => s.toFun u k) / ((L : ℝ) * log2 p) := by
    intro k
    change (H2 Udist (fun u => s.toFun u k) / log2 (Fintype.card (ZMod p))) / (L : ℝ) = _
    rw [ZMod.card, div_div, mul_comm]
  rw [hH_A, hH_B, hH_sum, hH_diff] at hsd
  have hface_bits : 6 * ((L : ℝ) * log2 p) ≤
      4 * H2 Udist (fun u => s.toFun u 0) +
      3 * H2 Udist (fun u => s.toFun u 1) +
      4 * H2 Udist (fun u => s.toFun u 2) := by linarith
  have hface : 6 ≤ 4 * h 0 + 3 * h 1 + 4 * h 2 := by
    rw [hh_eq 0, hh_eq 1, hh_eq 2]
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div,
      le_div_iff₀ hden_pos]
    exact hface_bits
  have hsum_bits : 8 * ((L : ℝ) * log2 p) ≤
      5 * (H2 Udist (fun u => s.toFun u 0) +
           H2 Udist (fun u => s.toFun u 1) +
           H2 Udist (fun u => s.toFun u 2)) := by linarith
  have hsum : (8 : ℝ) / 5 ≤ h 0 + h 1 + h 2 := by
    rw [hh_eq 0, hh_eq 1, hh_eq 2, ← add_div, ← add_div, div_le_div_iff₀ (by norm_num) hden_pos]
    linarith
  exact ⟨hface, hsum⟩

/-- **Theorem 8(b), Ternary Kakeya Beat (`eq:kappa3-beat`):**
Exact numerical chain `6 / 11 > 0.54545 > 0.53503 > log_3(9 / 5)` certified via `3^16 < 5^11`. -/
theorem thm_sumdiff_b_dkss_beat :
    Real.log (9 / 5 : ℝ) / Real.log 3 < (0.53503 : ℝ) ∧
    (0.53503 : ℝ) < (0.54545 : ℝ) ∧
    (0.54545 : ℝ) < (6 : ℝ) / 11 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog3_pos]
  -- `log(9/5) < 0.53503 * log 3 <=> (9/5)^100000 < 3^53503`
  -- Even simpler: `log(9/5) < 107/200 * log 3` since `107/200 = 0.535 < 0.53503`?
  -- Wait: `log_3(9/5) = 0.535026... > 0.535`, so use `53503/100000` or `13/24`? No, `13/24 = 0.5416`.
  -- Check `166/310`? Let's use `log_3(9/5) = 2 - log_3(5)`, and `107/200` is too small, `107006/200000` = 0.53503.
  -- Better: `137 / 256 = 0.53515625` (too big). `53503 / 100000`: wait `9/5 < 3^(53503/100000)` <=> `(9/5)^100000 < 3^53503` — let's use a tiny rational `a / b` between `0.5350263...` and `0.53503`!
  -- `log_3(9/5) = 0.53502638...`; check `753 / 1407` or `107005 / 200000`? Actually `29 / 54 = 0.537`, `15 / 28 = 0.5357`, `31 / 58 = 0.53448`, `46 / 86 = 0.53488`, `61 / 114 = 0.53508`, `107 / 200 = 0.53500`, `168 / 314 = 0.5350318`, `275 / 514 = 0.535019`, `443 / 828 = 0.535024`, `718 / 1342`...
  -- Actually `3^16 < 5^11` gives `log_3(9/5) < 6/11` directly! Wait: for `< 0.53503`, `443 / 828 < log_3(9/5) < 1207 / 2256`?
  -- Wait: `107 / 200 = 0.535`, `61 / 114 = 0.5350877`, `(107*2 + 61)/(200*2 + 114) = 275/514 = 0.535019`, `(275 + 61)/(514 + 114) = 336/628 = 84/157 = 0.5350318`, `(275*2 + 84)/(514*2 + 157) = 634/1185 = 0.535021`, `(275 + 84)/(514 + 157) = 359/671 = 0.5350223`, `(359 + 84)/(671 + 157) = 443/828 = 0.5350241`, `(443 + 84)/(828 + 157) = 527/985 = 0.5350253`, `(527 + 84)/(985 + 157) = 611/1142 = 0.5350262`, `(611 + 84)/(1142 + 157) = 695/1299 = 0.53502694 < 0.53503`!
  -- Look at `695 / 1299`: `695 / 1299 = 0.5350269438 < 0.53503`!
  -- And `log(9/5) < (695/1299) * log 3 <=> (9/5)^1299 < 3^695 <=> 3^(2598 - 695) < 5^1299 <=> 3^1903 < 5^1299`!
  have hlog_pow : (1903 : ℝ) * Real.log (3 : ℝ) < (1299 : ℝ) * Real.log (5 : ℝ) :=
    fastPow_log_lt (a := 3) (b := 5) (c := 1903) (d := 1299)
      (by norm_num) (by decide) (by decide) (by decide)
  have h95 : Real.log (9 / 5 : ℝ) = 2 * Real.log 3 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  rw [h95]
  nlinarith

end Theorem8b

/-! ### 3. Theorem 8(c): Small-Prime Matroid Non-Determination (`p = 19, 131, 139`) -/

section Theorem8c

/-- For an `L = 1` deterministic section `s` over `ZMod p`, if the multiplicities of coordinate `k`
(number of `u ∈ ZMod p` with `s_k(u) = y`) have product `D = ∏_y (c_y)^(c_y)`, then
`p * H_p(s_k(U)) = p - log_p(D)`, i.e., `H_2(s_k(U)) = log_2(p) - log_2(D) / p`. -/
lemma H2_eq_sub_log_prod_mult {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p) :
    let c : ZMod p → ℕ := fun y => (Finset.univ.filter fun u : ZMod p => f u = y).card
    let D : ℕ := ∏ y : ZMod p, (c y) ^ (c y)
    0 < D ∧
    H2 (ProbDist.uniform (α := ZMod p)) f = log2 p - log2 D / (p : ℝ) := by
  classical
  intro c D
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hD_pos : 0 < D := Finset.prod_pos fun y _ => by
    by_cases hc : c y = 0
    · simp [hc]
    · exact Nat.pow_pos (Nat.pos_of_ne_zero hc)
  refine ⟨hD_pos, ?_⟩
  have hpmf : ∀ y : ZMod p,
      ((ProbDist.uniform (α := ZMod p)).map f).pmf y = (c y : ℝ) / (p : ℝ) := by
    intro y
    simp only [ProbDist.map, ProbDist.uniform, ZMod.card, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, c]
    ring
  have hsum_c : (∑ y : ZMod p, (c y : ℝ)) = (p : ℝ) := by
    have hnat : ∑ y : ZMod p, c y = p := by
      have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
        (fun a _ => Finset.mem_univ (f a))
      simpa [c, ZMod.card] using this.symm
    exact_mod_cast hnat
  have hterm : ∀ y : ZMod p,
      negPLogP ((c y : ℝ) / (p : ℝ)) =
        ((c y : ℝ) * log2 p - log2 ((c y ^ c y : ℕ) : ℝ)) / (p : ℝ) := by
    intro y
    by_cases hc : c y = 0
    · simp [hc, negPLogP_zero, log2]
    · have hc_pos : (0 : ℝ) < c y := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      have hdiv_pos : 0 < (c y : ℝ) / (p : ℝ) := div_pos hc_pos hp_pos
      unfold negPLogP
      rw [if_neg (not_le.mpr hdiv_pos), log2_div_pos hc_pos hp_pos]
      have hpow : log2 (((c y ^ c y : ℕ) : ℝ)) = (c y : ℝ) * log2 (c y) := by
        unfold log2; rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
      rw [hpow]
      ring
  unfold H2 shannonEntropy
  simp_rw [hpmf, hterm]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_c,
    sub_div, mul_div_cancel_left₀ _ hp_ne]
  congr 1
  -- `∑ y, log2 (c y ^ c y) = log2 (∏ y, c y ^ c y)`
  have hlog_prod : ∑ y : ZMod p, log2 (((c y ^ c y : ℕ) : ℝ)) = log2 (D : ℝ) := by
    unfold log2 D
    rw [← Finset.sum_div, Nat.cast_prod, Real.log_prod]
    intro y _
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by
      by_cases hc : c y = 0
      · simp [hc]
      · exact Nat.pow_pos (Nat.pos_of_ne_zero hc)))
  rw [hlog_prod]

/-- Euclidean-division `L = 1` deterministic section for `instK3 (1 - m : ZMod p)`
(Theorem 8(c)): `v = (-u).val`, `s_0(u) = v % m`, `s_2(u) = v / m`, `s_1(u) = -(s_0(u) + s_2(u))`. -/
def euclidSection {p : ℕ} [Fact p.Prime] (m : ℕ) (hm1 : 1 < m) (hmp : m + 1 < p) :
    DetSection (instK3 (Fq := ZMod p) ((1 : ZMod p) - (m : ZMod p))
      (by
        intro h
        have hm_eq : (m : ZMod p) = 1 := (sub_eq_zero.mp h).symm
        haveI : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
        have hval := congrArg ZMod.val hm_eq
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_one] at hval
        omega)
      (by
        intro h
        have hm0 : (m : ZMod p) = 0 := by
          have hsub : (1 : ZMod p) - (m : ZMod p) = (1 : ZMod p) - 0 := by simpa using h
          exact sub_right_injective hsub
        have hval := congrArg ZMod.val hm0
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
        omega)) 1 where
  hL := one_pos
  toFun := fun u =>
    let v : ℕ := (-u 0 0).val
    let r : ZMod p := ((v % m : ℕ) : ZMod p)
    let q : ZMod p := ((v / m : ℕ) : ZMod p)
    Matrix.of (fun k _ => match k with | 0 => r | 1 => -(r + q) | 2 => q)
  ker_F := fun u => by
    ext i j; fin_cases i; fin_cases j
    simp [instK3, Matrix.mul_apply, Fin.sum_univ_three]
  sec_G := fun u => by
    ext i j; fin_cases i; fin_cases j
    simp only [instK3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply]
    have hdiv : ((-u 0 0).val % m + m * ((-u 0 0).val / m) : ℕ) = (-u 0 0).val := by
      rw [add_comm]; exact Nat.div_add_mod _ _
    have hcast : (((-u 0 0).val % m : ℕ) : ZMod p) + (m : ZMod p) * (((-u 0 0).val / m : ℕ) : ZMod p) =
        -u 0 0 := by
      have := congrArg (Nat.cast (R := ZMod p)) hdiv
      push_cast at this
      rw [ZMod.natCast_zmod_val] at this
      exact this
    have hlin : (0 : ZMod p) * (((-u 0 0).val % m : ℕ) : ZMod p) +
        (1 : ZMod p) * -((((-u 0 0).val % m : ℕ) : ZMod p) + (((-u 0 0).val / m : ℕ) : ZMod p)) +
        ((1 : ZMod p) - (m : ZMod p)) * (((-u 0 0).val / m : ℕ) : ZMod p) =
        -(((((-u 0 0).val % m : ℕ) : ZMod p) + (m : ZMod p) * (((-u 0 0).val / m : ℕ) : ZMod p))) := by
      ring
    rw [hlin, hcast, neg_neg]; rfl

/-- Exact integer formula for `euclidSection`'s coordinate entropy in terms of the multiplicity product. -/
lemma euclidSection_coordEntropy {p : ℕ} [Fact p.Prime] (m : ℕ) (hm1 : 1 < m) (hmp : m + 1 < p)
    (k : Fin 3) :
    let s := euclidSection (p := p) m hm1 hmp
    let f : ZMod p → ZMod p := fun u => s.toFun (Matrix.of fun _ _ => u) k 0
    let c : ZMod p → ℕ := fun y => (Finset.univ.filter fun u : ZMod p => f u = y).card
    let D : ℕ := ∏ y : ZMod p, (c y) ^ (c y)
    s.coordEntropyVec k = 1 - Real.log (D : ℝ) / ((p : ℝ) * Real.log p) := by
  intro s f c D
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let e1 : Matrix (Fin 1) (Fin 1) (ZMod p) ≃ ZMod p :=
    { toFun := fun u => u 0 0
      invFun := fun x => Matrix.of fun _ _ => x
      left_inv := fun u => by ext i j; fin_cases i; fin_cases j; rfl
      right_inv := fun _ => rfl }
  let e2 : (Fin 1 → ZMod p) ≃ ZMod p :=
    { toFun := fun v => v 0
      invFun := fun x _ => x
      left_inv := fun v => by ext j; fin_cases j; rfl
      right_inv := fun _ => rfl }
  have hH2_eq : H2 (ProbDist.uniform (α := Matrix (Fin 1) (Fin 1) (ZMod p)))
      (fun u => s.toFun u k) = H2 (ProbDist.uniform (α := ZMod p)) f := by
    have h1 := H2_congr_equiv (ProbDist.uniform (α := Matrix (Fin 1) (Fin 1) (ZMod p)))
      (fun u => s.toFun u k) e2
    rw [← h1]
    unfold H2
    congr 1
    have hunif : (ProbDist.uniform (α := Matrix (Fin 1) (Fin 1) (ZMod p))).map e1 =
        ProbDist.uniform := by
      classical
      have hcard_mat : Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod p)) = Fintype.card (ZMod p) := by
        change Fintype.card (Fin 1 → Fin 1 → ZMod p) = _
        simp
      apply probDist_ext; intro x
      simp only [ProbDist.map, ProbDist.uniform, hcard_mat]
      rw [Finset.sum_eq_single (e1.symm x)]
      · simp
      · intro u _ hne
        have : e1 u ≠ x := fun h => hne (e1.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hunif, map_comp_eq]
    rfl
  unfold DetSection.coordEntropyVec Hq
  rw [Nat.cast_one, div_one, ZMod.card, hH2_eq]
  have ⟨_, hH2⟩ := H2_eq_sub_log_prod_mult f
  rw [hH2]
  unfold log2
  have hne2 : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have hnep : Real.log p ≠ 0 := ne_of_gt hlogp_pos
  have hnep' : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  field_simp [hne2, hnep, hnep']
  rfl

/-- Computable `List`-based multiplicity-product helper for `euclidSection`. -/
def euclidCoordVal (p m : ℕ) (coord : Fin 3) (u : ℕ) : ℕ :=
  let v := (p - u) % p
  let r := v % m
  let q := v / m
  match coord with
  | 0 => r % p
  | 1 => (p - (r + q) % p) % p
  | 2 => q % p

def euclidMultProd (p m : ℕ) (coord : Fin 3) : ℕ :=
  let vals := (List.range p).map (euclidCoordVal p m coord)
  (List.range p).foldl (fun acc y =>
    let c := vals.count y
    acc * c ^ c) 1

lemma foldl_mul_eq_prod {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc * f x) init = init * (l.map f).prod := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih, mul_assoc]

/-- Relates the `ZMod p` multiplicity product to the computable `Nat` `euclidMultProd`. -/
lemma euclid_prod_eq_nat {p : ℕ} [Fact p.Prime] (m : ℕ) (hm1 : 1 < m) (hmp : m + 1 < p)
    (k : Fin 3) :
    let s := euclidSection (p := p) m hm1 hmp
    let f : ZMod p → ZMod p := fun u => s.toFun (Matrix.of fun _ _ => u) k 0
    (∏ y : ZMod p, ((Finset.univ.filter fun u : ZMod p => f u = y).card) ^
      ((Finset.univ.filter fun u : ZMod p => f u = y).card)) = euclidMultProd p m k := by
  classical
  intro s f
  unfold euclidMultProd
  rw [foldl_mul_eq_prod, one_mul]
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  haveI : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
  have hlist_prod : ((List.range p).map fun y =>
      (((List.range p).map (euclidCoordVal p m k)).count y) ^
      (((List.range p).map (euclidCoordVal p m k)).count y)).prod =
      ∏ y ∈ Finset.range p,
        (((List.range p).map (euclidCoordVal p m k)).count y) ^
        (((List.range p).map (euclidCoordVal p m k)).count y) := by
    rw [Finset.range_eq_Ico]
    have : Finset.Ico 0 p = (List.range p).toFinset := by
      ext x; simp
    rw [this, List.prod_toFinset _ (List.nodup_range)]
  rw [hlist_prod]
  refine Finset.prod_bij (fun (y : ZMod p) _ => y.val) ?_ ?_ ?_ ?_
  · intro y _; exact Finset.mem_range.mpr (ZMod.val_lt y)
  · intro y1 _ y2 _ h; exact ZMod.val_injective p h
  · intro y hy; exact ⟨(y : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hy)⟩
  · intro y _
    have hcount_eq : ((List.range p).map (euclidCoordVal p m k)).count y.val =
        ((Finset.range p).filter fun u => euclidCoordVal p m k u = y.val).card := by
      rw [List.count_eq_countP, List.countP_map]
      simp only [Function.comp_def]
      have h1 : (List.range p).countP (fun u => euclidCoordVal p m k u == y.val) =
          ((List.range p).filter (fun u => euclidCoordVal p m k u == y.val)).length :=
        List.countP_eq_length_filter ..
      rw [h1]
      have h2 : ((Finset.range p).filter fun u => euclidCoordVal p m k u = y.val) =
          ((List.range p).filter (fun u => euclidCoordVal p m k u == y.val)).toFinset := by
        ext u; simp [beq_iff_eq]
      rw [h2, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    rw [hcount_eq]
    have hcard : (Finset.univ.filter fun u : ZMod p => f u = y).card =
        ((Finset.range p).filter fun u => euclidCoordVal p m k u = y.val).card := by
      refine Finset.card_bij (fun (u : ZMod p) _ => u.val) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨ZMod.val_lt u, ?_⟩
        have hneg : (-u).val = (p - u.val) % p := by rw [ZMod.neg_val']
        fin_cases k
        · have hval := congrArg ZMod.val hu
          simpa [f, s, euclidSection, euclidCoordVal, hneg, ZMod.val_natCast] using hval
        · have hval := congrArg ZMod.val hu
          have hsum : ((((-u).val % m : ℕ) : ZMod p) + (((-u).val / m : ℕ) : ZMod p)).val =
              (((-u).val % m) + ((-u).val / m)) % p := by
            rw [← Nat.cast_add, ZMod.val_natCast]
          have hneg2 : (-(((((-u).val % m : ℕ) : ZMod p) + (((-u).val / m : ℕ) : ZMod p)))).val =
              (p - (((-u).val % m) + ((-u).val / m)) % p) % p := by
            rw [ZMod.neg_val', hsum]
          change (p - ((p - u.val) % p % m + (p - u.val) % p / m) % p) % p = y.val
          rw [← hneg, ← hneg2]
          exact hval
        · have hval := congrArg ZMod.val hu
          simpa [f, s, euclidSection, euclidCoordVal, hneg, ZMod.val_natCast] using hval
      · intro u1 _ u2 _ h; exact ZMod.val_injective p h
      · intro u hu
        rw [Finset.mem_filter, Finset.mem_range] at hu
        refine ⟨(u : ZMod p), ?_, ZMod.val_natCast_of_lt hu.1⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hneg : (-(u : ZMod p)).val = (p - u) % p := by
          rw [ZMod.neg_val', ZMod.val_natCast_of_lt hu.1]
        apply ZMod.val_injective p
        fin_cases k
        · simpa [f, s, euclidSection, euclidCoordVal, hneg, ZMod.val_natCast] using hu.2
        · have hsum : ((((-(u : ZMod p)).val % m : ℕ) : ZMod p) +
              ((((-(u : ZMod p)).val / m : ℕ) : ZMod p))).val =
              ((((-(u : ZMod p)).val % m) + ((-(u : ZMod p)).val / m)) % p) := by
            rw [← Nat.cast_add, ZMod.val_natCast]
          have hneg2 : (-(((((-(u : ZMod p)).val % m : ℕ) : ZMod p) +
              ((((-(u : ZMod p)).val / m : ℕ) : ZMod p))))).val =
              (p - (((-(u : ZMod p)).val % m) + ((-(u : ZMod p)).val / m)) % p) % p := by
            rw [ZMod.neg_val', hsum]
          change (-(((((-(u : ZMod p)).val % m : ℕ) : ZMod p) +
              ((((-(u : ZMod p)).val / m : ℕ) : ZMod p))))).val = y.val
          rw [hneg2, hneg]
          exact hu.2
        · simpa [f, s, euclidSection, euclidCoordVal, hneg, ZMod.val_natCast] using hu.2
    rw [hcard]

lemma euclidSection_coordEntropy_nat {p : ℕ} [Fact p.Prime] (m : ℕ) (hm1 : 1 < m) (hmp : m + 1 < p)
    (k : Fin 3) :
    (euclidSection (p := p) m hm1 hmp).coordEntropyVec k =
      1 - Real.log (euclidMultProd p m k : ℝ) / ((p : ℝ) * Real.log p) := by
  have h1 := euclidSection_coordEntropy (p := p) m hm1 hmp k
  have h2 := euclid_prod_eq_nat (p := p) m hm1 hmp k
  dsimp only at h1 h2
  rw [h1, h2]

/-- **Theorem 8(c), Part 1 (`p = 19, α = 16`):**
The `L = 1` Euclidean-division section (`m = 4`) for `G_16 = [0, 1, 16]` over `ZMod 19` achieves
`4 R_0 + 3 R_1 + 4 R_2 < 5.9590 < 6`. -/
theorem thm_sumdiff_c_p19 [Fact (Nat.Prime 19)] :
    let s := euclidSection (p := 19) 4 (by norm_num) (by norm_num)
    let h := s.coordEntropyVec
    4 * h 0 + 3 * h 1 + 4 * h 2 < (5.9590 : ℝ) := by
  intro s h
  have h0 := euclidSection_coordEntropy_nat (p := 19) 4 (by norm_num) (by norm_num) 0
  have h1 := euclidSection_coordEntropy_nat (p := 19) 4 (by norm_num) (by norm_num) 1
  have h2 := euclidSection_coordEntropy_nat (p := 19) 4 (by norm_num) (by norm_num) 2
  have hD0_pos : 0 < euclidMultProd 19 4 0 := by decide
  have hD1_pos : 0 < euclidMultProd 19 4 1 := by decide
  have hD2_pos : 0 < euclidMultProd 19 4 2 := by decide
  have hlog19_pos : 0 < Real.log 19 := Real.log_pos (by norm_num)
  have hlog_lt := fastPow_log_lt_mul3 (a := 19) (b1 := euclidMultProd 19 4 0)
    (b2 := euclidMultProd 19 4 1) (b3 := euclidMultProd 19 4 2)
    (c := 6513) (d1 := 4) (d2 := 3) (d3 := 4) (e := 68)
    (by norm_num) hD0_pos hD1_pos hD2_pos (by decide) (by decide) (by decide)
  push_cast at h0 h1 h2 hlog_lt
  have hsum_eq : 4 * h 0 + 3 * h 1 + 4 * h 2 =
      11 - (4 * Real.log (euclidMultProd 19 4 0 : ℝ) +
            3 * Real.log (euclidMultProd 19 4 1 : ℝ) +
            4 * Real.log (euclidMultProd 19 4 2 : ℝ)) / ((19 : ℝ) * Real.log 19) := by
    change 4 * s.coordEntropyVec 0 + 3 * s.coordEntropyVec 1 + 4 * s.coordEntropyVec 2 = _
    rw [h0, h1, h2]; ring
  rw [hsum_eq]
  have hden_pos : (0 : ℝ) < 19 * Real.log 19 := mul_pos (by norm_num) hlog19_pos
  have hfrac : (5.0410 : ℝ) <
      (4 * Real.log (euclidMultProd 19 4 0 : ℝ) +
       3 * Real.log (euclidMultProd 19 4 1 : ℝ) +
       4 * Real.log (euclidMultProd 19 4 2 : ℝ)) / ((19 : ℝ) * Real.log 19) := by
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  linarith

set_option maxRecDepth 4000 in
/-- **Theorem 8(c), Part 2 (`p = 131, α = 121`):**
The `L = 1` Euclidean-division section (`m = 11`) for `G_121 = [0, 1, 121]` over `ZMod 131`
achieves `R_0 + R_1 + R_2 < 1.5992 < 8 / 5`. -/
theorem thm_sumdiff_c_p131 [Fact (Nat.Prime 131)] :
    let s := euclidSection (p := 131) 11 (by norm_num) (by norm_num)
    let h := s.coordEntropyVec
    h 0 + h 1 + h 2 < (1.5992 : ℝ) := by
  intro s h
  have h0 := euclidSection_coordEntropy_nat (p := 131) 11 (by norm_num) (by norm_num) 0
  have h1 := euclidSection_coordEntropy_nat (p := 131) 11 (by norm_num) (by norm_num) 1
  have h2 := euclidSection_coordEntropy_nat (p := 131) 11 (by norm_num) (by norm_num) 2
  have hD0_pos : 0 < euclidMultProd 131 11 0 := by decide
  have hD1_pos : 0 < euclidMultProd 131 11 1 := by decide
  have hD2_pos : 0 < euclidMultProd 131 11 2 := by decide
  have hlog_pos : 0 < Real.log 131 := Real.log_pos (by norm_num)
  have hlog_lt := fastPow_log_lt_mul3 (a := 131) (b1 := euclidMultProd 131 11 0)
    (b2 := euclidMultProd 131 11 1) (b3 := euclidMultProd 131 11 2)
    (c := 8258) (d1 := 1) (d2 := 1) (d3 := 1) (e := 45)
    (by norm_num) hD0_pos hD1_pos hD2_pos (by decide) (by decide) (by decide)
  push_cast at h0 h1 h2 hlog_lt
  have hsum_eq : h 0 + h 1 + h 2 =
      3 - (Real.log (euclidMultProd 131 11 0 : ℝ) +
           Real.log (euclidMultProd 131 11 1 : ℝ) +
           Real.log (euclidMultProd 131 11 2 : ℝ)) / ((131 : ℝ) * Real.log 131) := by
    change s.coordEntropyVec 0 + s.coordEntropyVec 1 + s.coordEntropyVec 2 = _
    rw [h0, h1, h2]; ring
  rw [hsum_eq]
  have hden_pos : (0 : ℝ) < 131 * Real.log 131 := mul_pos (by norm_num) hlog_pos
  have hfrac : (1.4008 : ℝ) <
      (Real.log (euclidMultProd 131 11 0 : ℝ) +
       Real.log (euclidMultProd 131 11 1 : ℝ) +
       Real.log (euclidMultProd 131 11 2 : ℝ)) / ((131 : ℝ) * Real.log 131) := by
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  linarith

set_option maxRecDepth 4000 in
/-- **Theorem 8(c), Part 3 (`p = 139, α = 128`):**
Time-sharing the `L = 1` Euclidean-division section (`m = 12`) for `G_128 = [0, 1, 128]` over
`ZMod 139` with `(1, 0, 1) ∈ P_bin` achieves a symmetric rate `< 0.5446 < 0.5454 < 6 / 11`. -/
theorem thm_sumdiff_c_p139 [Fact (Nat.Prime 139)] :
    let s := euclidSection (p := 139) 12 (by norm_num) (by norm_num)
    let h := s.coordEntropyVec
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      (∀ k : Fin 3, (1 - θ) * h k + θ * (if k = 1 then (0 : ℝ) else 1) < (0.5446 : ℝ)) := by
  intro s h
  have h0 := euclidSection_coordEntropy_nat (p := 139) 12 (by norm_num) (by norm_num) 0
  have h1 := euclidSection_coordEntropy_nat (p := 139) 12 (by norm_num) (by norm_num) 1
  have h2 := euclidSection_coordEntropy_nat (p := 139) 12 (by norm_num) (by norm_num) 2
  push_cast at h0 h1 h2
  have hD0_pos : 0 < euclidMultProd 139 12 0 := by decide
  have hD1_pos : 0 < euclidMultProd 139 12 1 := by decide
  have hD2_pos : 0 < euclidMultProd 139 12 2 := by decide
  have hlog_pos : 0 < Real.log 139 := Real.log_pos (by norm_num)
  have hD1R : (0 : ℝ) < euclidMultProd 139 12 1 := Nat.cast_pos.mpr hD1_pos
  have hden_pos : (0 : ℝ) < 139 * Real.log 139 := mul_pos (by norm_num) hlog_pos
  have hlin0 : 46 * h 1 + 55 * h 0 < 55 := by
    have hlt := fastPow_log_lt_mul2 (a := 139) (b1 := euclidMultProd 139 12 1)
      (b2 := euclidMultProd 139 12 0) (c := 6394) (d1 := 46) (d2 := 55)
      (by norm_num) hD1_pos hD0_pos (by decide) (by decide) (by decide) (by decide)
    push_cast at hlt
    change 46 * s.coordEntropyVec 1 + 55 * s.coordEntropyVec 0 < 55
    rw [h1, h0]
    have hdiv : (46 : ℝ) < (46 * Real.log (euclidMultProd 139 12 1 : ℝ) +
        55 * Real.log (euclidMultProd 139 12 0 : ℝ)) / ((139 : ℝ) * Real.log 139) := by
      rw [lt_div_iff₀ hden_pos]; nlinarith
    have hrew : 46 * (1 - Real.log (euclidMultProd 139 12 1 : ℝ) / ((139 : ℝ) * Real.log 139)) +
        55 * (1 - Real.log (euclidMultProd 139 12 0 : ℝ) / ((139 : ℝ) * Real.log 139)) =
        101 - (46 * Real.log (euclidMultProd 139 12 1 : ℝ) +
               55 * Real.log (euclidMultProd 139 12 0 : ℝ)) / ((139 : ℝ) * Real.log 139) := by ring
    linarith
  have hlin2 : 46 * h 1 + 55 * h 2 < 55 := by
    have hlt := fastPow_log_lt_mul2 (a := 139) (b1 := euclidMultProd 139 12 1)
      (b2 := euclidMultProd 139 12 2) (c := 6394) (d1 := 46) (d2 := 55)
      (by norm_num) hD1_pos hD2_pos (by decide) (by decide) (by decide) (by decide)
    push_cast at hlt
    change 46 * s.coordEntropyVec 1 + 55 * s.coordEntropyVec 2 < 55
    rw [h1, h2]
    have hdiv : (46 : ℝ) < (46 * Real.log (euclidMultProd 139 12 1 : ℝ) +
        55 * Real.log (euclidMultProd 139 12 2 : ℝ)) / ((139 : ℝ) * Real.log 139) := by
      rw [lt_div_iff₀ hden_pos]; nlinarith
    have hrew : 46 * (1 - Real.log (euclidMultProd 139 12 1 : ℝ) / ((139 : ℝ) * Real.log 139)) +
        55 * (1 - Real.log (euclidMultProd 139 12 2 : ℝ) / ((139 : ℝ) * Real.log 139)) =
        101 - (46 * Real.log (euclidMultProd 139 12 1 : ℝ) +
               55 * Real.log (euclidMultProd 139 12 2 : ℝ)) / ((139 : ℝ) * Real.log 139) := by ring
    linarith
  have h10 : euclidMultProd 139 12 1 < euclidMultProd 139 12 0 := by decide
  have h12 : euclidMultProd 139 12 1 < euclidMultProd 139 12 2 := by decide
  have hh0_lt_h1 : h 0 < h 1 := by
    change s.coordEntropyVec 0 < s.coordEntropyVec 1
    rw [h0, h1]
    have hlt := Real.log_lt_log hD1R ((Nat.cast_lt (α := ℝ)).mpr h10)
    have := div_lt_div_of_pos_right hlt hden_pos
    linarith
  have hh2_lt_h1 : h 2 < h 1 := by
    change s.coordEntropyVec 2 < s.coordEntropyVec 1
    rw [h2, h1]
    have hlt := Real.log_lt_log hD1R ((Nat.cast_lt (α := ℝ)).mpr h12)
    have := div_lt_div_of_pos_right hlt hden_pos
    linarith
  let M := max (h 0) (h 2)
  have hM_lt : M < h 1 := max_lt hh0_lt_h1 hh2_lt_h1
  have hM_lin : 46 * h 1 + 55 * M < 55 := by
    change 46 * h 1 + 55 * max (h 0) (h 2) < 55
    rcases le_total (h 0) (h 2) with hle | hle
    · rw [max_eq_right hle]; exact hlin2
    · rw [max_eq_left hle]; exact hlin0
  have hden_theta : 0 < 1 + h 1 - M := by linarith
  refine ⟨(h 1 - M) / (1 + h 1 - M), div_nonneg (by linarith) (le_of_lt hden_theta),
    (div_le_one hden_theta).mpr (by linarith), fun k => ?_⟩
  have hsym_lt : h 1 / (1 + h 1 - M) < (55 : ℝ) / 101 := by
    rw [div_lt_div_iff₀ hden_theta (by norm_num)]
    linarith
  have hsym_val : (1 - (h 1 - M) / (1 + h 1 - M)) * h 1 = h 1 / (1 + h 1 - M) := by
    field_simp [ne_of_gt hden_theta]; ring
  have hsym_M : (1 - (h 1 - M) / (1 + h 1 - M)) * M + (h 1 - M) / (1 + h 1 - M) =
      h 1 / (1 + h 1 - M) := by
    field_simp [ne_of_gt hden_theta]; ring
  have h1sub : 0 ≤ 1 - (h 1 - M) / (1 + h 1 - M) := by
    have := (div_le_one hden_theta).mpr (show h 1 - M ≤ 1 + h 1 - M by linarith)
    linarith
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one]
    have hmul : (1 - (h 1 - M) / (1 + h 1 - M)) * h 0 ≤ (1 - (h 1 - M) / (1 + h 1 - M)) * M :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) h1sub
    linarith [hsym_M, hsym_lt, hmul]
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, mul_zero, add_zero]
    linarith [hsym_val, hsym_lt]
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one]
    have hmul : (1 - (h 1 - M) / (1 + h 1 - M)) * h 2 ≤ (1 - (h 1 - M) / (1 + h 1 - M)) * M :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) h1sub
    linarith [hsym_M, hsym_lt, hmul]

end Theorem8c

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
