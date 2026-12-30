import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.GeneralDefs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact

/-!
# Exact Feasibility Boundary and Variational Envelope (Proposition 1)

Formalizes Proposition 1 of the manuscript for every integer `k ≥ 2` and `α ∈ (0, 1)`:
1. `ℱ(k, α)` is nonempty iff `F = k(1 - α) ≥ h(k)`, with equality `L(P_diag) = h(k)` attained
   by the uniform diagonal distribution `P_diag = diag(u_k)`.
2. Whenever `F ≥ h(k)`, the minimum `R(k, α)` is attained by some `P* ∈ ℱ(k, α)`, and
   `4 α² / k² ≤ R(k, α) ≤ 1 / k - 1 / k² < 1 / k`.
-/

namespace InfoTheory.PaperProofs.LdpIndependenceInteractivity

open scoped BigOperators
open InfoTheory

/-! ### Step 1: Data-Processing Reduction to Diagonal Distributions -/

/-- Data-processing reduction: `L(P) ≥ L(diag(P.fst))` for every joint law `P` on `Fin k × Fin k`. -/
theorem scaledOverlap_ge_diag {k : ℕ} (hk : 0 < k) (P : ProbDist (Fin k × Fin k)) :
    scaledOverlap (diagDist P.fst) ≤ scaledOverlap P := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [scaledOverlap_eq_k_mul_sSup hk, scaledOverlap_eq_k_mul_sSup hk]
  refine mul_le_mul_of_nonneg_left ?_ hkpos.le
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hne : { r : ℝ | ∃ a b : ProbDist (Fin k), r = prodOverlap (diagDist P.fst) a b }.Nonempty :=
    ⟨_, ProbDist.uniform, ProbDist.uniform, rfl⟩
  have hbdd : BddAbove { r : ℝ | ∃ a b : ProbDist (Fin k), r = prodOverlap P a b } := by
    refine ⟨1, ?_⟩; rintro _ ⟨a, b, rfl⟩; exact prodOverlap_le_one P a b
  refine csSup_le hne ?_
  rintro _ ⟨a, b, rfl⟩
  -- Define stochastic kernel K(j | i) = P_{ij} / p_i if p_i > 0, else 1/k
  let K : Fin k → Fin k → ℝ := fun i j =>
    if 0 < P.fst.pmf i then P.pmf (i, j) / P.fst.pmf i else 1 / (k : ℝ)
  have hK_nn : ∀ i j, 0 ≤ K i j := by
    intro i j; dsimp [K]; split_ifs with h
    · exact div_nonneg (P.nonneg _) h.le
    · positivity
  have hK_sum : ∀ i, ∑ j : Fin k, K i j = 1 := by
    intro i; dsimp [K]; split_ifs with h
    · rw [← Finset.sum_div]; exact div_self h.ne'
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hkpos.ne']
  have hP_eq : ∀ i j, P.pmf (i, j) = P.fst.pmf i * K i j := by
    intro i j; dsimp [K]; split_ifs with h
    · field_simp [h.ne']
    · have hp0 : P.fst.pmf i = 0 := le_antisymm (not_lt.mp h) (P.fst.nonneg i)
      have hP0 : P.pmf (i, j) = 0 := by
        have hle : P.pmf (i, j) ≤ ∑ j' : Fin k, P.pmf (i, j') :=
          Finset.single_le_sum (fun j' _ => P.nonneg (i, j')) (Finset.mem_univ j)
        exact le_antisymm (hle.trans (le_of_eq hp0)) (P.nonneg (i, j))
      simp [hp0, hP0]
  -- Pushforward b' = K b
  let b' : ProbDist (Fin k) :=
    { pmf := fun j => ∑ i : Fin k, b.pmf i * K i j
      nonneg := fun j => Finset.sum_nonneg fun i _ => mul_nonneg (b.nonneg i) (hK_nn i j)
      sum_one := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hK_sum, mul_one]
        exact b.sum_one }
  have hov_le : prodOverlap (diagDist P.fst) a b ≤ prodOverlap P a b' := by
    unfold prodOverlap
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiag : ∑ j : Fin k, min ((diagDist P.fst).pmf (i, j)) ((a.prod b).pmf (i, j)) =
        min (P.fst.pmf i) (a.pmf i * b.pmf i) := by
      rw [Finset.sum_eq_single i]
      · simp [diagDist, ProbDist.prod]
      · intro j _ hne
        simp [diagDist, hne.symm, min_eq_left ((a.prod b).nonneg _)]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hdiag]
    calc min (P.fst.pmf i) (a.pmf i * b.pmf i)
        = (∑ j : Fin k, K i j) * min (P.fst.pmf i) (a.pmf i * b.pmf i) := by
          rw [hK_sum, one_mul]
      _ = ∑ j : Fin k, K i j * min (P.fst.pmf i) (a.pmf i * b.pmf i) := Finset.sum_mul ..
      _ = ∑ j : Fin k, min (P.fst.pmf i * K i j) (a.pmf i * (b.pmf i * K i j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_min_of_nonneg _ _ (hK_nn i j)]; congr 1 <;> ring
      _ ≤ ∑ j : Fin k, min (P.pmf (i, j)) ((a.prod b').pmf (i, j)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← hP_eq i j]
          refine min_le_min_left _ ?_
          simp only [ProbDist.prod, b']
          refine mul_le_mul_of_nonneg_left ?_ (a.nonneg i)
          exact Finset.single_le_sum (fun i' _ => mul_nonneg (b.nonneg i') (hK_nn i' j))
            (Finset.mem_univ i)
  exact hov_le.trans (le_csSup hbdd ⟨a, b', rfl⟩)

/-! ### Step 2: Cap Formulation `Φ(p)` and Greedy Majorization -/

/-- Cap variational functional `Φ(p) = sup { ∑ t_i² : 0 ≤ t_i ≤ √p_i, ∑ t_i ≤ 1 }`. -/
noncomputable def capPhi {k : ℕ} (p : ProbDist (Fin k)) : ℝ :=
  sSup { r : ℝ | ∃ t : Fin k → ℝ,
    (∀ i, 0 ≤ t i ∧ t i ≤ Real.sqrt (p.pmf i)) ∧ (∑ i : Fin k, t i ≤ 1) ∧ r = ∑ i, (t i) ^ 2 }

lemma capPhi_bddAbove {k : ℕ} (p : ProbDist (Fin k)) :
    BddAbove { r : ℝ | ∃ t : Fin k → ℝ,
      (∀ i, 0 ≤ t i ∧ t i ≤ Real.sqrt (p.pmf i)) ∧ (∑ i : Fin k, t i ≤ 1) ∧
        r = ∑ i, (t i) ^ 2 } := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, ht, _, rfl⟩
  calc ∑ i : Fin k, (t i) ^ 2
      ≤ ∑ i : Fin k, (Real.sqrt (p.pmf i)) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (ht i).1 (ht i).2 2
    _ = ∑ i : Fin k, p.pmf i := Finset.sum_congr rfl fun i _ => Real.sq_sqrt (p.nonneg i)
    _ = 1 := p.sum_one

/-- Exact cap formulation: `L(diag(p)) = k * Φ(p)`. -/
theorem scaledOverlap_diag_eq_k_mul_capPhi {k : ℕ} (hk : 0 < k) (p : ProbDist (Fin k)) :
    scaledOverlap (diagDist p) = (k : ℝ) * capPhi p := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [scaledOverlap_eq_k_mul_sSup hk]
  congr 1
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hne_ov : { r : ℝ | ∃ a b : ProbDist (Fin k), r = prodOverlap (diagDist p) a b }.Nonempty :=
    ⟨_, ProbDist.uniform, ProbDist.uniform, rfl⟩
  have hbdd_ov : BddAbove { r : ℝ | ∃ a b : ProbDist (Fin k), r = prodOverlap (diagDist p) a b } := by
    refine ⟨1, ?_⟩; rintro _ ⟨a, b, rfl⟩; exact prodOverlap_le_one _ a b
  have hne_cap : { r : ℝ | ∃ t : Fin k → ℝ,
      (∀ i, 0 ≤ t i ∧ t i ≤ Real.sqrt (p.pmf i)) ∧ (∑ i : Fin k, t i ≤ 1) ∧
        r = ∑ i, (t i) ^ 2 }.Nonempty :=
    ⟨0, fun _ => 0, fun i => ⟨le_rfl, Real.sqrt_nonneg _⟩, by simp, by simp⟩
  have hdiag_ov (a b : ProbDist (Fin k)) :
      prodOverlap (diagDist p) a b = ∑ i : Fin k, min (p.pmf i) (a.pmf i * b.pmf i) := by
    unfold prodOverlap
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [diagDist, ProbDist.prod]
    · intro j _ hne; simp [diagDist, hne.symm, min_eq_left ((a.prod b).nonneg _)]
    · intro h; exact absurd (Finset.mem_univ i) h
  apply le_antisymm
  · refine csSup_le hne_ov ?_
    rintro _ ⟨a, b, rfl⟩
    rw [hdiag_ov]
    let t : Fin k → ℝ := fun i => min (Real.sqrt (p.pmf i)) (Real.sqrt (a.pmf i * b.pmf i))
    have ht_bd : ∀ i, 0 ≤ t i ∧ t i ≤ Real.sqrt (p.pmf i) := fun i =>
      ⟨le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), min_le_left _ _⟩
    have ht_sq : ∀ i, (t i) ^ 2 = min (p.pmf i) (a.pmf i * b.pmf i) := by
      intro i
      rcases le_total (Real.sqrt (p.pmf i)) (Real.sqrt (a.pmf i * b.pmf i)) with h | h
      · have hsq : p.pmf i ≤ a.pmf i * b.pmf i := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
          rwa [Real.sq_sqrt (p.nonneg i), Real.sq_sqrt (mul_nonneg (a.nonneg i) (b.nonneg i))] at this
        simp [t, min_eq_left h, min_eq_left hsq, Real.sq_sqrt (p.nonneg i)]
      · have hsq : a.pmf i * b.pmf i ≤ p.pmf i := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
          rwa [Real.sq_sqrt (p.nonneg i), Real.sq_sqrt (mul_nonneg (a.nonneg i) (b.nonneg i))] at this
        simp [t, min_eq_right h, min_eq_right hsq,
          Real.sq_sqrt (mul_nonneg (a.nonneg i) (b.nonneg i))]
    have ht_sum : ∑ i : Fin k, t i ≤ 1 := by
      have h1 : ∑ i : Fin k, t i ≤ ∑ i : Fin k, Real.sqrt (a.pmf i) * Real.sqrt (b.pmf i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc t i ≤ Real.sqrt (a.pmf i * b.pmf i) := min_le_right _ _
          _ = Real.sqrt (a.pmf i) * Real.sqrt (b.pmf i) := Real.sqrt_mul (a.nonneg i) _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin k => Real.sqrt (a.pmf i)) (fun i : Fin k => Real.sqrt (b.pmf i))
      have ha_sq : ∑ i : Fin k, (Real.sqrt (a.pmf i)) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt (a.nonneg _)]; exact a.sum_one
      have hb_sq : ∑ i : Fin k, (Real.sqrt (b.pmf i)) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt (b.nonneg _)]; exact b.sum_one
      rw [ha_sq, hb_sq, mul_one] at hcs
      have hsum_nn : 0 ≤ ∑ i : Fin k, Real.sqrt (a.pmf i) * Real.sqrt (b.pmf i) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h2 : ∑ i : Fin k, Real.sqrt (a.pmf i) * Real.sqrt (b.pmf i) ≤ 1 := by
        nlinarith [sq_nonneg ((∑ i : Fin k, Real.sqrt (a.pmf i) * Real.sqrt (b.pmf i)) - 1)]
      exact h1.trans h2
    have hmem : (∑ i : Fin k, min (p.pmf i) (a.pmf i * b.pmf i)) ∈
        { r : ℝ | ∃ t : Fin k → ℝ,
          (∀ i, 0 ≤ t i ∧ t i ≤ Real.sqrt (p.pmf i)) ∧ (∑ i : Fin k, t i ≤ 1) ∧
            r = ∑ i, (t i) ^ 2 } :=
      ⟨t, ht_bd, ht_sum, by simp_rw [ht_sq]⟩
    exact le_csSup (capPhi_bddAbove p) hmem
  · refine csSup_le hne_cap ?_
    rintro _ ⟨t, ht, htsum, rfl⟩
    let i0 : Fin k := ⟨0, hk⟩
    let a : ProbDist (Fin k) :=
      { pmf := fun i => t i + if i = i0 then 1 - ∑ j : Fin k, t j else 0
        nonneg := fun i => by
          split_ifs
          · linarith [(ht i).1, htsum]
          · linarith [(ht i).1]
        sum_one := by
          rw [Finset.sum_add_distrib]
          simp }
    have hle : ∑ i : Fin k, (t i) ^ 2 ≤ prodOverlap (diagDist p) a a := by
      rw [hdiag_ov]
      refine Finset.sum_le_sum fun i _ => ?_
      have hti_le_a : t i ≤ a.pmf i := by
        dsimp [a]; split_ifs <;> linarith [htsum]
      have h1 : (t i) ^ 2 ≤ p.pmf i := by
        have := pow_le_pow_left₀ (ht i).1 (ht i).2 2
        rwa [Real.sq_sqrt (p.nonneg i)] at this
      have h2 : (t i) ^ 2 ≤ a.pmf i * a.pmf i := by
        rw [← sq]; exact pow_le_pow_left₀ (ht i).1 hti_le_a 2
      exact le_min h1 h2
    exact hle.trans (le_csSup hbdd_ov ⟨a, a, rfl⟩)

/-- Permutation invariance of `capPhi`. -/
lemma capPhi_perm {k : ℕ} (p : ProbDist (Fin k)) (σ : Equiv.Perm (Fin k)) :
    capPhi (p.map σ) = capPhi p := by
  have hpmf (i : Fin k) : (p.map σ).pmf i = p.pmf (σ.symm i) := by
    classical
    unfold ProbDist.map; dsimp only
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro a _ hne
      have : σ a ≠ i := fun h => hne (σ.symm_apply_eq.mpr h.symm).symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold capPhi
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, ht, hsum, rfl⟩
    refine ⟨fun i => t (σ i), fun i => ?_, ?_, ?_⟩
    · have := ht (σ i); rwa [hpmf, Equiv.symm_apply_apply] at this
    · rwa [Equiv.sum_comp σ t]
    · rw [Equiv.sum_comp σ (fun i => (t i) ^ 2)]
  · rintro ⟨t, ht, hsum, rfl⟩
    refine ⟨fun i => t (σ.symm i), fun i => ?_, ?_, ?_⟩
    · rw [hpmf]; exact ht (σ.symm i)
    · rwa [Equiv.sum_comp σ.symm t]
    · rw [Equiv.sum_comp σ.symm (fun i => (t i) ^ 2)]

/-- Abel summation identity on `Fin k` (indexed via `Finset.range k`). -/
private lemma abel_sum_nonneg {k : ℕ} (c d : ℕ → ℝ)
    (hc_nn : ∀ i < k, 0 ≤ c i)
    (hc_anti : ∀ i, i + 1 < k → c (i + 1) ≤ c i)
    (hpref : ∀ j ≤ k, 0 ≤ ∑ i ∈ Finset.range j, d i) :
    0 ≤ ∑ i ∈ Finset.range k, c i * d i := by
  induction k generalizing c d with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn
      simp only [zero_add, Finset.sum_range_one]
      have h1 := hpref 1 le_rfl
      simp only [Finset.sum_range_one] at h1
      exact mul_nonneg (hc_nn 0 (by omega)) h1
    · have hdecomp : ∑ i ∈ Finset.range (n + 1), c i * d i =
          c n * (∑ i ∈ Finset.range (n + 1), d i) +
            ∑ i ∈ Finset.range n, (c i - c n) * d i := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
        have hsub : ∑ i ∈ Finset.range n, (c i - c n) * d i =
            (∑ i ∈ Finset.range n, c i * d i) - c n * (∑ i ∈ Finset.range n, d i) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        linarith
      rw [hdecomp]
      have hterm1 : 0 ≤ c n * ∑ i ∈ Finset.range (n + 1), d i :=
        mul_nonneg (hc_nn n (by omega)) (hpref (n + 1) le_rfl)
      have hterm2 : 0 ≤ ∑ i ∈ Finset.range n, (c i - c n) * d i := by
        apply ih (fun i => c i - c n) d
        · intro i hi
          have hle : c n ≤ c i := by
            have hstep : ∀ m, i + m ≤ n → c (i + m) ≤ c i := by
              intro m; induction m with
              | zero => intro _; exact le_rfl
              | succ m ihm =>
                intro hm
                have h1 := hc_anti (i + m) (by omega)
                have h2 := ihm (by omega)
                rw [← Nat.add_assoc]
                exact h1.trans h2
            simpa [Nat.add_sub_cancel' hi.le] using hstep (n - i) (by omega)
          linarith
        · intro i hi; linarith [hc_anti i (by omega)]
        · intro j hj; exact hpref j (by omega)
      linarith

/-- Karamata's inequality for `x ↦ x²` on antitone nonnegative sequences:
    if `a, b : ℕ → ℝ` are nonnegative and antitone on `[0, k)` with
    `∑_{i < j} a i ≤ ∑_{i < j} b i` for all `j ≤ k`, then `∑_{i < k} (a i)² ≤ ∑_{i < k} (b i)²`. -/
private lemma karamata_sq {k : ℕ} (a b : ℕ → ℝ)
    (ha_nn : ∀ i < k, 0 ≤ a i) (hb_nn : ∀ i < k, 0 ≤ b i)
    (ha_anti : ∀ i, i + 1 < k → a (i + 1) ≤ a i)
    (hb_anti : ∀ i, i + 1 < k → b (i + 1) ≤ b i)
    (hmaj : ∀ j ≤ k, ∑ i ∈ Finset.range j, a i ≤ ∑ i ∈ Finset.range j, b i) :
    ∑ i ∈ Finset.range k, (a i) ^ 2 ≤ ∑ i ∈ Finset.range k, (b i) ^ 2 := by
  have hdiff : ∑ i ∈ Finset.range k, (b i) ^ 2 - ∑ i ∈ Finset.range k, (a i) ^ 2 =
      ∑ i ∈ Finset.range k, (b i + a i) * (b i - a i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hnn : 0 ≤ ∑ i ∈ Finset.range k, (b i + a i) * (b i - a i) := by
    apply abel_sum_nonneg (fun i => b i + a i) (fun i => b i - a i)
    · intro i hi; linarith [ha_nn i hi, hb_nn i hi]
    · intro i hi; linarith [ha_anti i hi, hb_anti i hi]
    · intro j hj
      rw [Finset.sum_sub_distrib]
      linarith [hmaj j hj]
  linarith

private lemma sum_fin_eq_sum_range {k : ℕ} (f : Fin k → ℝ) :
    ∑ i : Fin k, f i = ∑ i ∈ Finset.range k, if h : i < k then f ⟨i, h⟩ else 0 := by
  refine Finset.sum_nbij (fun i : Fin k => i.1) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_range.mpr i.2
  · intro i _ j _ h; exact Fin.ext h
  · intro n hn; exact ⟨⟨n, Finset.mem_range.mp hn⟩, Finset.mem_univ _, rfl⟩
  · intro i _; simp [i.2]

/-- Greedy formula for `capPhi` on an antitone distribution `p` with `p_0 < 1`:
    if `r < k` satisfies `∑_{i < r} √p_i ≤ 1 < ∑_{i < r+1} √p_i`, then
    `Φ(p) = ∑_{i < r} p_i + (1 - ∑_{i < r} √p_i)²`. -/
lemma capPhi_eq_greedy {k : ℕ} (p : ProbDist (Fin k))
    (hp_anti : Antitone p.pmf)
    (r : ℕ) (hr : r < k)
    (hlo : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r), Real.sqrt (p.pmf i) ≤ 1)
    (hhi : 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r + 1), Real.sqrt (p.pmf i)) :
    capPhi p =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r), p.pmf i) +
        (1 - ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r), Real.sqrt (p.pmf i)) ^ 2 := by
  let S_r : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.1 < r)
  let u : ℝ := 1 - ∑ i ∈ S_r, Real.sqrt (p.pmf i)
  have hu0 : 0 ≤ u := sub_nonneg.mpr hlo
  have hSr1 : Finset.univ.filter (fun i : Fin k => i.1 < r + 1) = insert ⟨r, hr⟩ S_r := by
    ext i; simp only [S_r, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  have hr_not_mem : (⟨r, hr⟩ : Fin k) ∉ S_r := by simp [S_r]
  have hu_le : u ≤ Real.sqrt (p.pmf ⟨r, hr⟩) := by
    rw [hSr1, Finset.sum_insert hr_not_mem] at hhi
    dsimp [u]; linarith
  -- Greedy vector t*
  let tStar : Fin k → ℝ := fun i =>
    if i.1 < r then Real.sqrt (p.pmf i) else if i.1 = r then u else 0
  have htStar_bd : ∀ i : Fin k, 0 ≤ tStar i ∧ tStar i ≤ Real.sqrt (p.pmf i) := by
    intro i; dsimp [tStar]; split_ifs with h1 h2
    · exact ⟨Real.sqrt_nonneg _, le_rfl⟩
    · have hi : i = ⟨r, hr⟩ := Fin.ext h2
      rw [hi]; exact ⟨hu0, hu_le⟩
    · exact ⟨le_rfl, Real.sqrt_nonneg _⟩
  have htStar_sum : ∑ i : Fin k, tStar i = 1 := by
    have hsplit : ∑ i : Fin k, tStar i =
        (∑ i ∈ S_r, Real.sqrt (p.pmf i)) + u := by
      have h1 : ∑ i : Fin k, tStar i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r + 1), tStar i) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < r + 1), tStar i :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ _ tStar).symm
      rw [h1, hSr1, Finset.sum_insert hr_not_mem]
      have h2 : ∑ i ∈ S_r, tStar i = ∑ i ∈ S_r, Real.sqrt (p.pmf i) :=
        Finset.sum_congr rfl fun i hi => by
          have : i.1 < r := (Finset.mem_filter.mp hi).2
          simp [tStar, this]
      have h3 : tStar ⟨r, hr⟩ = u := by simp [tStar]
      have h4 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < r + 1), tStar i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have : ¬ i.1 < r + 1 := (Finset.mem_filter.mp hi).2
          have h1' : ¬ i.1 < r := by omega
          have h2' : i.1 ≠ r := by omega
          simp [tStar, h1', h2']
      rw [h2, h3, h4, add_zero, add_comm]
    rw [hsplit]; dsimp [u]; ring
  have htStar_sq : ∑ i : Fin k, (tStar i) ^ 2 = (∑ i ∈ S_r, p.pmf i) + u ^ 2 := by
    have h1 : ∑ i : Fin k, (tStar i) ^ 2 =
        (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r + 1), (tStar i) ^ 2) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < r + 1), (tStar i) ^ 2 :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ (fun i => (tStar i) ^ 2)).symm
    rw [h1, hSr1, Finset.sum_insert hr_not_mem]
    have h2 : ∑ i ∈ S_r, (tStar i) ^ 2 = ∑ i ∈ S_r, p.pmf i :=
      Finset.sum_congr rfl fun i hi => by
        have : i.1 < r := (Finset.mem_filter.mp hi).2
        simp [tStar, this, Real.sq_sqrt (p.nonneg i)]
    have h3 : (tStar ⟨r, hr⟩) ^ 2 = u ^ 2 := by simp [tStar]
    have h4 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < r + 1), (tStar i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have : ¬ i.1 < r + 1 := (Finset.mem_filter.mp hi).2
        have h1' : ¬ i.1 < r := by omega
        have h2' : i.1 ≠ r := by omega
        simp [tStar, h1', h2']
    rw [h2, h3, h4, add_zero, add_comm]
  apply le_antisymm
  · have hne : { r' : ℝ | ∃ t : Fin k → ℝ,
        (∀ i, 0 ≤ t i ∧ t i ≤ Real.sqrt (p.pmf i)) ∧ (∑ i : Fin k, t i ≤ 1) ∧
          r' = ∑ i, (t i) ^ 2 }.Nonempty :=
      ⟨_, tStar, htStar_bd, htStar_sum.le, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨t, ht, htsum, rfl⟩
    rw [← htStar_sq]
    -- Sort t in decreasing order via a permutation σ : Equiv.Perm (Fin k)
    obtain ⟨σ, hσ_anti⟩ : ∃ σ : Equiv.Perm (Fin k), Antitone (t ∘ σ) := by
      -- Sort by tupleSort on (-t ·)
      let σ := Tuple.sort (fun i : Fin k => -(t i))
      refine ⟨σ, fun i j hij => ?_⟩
      have hmono := Tuple.monotone_sort (fun i : Fin k => -(t i)) hij
      simp only [Function.comp_apply, neg_le_neg_iff] at hmono ⊢
      exact hmono
    let a : ℕ → ℝ := fun i => if h : i < k then t (σ ⟨i, h⟩) else 0
    let b : ℕ → ℝ := fun i => if h : i < k then tStar ⟨i, h⟩ else 0
    have ha_sum_sq : ∑ i : Fin k, (t i) ^ 2 = ∑ i ∈ Finset.range k, (a i) ^ 2 := by
      rw [← Equiv.sum_comp σ (fun i => (t i) ^ 2), sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi => by simp [a, Finset.mem_range.mp hi]
    have hb_sum_sq : ∑ i : Fin k, (tStar i) ^ 2 = ∑ i ∈ Finset.range k, (b i) ^ 2 := by
      rw [sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi => by simp [b, Finset.mem_range.mp hi]
    rw [ha_sum_sq, hb_sum_sq]
    apply karamata_sq a b
    · intro i hi; simp [a, hi, (ht _).1]
    · intro i hi; simp [b, hi, (htStar_bd _).1]
    · intro i hi
      simp only [a, hi, Nat.lt_of_succ_lt hi, ↓reduceDIte]
      exact hσ_anti (show (⟨i, by omega⟩ : Fin k) ≤ ⟨i + 1, hi⟩ from Nat.le_succ i)
    · intro i hi
      simp only [b, hi, Nat.lt_of_succ_lt hi, ↓reduceDIte, tStar]
      by_cases h1 : i + 1 < r
      · have h2 : i < r := by omega
        simp only [h1, h2, ↓reduceIte]
        exact Real.sqrt_le_sqrt (hp_anti (show (⟨i, by omega⟩ : Fin k) ≤ ⟨i + 1, hi⟩ from Nat.le_succ i))
      · by_cases h2 : i + 1 = r
        · have h3 : i < r := by omega
          simp only [h1, h2, h3, ↓reduceIte, lt_irrefl]
          have hle : Real.sqrt (p.pmf ⟨r, hr⟩) ≤ Real.sqrt (p.pmf ⟨i, by omega⟩) :=
            Real.sqrt_le_sqrt (hp_anti (show (⟨i, by omega⟩ : Fin k) ≤ ⟨r, hr⟩ from h3.le))
          exact hu_le.trans hle
        · simp only [h1, h2, ↓reduceIte]
          split_ifs
          · exact Real.sqrt_nonneg _
          · exact hu0
          · exact le_rfl
    · intro j hj
      by_cases hjr : j ≤ r
      · -- For j ≤ r, ∑_{i < j} b i = ∑_{i < j} √p_i, and ∑_{i < j} a i ≤ ∑_{i < j} √p_i
        have hb_eq : ∑ i ∈ Finset.range j, b i =
            ∑ i ∈ Finset.range j, if h : i < k then Real.sqrt (p.pmf ⟨i, h⟩) else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hij : i < j := Finset.mem_range.mp hi
          have hik : i < k := by omega
          have hir : i < r := by omega
          simp [b, hik, tStar, hir]
        rw [hb_eq]
        -- Since t(σ(i)) ≤ √p(σ(i)) and √p is antitone, sum of any j entries of √p ≤ sum of first j entries
        have hstep1 : ∑ i ∈ Finset.range j, a i ≤
            ∑ i ∈ Finset.range j, if h : i < k then Real.sqrt (p.pmf (σ ⟨i, h⟩)) else 0 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : i < k := by have := Finset.mem_range.mp hi; omega
          simp [a, hik, (ht _).2]
        -- Map Finset.range j into Fin k via σ; its image T has card j
        let f_emb : Fin j ↪ Fin k := ⟨fun x => ⟨x.1, by omega⟩, fun x y h => Fin.ext (by simpa using h)⟩
        let T : Finset (Fin k) := (Finset.univ : Finset (Fin j)).map (f_emb.trans σ.toEmbedding)
        let P_j : Finset (Fin k) := (Finset.univ : Finset (Fin j)).map f_emb
        have hTcard : T.card = j := by simp [T]
        have hPjcard : P_j.card = j := by simp [P_j]
        have hsum_T : (∑ i ∈ Finset.range j, if h : i < k then Real.sqrt (p.pmf (σ ⟨i, h⟩)) else 0) =
            ∑ x ∈ T, Real.sqrt (p.pmf x) := by
          simp only [T, Finset.sum_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
          rw [sum_fin_eq_sum_range]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hij : i < j := Finset.mem_range.mp hi
          have hik : i < k := by omega
          simp only [hij, hik, ↓reduceDIte, f_emb]; rfl
        have hsum_Pj : (∑ i ∈ Finset.range j, if h : i < k then Real.sqrt (p.pmf ⟨i, h⟩) else 0) =
            ∑ x ∈ P_j, Real.sqrt (p.pmf x) := by
          simp only [P_j, Finset.sum_map]
          rw [sum_fin_eq_sum_range]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hij : i < j := Finset.mem_range.mp hi
          have hik : i < k := by omega
          simp only [hij, hik, ↓reduceDIte, f_emb]; rfl
        rw [hsum_T] at hstep1
        rw [hsum_Pj]
        -- Compare ∑_{x ∈ T} √p_x ≤ ∑_{x ∈ P_j} √p_x via splitting into (T \ P_j) and (P_j \ T)
        have hT_le_Pj : ∑ x ∈ T, Real.sqrt (p.pmf x) ≤ ∑ x ∈ P_j, Real.sqrt (p.pmf x) := by
          have h1 : ∑ x ∈ T, Real.sqrt (p.pmf x) =
              (∑ x ∈ T ∩ P_j, Real.sqrt (p.pmf x)) + ∑ x ∈ T \ P_j, Real.sqrt (p.pmf x) := by
            rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 =>
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
            congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          have h2 : ∑ x ∈ P_j, Real.sqrt (p.pmf x) =
              (∑ x ∈ P_j ∩ T, Real.sqrt (p.pmf x)) + ∑ x ∈ P_j \ T, Real.sqrt (p.pmf x) := by
            rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 =>
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
            congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          rw [h1, h2, Finset.inter_comm P_j T]
          have hcard_eq : (T \ P_j).card = (P_j \ T).card := by
            have c1 := Finset.card_sdiff_add_card_inter T P_j
            have c2 := Finset.card_sdiff_add_card_inter P_j T
            rw [Finset.inter_comm P_j T, hPjcard] at c2
            rw [hTcard] at c1
            omega
          by_cases hne_diff : (T \ P_j).Nonempty
          · have hjk : j < k := by omega
            have hbound_T : ∑ x ∈ T \ P_j, Real.sqrt (p.pmf x) ≤
                ((T \ P_j).card : ℝ) * Real.sqrt (p.pmf ⟨j, hjk⟩) := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              refine Finset.sum_le_sum fun x hx => ?_
              have hxnot : x ∉ P_j := (Finset.mem_sdiff.mp hx).2
              have hxj : j ≤ x.1 := by
                by_contra hlt
                push_neg at hlt
                exact hxnot (Finset.mem_map.mpr ⟨⟨x.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              exact Real.sqrt_le_sqrt (hp_anti hxj)
            have hbound_Pj : ((P_j \ T).card : ℝ) * Real.sqrt (p.pmf ⟨j, hjk⟩) ≤
                ∑ x ∈ P_j \ T, Real.sqrt (p.pmf x) := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              refine Finset.sum_le_sum fun x hx => ?_
              have hxmem : x ∈ P_j := (Finset.mem_sdiff.mp hx).1
              obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hxmem
              have hxj : x.1 ≤ j := by
                rw [← hy]; exact y.2.le
              exact Real.sqrt_le_sqrt (hp_anti hxj)
            rw [hcard_eq] at hbound_T
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty] at hne_diff
            have hempty2 : P_j \ T = ∅ := Finset.card_eq_zero.mp (by rw [← hcard_eq, hne_diff]; simp)
            simp [hne_diff, hempty2]
        exact hstep1.trans hT_le_Pj
      · -- For j > r, ∑_{i < j} b i = 1, and ∑_{i < j} a i ≤ ∑_{i < k} a i = ∑ t ≤ 1
        have hb_eq : ∑ i ∈ Finset.range j, b i = 1 := by
          have h1 : ∑ i ∈ Finset.range k, b i = 1 := by
            rw [← htStar_sum, sum_fin_eq_sum_range]
          have h2 : ∑ i ∈ Finset.range k, b i =
              (∑ i ∈ Finset.range j, b i) + ∑ i ∈ Finset.Ico j k, b i := by
            rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
              have := Finset.mem_range.mp hx1; have := (Finset.mem_Ico.mp hx2).1; omega)]
            congr 1; ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have h3 : ∑ i ∈ Finset.Ico j k, b i = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have hi1 := (Finset.mem_Ico.mp hi).1
              have hi2 := (Finset.mem_Ico.mp hi).2
              simp [b, hi2, tStar, show ¬ i < r by omega, show i ≠ r by omega]
          linarith
        rw [hb_eq]
        have ha_le : ∑ i ∈ Finset.range j, a i ≤ ∑ i ∈ Finset.range k, a i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
            (fun i hi _ => by simp [a, Finset.mem_range.mp hi, (ht _).1])
        have ha_tot : ∑ i ∈ Finset.range k, a i = ∑ i : Fin k, t i := by
          rw [← Equiv.sum_comp σ t, sum_fin_eq_sum_range]
        linarith
  · rw [← htStar_sq]
    exact le_csSup (capPhi_bddAbove p) ⟨tStar, htStar_bd, htStar_sum.le, rfl⟩

/-- Exact value at the uniform distribution: `L(P_diag) = h(k)`. -/
theorem scaledOverlap_uniformDiag (k : ℕ) (hk : 1 ≤ k) :
    scaledOverlap (uniformDiag k (by omega)) = hParam k := by
  have hkpos : 0 < k := by omega
  have : Nonempty (Fin k) := ⟨⟨0, hkpos⟩⟩
  rw [uniformDiag, scaledOverlap_diag_eq_k_mul_capPhi hkpos]
  let u := @ProbDist.uniform (Fin k) _ ⟨⟨0, hkpos⟩⟩
  by_cases hk1 : k = 1
  · subst hk1
    have h1 : capPhi u = 1 := by
      apply le_antisymm
      · refine csSup_le ⟨0, fun _ => 0, fun _ => ⟨le_rfl, Real.sqrt_nonneg _⟩, by simp, by simp⟩ ?_
        rintro _ ⟨t, ht, _, rfl⟩
        have h0 := (ht 0).2
        simp only [u, ProbDist.uniform, Fintype.card_fin, Nat.cast_one, div_one, Real.sqrt_one] at h0
        simp only [Fin.sum_univ_one]
        nlinarith [(ht 0).1]
      · refine le_csSup (capPhi_bddAbove u) ⟨fun _ => 1, fun i => ?_, by simp, by simp⟩
        simp [u, ProbDist.uniform]
    change (1 : ℝ) * capPhi u = hParam 1
    rw [h1, hParam]
    norm_num
  · have hk2 : 2 ≤ k := by omega
    let s := Real.sqrt k
    let m := ⌊s⌋₊
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hkpos)
    have hsk : s ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    have hm_lt_k : m < k := by
      have hm_le_s : (m : ℝ) ≤ s := Nat.floor_le hs_pos.le
      have hs_lt_k : s < (k : ℝ) := by
        have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        nlinarith [hsk]
      exact_mod_cast (hm_le_s.trans_lt hs_lt_k)
    have hsqrt_u : ∀ i : Fin k, Real.sqrt (u.pmf i) = 1 / s := by
      intro i
      simp only [u, ProbDist.uniform, Fintype.card_fin, one_div, Real.sqrt_inv]
      rfl
    have hcard_lt (r : ℕ) (hr : r ≤ k) :
        (Finset.univ.filter (fun i : Fin k => i.1 < r)).card = r := by
      let emb : Fin r ↪ Fin k :=
        ⟨fun x => ⟨x.1, by omega⟩, fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hbij : Finset.univ.filter (fun i : Fin k => i.1 < r) =
          (Finset.univ : Finset (Fin r)).map emb := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
        · rintro ⟨x, hx⟩; rw [← hx]; exact x.2
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hlo : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < m), Real.sqrt (u.pmf i) ≤ 1 := by
      simp_rw [hsqrt_u, Finset.sum_const, hcard_lt m hm_lt_k.le, nsmul_eq_mul]
      rw [mul_one_div, div_le_one hs_pos]
      exact Nat.floor_le hs_pos.le
    have hhi : 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < m + 1), Real.sqrt (u.pmf i) := by
      simp_rw [hsqrt_u, Finset.sum_const, hcard_lt (m + 1) hm_lt_k, nsmul_eq_mul]
      rw [mul_one_div, one_le_div hs_pos]
      exact (Nat.lt_floor_add_one s).le |> fun h => by push_cast; linarith
    have hanti : Antitone u.pmf := fun _ _ _ => le_rfl
    rw [capPhi_eq_greedy u hanti m hm_lt_k hlo hhi]
    simp_rw [hsqrt_u]
    have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < m), u.pmf i = (m : ℝ) / (k : ℝ) := by
      simp only [u, ProbDist.uniform, Fintype.card_fin, Finset.sum_const, hcard_lt m hm_lt_k.le,
        nsmul_eq_mul]
      ring
    have hsum2 : ∑ _i ∈ Finset.univ.filter (fun i : Fin k => i.1 < m), (1 / s) = (m : ℝ) / s := by
      rw [Finset.sum_const, hcard_lt m hm_lt_k.le, nsmul_eq_mul]; ring
    rw [hsum1, hsum2]
    unfold hParam
    change (k : ℝ) * ((m : ℝ) / (k : ℝ) + (1 - (m : ℝ) / s) ^ 2) = (m : ℝ) + (s - (m : ℝ)) ^ 2
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
    have hs0 : s ≠ 0 := hs_pos.ne'
    field_simp [hk0, hs0]
    nlinarith [hsk]

/-! ### Step 3: Minimization of `Φ(p)` at `u_k` via Linear Interpolation -/

/-- Monotonicity of a continuous function on `[0, 1]` that has nonnegative derivative
    outside a finite set `T ⊆ (0, 1)`. -/
private lemma monotone_of_finite_exceptions {f : ℝ → ℝ} (hcont : ContinuousOn f (Set.Icc 0 1))
    (T : Finset ℝ)
    (hderiv : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      (∀ t ∈ Set.Ioo a b, t ∉ T) →
      ∀ t ∈ Set.Ioo a b, ∃ d ≥ 0, HasDerivAt f d t) :
    f 0 ≤ f 1 := by
  -- Prove for general [u, v] ⊆ [0, 1] by strong induction on (T.filter (· ∈ Ioo u v)).card
  suffices hgen : ∀ n : ℕ, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      (T.filter (fun t => u < t ∧ t < v)).card ≤ n → f u ≤ f v by
    exact hgen T.card 0 1 le_rfl (by norm_num) le_rfl (Finset.card_filter_le _ _)
  intro n
  induction n with
  | zero =>
    intro u v hu huv hv hcard
    rcases huv.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hno : ∀ t ∈ Set.Ioo u v, t ∉ T := by
        intro t ht htT
        have hmem : t ∈ T.filter (fun t => u < t ∧ t < v) :=
          Finset.mem_filter.mpr ⟨htT, ht.1, ht.2⟩
        have hpos : 0 < (T.filter (fun t => u < t ∧ t < v)).card := Finset.card_pos.mpr ⟨t, hmem⟩
        omega
      have hmono : MonotoneOn f (Set.Icc u v) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc u v)
        · exact hcont.mono (Set.Icc_subset_Icc hu hv)
        · intro x hx
          rw [interior_Icc] at hx
          obtain ⟨d, _, hd⟩ := hderiv u v hu hlt hv hno x hx
          exact hd.differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          obtain ⟨d, hd0, hd⟩ := hderiv u v hu hlt hv hno x hx
          rw [hd.deriv]; exact hd0
      exact hmono ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
  | succ n ih =>
    intro u v hu huv hv hcard
    by_cases hempty : (T.filter (fun t => u < t ∧ t < v)).Nonempty
    · obtain ⟨t0, ht0⟩ := hempty
      have ht0_bounds : u < t0 ∧ t0 < v := (Finset.mem_filter.mp ht0).2
      have hlt1 : (T.filter (fun t => u < t ∧ t < t0)).card ≤ n := by
        have hss : T.filter (fun t => u < t ∧ t < t0) ⊂ T.filter (fun t => u < t ∧ t < v) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => ?_, fun heq => ?_⟩
          · obtain ⟨hxT, hxu, hxt0⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxT, hxu, hxt0.trans ht0_bounds.2⟩
          · have := heq ▸ ht0
            exact lt_irrefl t0 (Finset.mem_filter.mp this).2.2
        have := Finset.card_lt_card hss
        omega
      have hlt2 : (T.filter (fun t => t0 < t ∧ t < v)).card ≤ n := by
        have hss : T.filter (fun t => t0 < t ∧ t < v) ⊂ T.filter (fun t => u < t ∧ t < v) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => ?_, fun heq => ?_⟩
          · obtain ⟨hxT, hxt0, hxv⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxT, ht0_bounds.1.trans hxt0, hxv⟩
          · have := heq ▸ ht0
            exact lt_irrefl t0 (Finset.mem_filter.mp this).2.1
        have := Finset.card_lt_card hss
        omega
      have h1 := ih u t0 hu ht0_bounds.1.le (ht0_bounds.2.le.trans hv) hlt1
      have h2 := ih t0 v (hu.trans ht0_bounds.1.le) ht0_bounds.2.le hv hlt2
      exact h1.trans h2
    · rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact ih u v hu huv hv (by rw [hempty]; simp)

/-- Lipschitz bound on `scaledOverlap`: `|L(P) - L(P')| ≤ k * ∑ |P - P'|`. -/
lemma scaledOverlap_lipschitz {k : ℕ} (hk : 0 < k) (P Q : ProbDist (Fin k × Fin k)) :
    |scaledOverlap P - scaledOverlap Q| ≤ (k : ℝ) * ∑ x : Fin k × Fin k, |P.pmf x - Q.pmf x| := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h1 (P₁ P₂ : ProbDist (Fin k × Fin k)) :
      scaledOverlap P₁ - scaledOverlap P₂ ≤ (k : ℝ) * ∑ x : Fin k × Fin k, |P₁.pmf x - P₂.pmf x| := by
    rw [scaledOverlap_eq_k_mul_sSup hk P₁, scaledOverlap_eq_k_mul_sSup hk P₂, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hkpos.le
    have hne : { r : ℝ | ∃ a b : ProbDist (Fin k), r = prodOverlap P₁ a b }.Nonempty :=
      ⟨_, ProbDist.uniform, ProbDist.uniform, rfl⟩
    have hbdd : BddAbove { r : ℝ | ∃ a b : ProbDist (Fin k), r = prodOverlap P₂ a b } := by
      refine ⟨1, ?_⟩; rintro _ ⟨a, b, rfl⟩; exact prodOverlap_le_one P₂ a b
    rw [sub_le_iff_le_add]
    refine csSup_le hne ?_
    rintro _ ⟨a, b, rfl⟩
    have hdiff : prodOverlap P₁ a b - prodOverlap P₂ a b ≤ ∑ x, |P₁.pmf x - P₂.pmf x| := by
      unfold prodOverlap
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have hmin : min (P₁.pmf x) ((a.prod b).pmf x) ≤
          min (P₂.pmf x) ((a.prod b).pmf x) + |P₁.pmf x - P₂.pmf x| := by
        rcases le_total (P₂.pmf x) ((a.prod b).pmf x) with h | h
        · rw [min_eq_left h]
          exact (min_le_left _ _).trans (by linarith [le_abs_self (P₁.pmf x - P₂.pmf x)])
        · rw [min_eq_right h]
          exact (min_le_right _ _).trans (by linarith [abs_nonneg (P₁.pmf x - P₂.pmf x)])
      linarith
    linarith [le_csSup hbdd ⟨a, b, rfl⟩]
  rw [abs_le]
  refine ⟨?_, h1 P Q⟩
  have h2 := h1 Q P
  have hsym : ∑ x : Fin k × Fin k, |Q.pmf x - P.pmf x| = ∑ x : Fin k × Fin k, |P.pmf x - Q.pmf x| :=
    Finset.sum_congr rfl fun x _ => abs_sub_comm _ _
  rw [hsym] at h2
  linarith

/-- Strict concavity of `θ ↦ ∑_{i < j} √((1-θ)/k + θ p_i)` on `[0, 1]` when `p_0 > 1/k`,
    implies it equals `1` at most twice in `(0, 1)`. -/
private lemma strictConcave_hits_at_most_twice {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ (Set.Ioo 0 1) f) (c : ℝ) :
    ({ θ ∈ Set.Ioo (0 : ℝ) 1 | f θ = c }).Finite := by
  by_contra hinf
  have hnc : ({ θ ∈ Set.Ioo (0 : ℝ) 1 | f θ = c }).Infinite := hinf
  obtain ⟨x, hx⟩ := hnc.nonempty
  have hne1 : ({ θ ∈ Set.Ioo (0 : ℝ) 1 | f θ = c } \ {x}).Infinite :=
    hnc.diff (Set.finite_singleton x)
  obtain ⟨y, hy⟩ := hne1.nonempty
  have hne2 : (({ θ ∈ Set.Ioo (0 : ℝ) 1 | f θ = c } \ {x}) \ {y}).Infinite :=
    hne1.diff (Set.finite_singleton y)
  obtain ⟨z, hz⟩ := hne2.nonempty
  have hxy : x ≠ y := fun h => hy.2 (by simp [h])
  have hxz : x ≠ z := fun h => hz.1.2 (by simp [h])
  have hyz : y ≠ z := fun h => hz.2 (by simp [h])
  -- Sort {x, y, z} into a < b < d all in Ioo 0 1 with f = c
  have h3 : ∀ a b d : ℝ, a ∈ Set.Ioo (0 : ℝ) 1 → b ∈ Set.Ioo (0 : ℝ) 1 → d ∈ Set.Ioo (0 : ℝ) 1 →
      a < b → b < d → f a = c → f b = c → f d = c → False := by
    intro a b d ha hb hd hab hbd hfa hfb hfd
    let t : ℝ := (b - a) / (d - a)
    have hda : 0 < d - a := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hda
    have ht1 : 0 < 1 - t := by
      dsimp [t]; rw [sub_pos, div_lt_one hda]; linarith
    have hcomb : (1 - t) * a + t * d = b := by dsimp [t]; field_simp [hda.ne']; ring
    have hlt := hf.2 ha hd (ne_of_lt (hab.trans hbd)) ht1 ht0 (by ring)
    simp only [smul_eq_mul, hcomb, hfa, hfd, hfb] at hlt
    linarith
  have hx' : x ∈ Set.Ioo (0 : ℝ) 1 ∧ f x = c := hx
  have hy' : y ∈ Set.Ioo (0 : ℝ) 1 ∧ f y = c := hy.1
  have hz' : z ∈ Set.Ioo (0 : ℝ) 1 ∧ f z = c := hz.1.1
  rcases lt_or_gt_of_ne hxy with h1 | h1
  · rcases lt_or_gt_of_ne hxz with h2 | h2
    · rcases lt_or_gt_of_ne hyz with h3' | h3'
      · exact h3 x y z hx'.1 hy'.1 hz'.1 h1 h3' hx'.2 hy'.2 hz'.2
      · exact h3 x z y hx'.1 hz'.1 hy'.1 h2 h3' hx'.2 hz'.2 hy'.2
    · exact h3 z x y hz'.1 hx'.1 hy'.1 h2 h1 hz'.2 hx'.2 hy'.2
  · rcases lt_or_gt_of_ne hyz with h2 | h2
    · rcases lt_or_gt_of_ne hxz with h3' | h3'
      · exact h3 y x z hy'.1 hx'.1 hz'.1 h1 h3' hy'.2 hx'.2 hz'.2
      · exact h3 y z x hy'.1 hz'.1 hx'.1 h2 h3' hy'.2 hz'.2 hx'.2
    · exact h3 z y x hz'.1 hy'.1 hx'.1 h2 h1 hz'.2 hy'.2 hx'.2

private lemma probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ x, P.pmf x = Q.pmf x) : P = Q := by
  cases P; cases Q; simp only [ProbDist.mk.injEq]; exact funext h

set_option maxHeartbeats 800000 in
/-- Global minimum of `Φ(p)` on `Δ_k` is attained at `u_k`: `h(k) / k ≤ Φ(p)`. -/
theorem capPhi_ge_uniform {k : ℕ} (hk : 2 ≤ k) (p : ProbDist (Fin k)) :
    hParam k / (k : ℝ) ≤ capPhi p := by
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  have : Nonempty (Fin k) := ⟨⟨0, hkpos⟩⟩
  -- WLOG p is antitone
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin k), Antitone (p.map σ).pmf := by
    let τ := Tuple.sort (fun i : Fin k => -(p.pmf i))
    refine ⟨τ.symm, fun i j hij => ?_⟩
    have hpmf (x : Fin k) : (p.map τ.symm).pmf x = p.pmf (τ x) := by
      classical
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (τ x)]
      · simp
      · intro a _ hne
        have : τ.symm a ≠ x := fun h => hne (by rw [← h, Equiv.apply_symm_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpmf, hpmf]
    have hmono := Tuple.monotone_sort (fun i : Fin k => -(p.pmf i)) hij
    simp only [Function.comp_apply, neg_le_neg_iff] at hmono
    exact hmono
  rw [← capPhi_perm p σ]
  set q := p.map σ
  -- Now q is antitone!
  let u : ProbDist (Fin k) := @ProbDist.uniform (Fin k) _ ⟨⟨0, hkpos⟩⟩
  have hu_val : capPhi u = hParam k / (k : ℝ) := by
    have h1 := scaledOverlap_uniformDiag k (by omega)
    rw [uniformDiag, scaledOverlap_diag_eq_k_mul_capPhi hkpos] at h1
    field_simp [hkR.ne']
    linarith
  rw [← hu_val]
  by_cases hqu : q = u
  · rw [hqu]
  · -- q ≠ u and q is antitone, so q_0 > 1/k
    let v : Fin k → ℝ := fun i => q.pmf i - 1 / (k : ℝ)
    have hv_sum : ∑ i : Fin k, v i = 0 := by
      simp only [v, Finset.sum_sub_distrib, q.sum_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hkR.ne']; ring
    have hv_anti : Antitone v := fun i j hij => sub_le_sub_right (hσ hij) _
    have hv0_pos : 0 < v ⟨0, hkpos⟩ := by
      by_contra hle
      push_neg at hle
      have hall : ∀ i : Fin k, v i ≤ 0 := fun i =>
        (hv_anti (show (⟨0, hkpos⟩ : Fin k) ≤ i from Nat.zero_le i.1)).trans hle
      have hzero : ∀ i : Fin k, v i = 0 := by
        intro i
        by_contra hne
        have hlt : v i < 0 := lt_of_le_of_ne (hall i) hne
        have hsum_lt : ∑ j : Fin k, v j < ∑ _j : Fin k, (0 : ℝ) :=
          Finset.sum_lt_sum (fun j _ => hall j) ⟨i, Finset.mem_univ i, hlt⟩
        simp only [Finset.sum_const_zero] at hsum_lt
        linarith
      exact hqu (probDist_ext fun i => by
        have h0 := hzero i
        simp only [v, u, ProbDist.uniform, Fintype.card_fin] at h0 ⊢
        linarith)
    -- Linear interpolation p_θ = (1 - θ) u + θ q for θ ∈ [0, 1]
    let pθ (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : ProbDist (Fin k) :=
      { pmf := fun i => (1 - θ) * (1 / (k : ℝ)) + θ * q.pmf i
        nonneg := fun i => add_nonneg (mul_nonneg (by linarith [hθ.2]) (by positivity))
          (mul_nonneg hθ.1 (q.nonneg i))
        sum_one := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, q.sum_one, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hkR.ne']; ring }
    let φ (θ : ℝ) : ℝ :=
      if hθ : θ ∈ Set.Icc (0 : ℝ) 1 then capPhi (pθ θ hθ) else 0
    have hφ0 : φ 0 = capPhi u := by
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
      simp only [φ, h0, ↓reduceDIte]
      congr 1; simp only [pθ, u, ProbDist.uniform, Fintype.card_fin, ProbDist.mk.injEq]
      funext i; ring
    have hφ1 : φ 1 = capPhi q := by
      have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
      simp only [φ, h1, ↓reduceDIte]
      rw [probDist_ext (P := pθ 1 h1) (Q := q) (fun i => by dsimp [pθ]; ring)]
    rw [← hφ0, ← hφ1]
    -- Continuity of φ on [0, 1] via scaledOverlap_lipschitz
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
      rw [Metric.continuousOn_iff]
      intro θ hθ ε hε
      let M : ℝ := ∑ i : Fin k, |v i|
      have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
      refine ⟨ε / (M + 1), by positivity, fun θ' hθ' hdist => ?_⟩
      simp only [φ, hθ, hθ', ↓reduceDIte, Real.dist_eq]
      have hlip := scaledOverlap_lipschitz hkpos (diagDist (pθ θ' hθ')) (diagDist (pθ θ hθ))
      rw [scaledOverlap_diag_eq_k_mul_capPhi hkpos, scaledOverlap_diag_eq_k_mul_capPhi hkpos,
        ← mul_sub, abs_mul, abs_of_pos hkR] at hlip
      have hhl : ∀ x : Fin k × Fin k, True := fun _ => trivial
      have hdiff_sum : ∑ x : Fin k × Fin k,
            |(diagDist (pθ θ' hθ')).pmf x - (diagDist (pθ θ hθ)).pmf x| =
          |θ' - θ| * M := by
        rw [Fintype.sum_prod_type]
        have hrow (i : Fin k) :
            ∑ j : Fin k, |(diagDist (pθ θ' hθ')).pmf (i, j) - (diagDist (pθ θ hθ)).pmf (i, j)| =
              |θ' - θ| * |v i| := by
          rw [Finset.sum_eq_single i]
          · simp only [diagDist, pθ, ↓reduceIte]
            have : ((1 - θ') * (1 / (k : ℝ)) + θ' * q.pmf i) -
                ((1 - θ) * (1 / (k : ℝ)) + θ * q.pmf i) = (θ' - θ) * v i := by
              dsimp [v]; ring
            rw [this, abs_mul]
          · intro j _ hne; simp [diagDist, hne.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
        simp_rw [hrow, ← Finset.mul_sum]; rfl
      rw [hdiff_sum] at hlip
      have hcap_le : |capPhi (pθ θ' hθ') - capPhi (pθ θ hθ)| ≤ |θ' - θ| * M :=
        le_of_mul_le_mul_left hlip hkR
      rw [Real.dist_eq] at hdist
      have h1 : |θ' - θ| * M ≤ |θ' - θ| * (M + 1) := by nlinarith [abs_nonneg (θ' - θ)]
      have h2 : |θ' - θ| * (M + 1) < ε := by
        have hM1 : 0 < M + 1 := by linarith
        exact (lt_div_iff₀ hM1).mp hdist
      linarith
    -- Prefix functions ψ_j(θ) = ∑_{i < j} √(pθ_i) for 1 ≤ j ≤ k - 1
    let ψ (j : ℕ) (θ : ℝ) : ℝ :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < j),
        Real.sqrt ((1 - θ) * (1 / (k : ℝ)) + θ * q.pmf i)
    -- For each 1 ≤ j ≤ k - 1, ψ_j is strictly concave on (0, 1)
    have hψ_sc : ∀ j ∈ Finset.Ico 1 k, StrictConcaveOn ℝ (Set.Ioo 0 1) (ψ j) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjk : j < k := (Finset.mem_Ico.mp hj).2
      have hconc_term (i : Fin k) :
          ConcaveOn ℝ (Set.Ioo 0 1)
            (fun θ => Real.sqrt ((1 - θ) * (1 / (k : ℝ)) + θ * q.pmf i)) := by
        refine ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab => ?_⟩
        have hlin : (1 - (a * x + b * y)) * (1 / (k : ℝ)) + (a * x + b * y) * q.pmf i =
            a * ((1 - x) * (1 / (k : ℝ)) + x * q.pmf i) +
              b * ((1 - y) * (1 / (k : ℝ)) + y * q.pmf i) := by
          calc (1 - (a * x + b * y)) * (1 / (k : ℝ)) + (a * x + b * y) * q.pmf i
              = ((a + b) - (a * x + b * y)) * (1 / (k : ℝ)) + (a * x + b * y) * q.pmf i := by
                rw [hab]
            _ = a * ((1 - x) * (1 / (k : ℝ)) + x * q.pmf i) +
                  b * ((1 - y) * (1 / (k : ℝ)) + y * q.pmf i) := by ring
        simp only [smul_eq_mul]
        rw [hlin]
        have hsqrt_conc := Real.strictConcaveOn_sqrt.concaveOn
        have hx_nn : 0 ≤ (1 - x) * (1 / (k : ℝ)) + x * q.pmf i := by
          have := hx.1; have := hx.2; have := q.nonneg i; positivity
        have hy_nn : 0 ≤ (1 - y) * (1 / (k : ℝ)) + y * q.pmf i := by
          have := hy.1; have := hy.2; have := q.nonneg i; positivity
        exact hsqrt_conc.2 hx_nn hy_nn ha hb hab
      have hsc_zero :
          StrictConcaveOn ℝ (Set.Ioo 0 1)
            (fun θ => Real.sqrt ((1 - θ) * (1 / (k : ℝ)) + θ * q.pmf ⟨0, hkpos⟩)) := by
        refine ⟨convex_Ioo 0 1, fun x hx y hy hxy a b ha hb hab => ?_⟩
        have hlin : (1 - (a * x + b * y)) * (1 / (k : ℝ)) + (a * x + b * y) * q.pmf ⟨0, hkpos⟩ =
            a * ((1 - x) * (1 / (k : ℝ)) + x * q.pmf ⟨0, hkpos⟩) +
              b * ((1 - y) * (1 / (k : ℝ)) + y * q.pmf ⟨0, hkpos⟩) := by
          calc (1 - (a * x + b * y)) * (1 / (k : ℝ)) + (a * x + b * y) * q.pmf ⟨0, hkpos⟩
              = ((a + b) - (a * x + b * y)) * (1 / (k : ℝ)) + (a * x + b * y) * q.pmf ⟨0, hkpos⟩ := by
                rw [hab]
            _ = a * ((1 - x) * (1 / (k : ℝ)) + x * q.pmf ⟨0, hkpos⟩) +
                  b * ((1 - y) * (1 / (k : ℝ)) + y * q.pmf ⟨0, hkpos⟩) := by ring
        simp only [smul_eq_mul]
        rw [hlin]
        have hx_nn : 0 ≤ (1 - x) * (1 / (k : ℝ)) + x * q.pmf ⟨0, hkpos⟩ := by
          have := hx.1; have := hx.2; have := q.nonneg ⟨0, hkpos⟩; positivity
        have hy_nn : 0 ≤ (1 - y) * (1 / (k : ℝ)) + y * q.pmf ⟨0, hkpos⟩ := by
          have := hy.1; have := hy.2; have := q.nonneg ⟨0, hkpos⟩; positivity
        have hne_val : (1 - x) * (1 / (k : ℝ)) + x * q.pmf ⟨0, hkpos⟩ ≠
            (1 - y) * (1 / (k : ℝ)) + y * q.pmf ⟨0, hkpos⟩ := by
          intro heq
          have hsub : (x - y) * v ⟨0, hkpos⟩ = 0 := by dsimp [v]; linarith
          rcases mul_eq_zero.mp hsub with h | h
          · exact hxy (by linarith)
          · exact hv0_pos.ne' h
        exact Real.strictConcaveOn_sqrt.2 hx_nn hy_nn hne_val ha hb hab
      -- Split ψ j as term 0 + remaining terms
      have h0mem : (⟨0, hkpos⟩ : Fin k) ∈ Finset.univ.filter (fun i : Fin k => i.1 < j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩
      have hψ_eq : ψ j = fun θ =>
          Real.sqrt ((1 - θ) * (1 / (k : ℝ)) + θ * q.pmf ⟨0, hkpos⟩) +
            ∑ i ∈ (Finset.univ.filter (fun i : Fin k => i.1 < j)).erase ⟨0, hkpos⟩,
              Real.sqrt ((1 - θ) * (1 / (k : ℝ)) + θ * q.pmf i) := by
        funext θ; exact (Finset.add_sum_erase _ _ h0mem).symm
      rw [hψ_eq]
      refine StrictConcaveOn.add_concaveOn hsc_zero ?_
      -- Sum of concave functions is concave
      refine ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab => ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => (hconc_term i).2 hx hy ha hb hab
    -- The tie set T = ⋃_{j ∈ Ico 1 k} {θ ∈ (0,1) | ψ j θ = 1} is finite
    have hT_fin : (⋃ j ∈ (Finset.Ico 1 k : Set ℕ), { θ ∈ Set.Ioo (0 : ℝ) 1 | ψ j θ = 1 }).Finite :=
      (Finset.finite_toSet _).biUnion fun j hj =>
        strictConcave_hits_at_most_twice (hψ_sc j hj) 1
    let T : Finset ℝ := hT_fin.toFinset
    -- Apply monotone_of_finite_exceptions
    apply monotone_of_finite_exceptions hφ_cont T
    intro a b ha hab hb hno t ht
    have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
    -- For every θ ∈ (0, 1), all coordinates of pθ are strictly in (0, 1)
    have hp_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ i : Fin k,
        0 < (1 - θ) * (1 / (k : ℝ)) + θ * q.pmf i := by
      intro θ hθ i
      have h1 : 0 < (1 - θ) * (1 / (k : ℝ)) := mul_pos (by linarith [hθ.2]) (by positivity)
      have h2 : 0 ≤ θ * q.pmf i := mul_nonneg hθ.1.le (q.nonneg i)
      linarith
    have hp_lt1 : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ i : Fin k,
        (1 - θ) * (1 / (k : ℝ)) + θ * q.pmf i < 1 := by
      intro θ hθ i
      have hq_le1 : q.pmf i ≤ 1 := by
        calc q.pmf i ≤ ∑ j : Fin k, q.pmf j :=
              Finset.single_le_sum (fun j _ => q.nonneg j) (Finset.mem_univ i)
          _ = 1 := q.sum_one
      have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1k : 1 / (k : ℝ) < 1 := by rw [div_lt_one hkR]; linarith
      nlinarith [hθ.1, hθ.2]
    -- At t, ψ k t > 1 and ψ 0 t = 0 < 1, and ψ j t ≠ 1 for all j ∈ Ico 1 k
    have hψ_not1 : ∀ j ∈ Finset.Ico 1 k, ψ j t ≠ 1 := by
      intro j hj heq
      have htT : t ∈ T := hT_fin.mem_toFinset.mpr (Set.mem_biUnion hj ⟨ht_Ioo, heq⟩)
      exact hno t ht htT
    have hψ_k_gt1 : 1 < ψ k t := by
      have hfilter : Finset.univ.filter (fun i : Fin k => i.1 < k) = Finset.univ := by
        ext i; simp [i.2]
      dsimp [ψ]; rw [hfilter]
      have hsum1 : ∑ i : Fin k, ((1 - t) * (1 / (k : ℝ)) + t * q.pmf i) = 1 :=
        (pθ t ht_Icc).sum_one
      have hlt_each : ∀ i : Fin k,
          (1 - t) * (1 / (k : ℝ)) + t * q.pmf i <
            Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf i) := by
        intro i
        have hpos := hp_pos t ht_Ioo i
        have hlt1 := hp_lt1 t ht_Ioo i
        have hsq := Real.sq_sqrt hpos.le
        nlinarith [Real.sqrt_pos.mpr hpos]
      have hlt_sum := Finset.sum_lt_sum_of_nonempty
        (⟨⟨0, hkpos⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin k)).Nonempty)
        (fun i _ => hlt_each i)
      linarith
    -- Find unique r ∈ {1, ..., k-1} (or r = 0 if ψ 1 t > 1!) with ψ r t < 1 < ψ (r+1) t
    have hex_r : ∃ r : ℕ, r < k ∧ ψ r t < 1 ∧ 1 < ψ (r + 1) t := by
      -- Let S = {j ∈ range (k+1) | 1 < ψ j t}, nonempty since k ∈ S
      let S := (Finset.range (k + 1)).filter (fun j => 1 < ψ j t)
      have hSk : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), hψ_k_gt1⟩
      let m0 := S.min' ⟨k, hSk⟩
      have hm0_mem : m0 ∈ S := Finset.min'_mem S ⟨k, hSk⟩
      have hm0_gt : 1 < ψ m0 t := (Finset.mem_filter.mp hm0_mem).2
      have hm0_le : m0 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm0_mem).1)
      have hm0_pos : 0 < m0 := by
        by_contra h0
        have hm0_0 : m0 = 0 := by omega
        rw [hm0_0] at hm0_gt
        have : ψ 0 t = 0 := by simp [ψ]
        linarith
      refine ⟨m0 - 1, by omega, ?_, by rwa [Nat.sub_add_cancel hm0_pos]⟩
      have hnot : m0 - 1 ∉ S := fun h => by
        have := Finset.min'_le S (m0 - 1) h; omega
      have hle1 : ψ (m0 - 1) t ≤ 1 := by
        by_contra hgt; push_neg at hgt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩)
      by_cases hm1 : m0 - 1 = 0
      · rw [hm1]; simp [ψ]
      · exact lt_of_le_of_ne hle1 (hψ_not1 (m0 - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    obtain ⟨r, hr_lt, hlo_t, hhi_t⟩ := hex_r
    -- By continuity of ψ r and ψ (r+1), in a neighborhood of t within (0, 1), ψ r < 1 < ψ (r+1)
    have hψ_cont (j : ℕ) : Continuous (ψ j) := by
      dsimp [ψ]; fun_prop
    have hopen : IsOpen { θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) 1 ∧ ψ r θ < 1 ∧ 1 < ψ (r + 1) θ } := by
      have heq : { θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) 1 ∧ ψ r θ < 1 ∧ 1 < ψ (r + 1) θ } =
          Set.Ioo (0 : ℝ) 1 ∩ ({ θ | ψ r θ < 1 } ∩ { θ | 1 < ψ (r + 1) θ }) := by
        ext θ; simp
      rw [heq]
      exact isOpen_Ioo.inter ((isOpen_lt (hψ_cont r) continuous_const).inter
        (isOpen_lt continuous_const (hψ_cont (r + 1))))
    have hmem_open : t ∈ { θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) 1 ∧ ψ r θ < 1 ∧ 1 < ψ (r + 1) θ } :=
      ⟨ht_Ioo, hlo_t, hhi_t⟩
    -- On this open neighborhood, φ(θ) equals the smooth formula g(θ) = ∑_{i < r} pθ_i + (1 - ψ r θ)²
    let S_r : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.1 < r)
    let g (θ : ℝ) : ℝ :=
      (∑ i ∈ S_r, ((1 - θ) * (1 / (k : ℝ)) + θ * q.pmf i)) + (1 - ψ r θ) ^ 2
    have hφ_eq_g : φ =ᶠ[nhds t] g := by
      filter_upwards [hopen.mem_nhds hmem_open] with θ ⟨hθ_Ioo, hθ_lo, hθ_hi⟩
      have hθ_Icc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ_Ioo.1.le, hθ_Ioo.2.le⟩
      simp only [φ, hθ_Icc, ↓reduceDIte]
      have hanti_θ : Antitone (pθ θ hθ_Icc).pmf := fun i j hij => by
        dsimp [pθ]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hσ hij) hθ_Ioo.1.le)
      exact capPhi_eq_greedy (pθ θ hθ_Icc) hanti_θ r hr_lt hθ_lo.le hθ_hi.le
    -- Compute derivative of g at t
    let u_t : ℝ := 1 - ψ r t
    have hderiv_lin (i : Fin k) :
        HasDerivAt (fun θ : ℝ => (1 - θ) * (1 / (k : ℝ)) + θ * q.pmf i) (v i) t := by
      have h1 : HasDerivAt (fun θ : ℝ => (1 - θ) * (1 / (k : ℝ))) (-(1 / (k : ℝ))) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (1 / (k : ℝ))
      have h2 : HasDerivAt (fun θ : ℝ => θ * q.pmf i) (q.pmf i) t := by
        simpa using (hasDerivAt_id t).mul_const (q.pmf i)
      convert h1.add h2 using 1
      dsimp [v]; ring
    have hderiv_ψ : HasDerivAt (ψ r)
        (∑ i ∈ S_r, v i / (2 * Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf i))) t := by
      dsimp [ψ]
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hpos := hp_pos t ht_Ioo i
      have hcomp := (Real.hasDerivAt_sqrt hpos.ne').comp t (hderiv_lin i)
      have heq : 1 / (2 * Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf i)) * v i =
          v i / (2 * Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf i)) := by ring
      rwa [heq] at hcomp
    have hderiv_g : HasDerivAt g
        (∑ i ∈ S_r, (1 - u_t / Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf i)) * v i) t := by
      have h1 : HasDerivAt (fun θ => ∑ i ∈ S_r, ((1 - θ) * (1 / (k : ℝ)) + θ * q.pmf i))
          (∑ i ∈ S_r, v i) t := HasDerivAt.fun_sum fun i _ => hderiv_lin i
      have hsub : HasDerivAt (fun θ => 1 - ψ r θ)
          (-(∑ i ∈ S_r, v i / (2 * Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf i)))) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_sub hderiv_ψ
        rwa [zero_sub] at h
      have h2 : HasDerivAt (fun θ => (1 - ψ r θ) ^ 2)
          (2 * (1 - ψ r t) ^ 1 * -(∑ i ∈ S_r, v i / (2 * Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf i)))) t :=
        hsub.pow 2
      have hadd := h1.fun_add h2
      have hsum_eq : (∑ i ∈ S_r, v i) +
            2 * (1 - ψ r t) ^ 1 *
              -(∑ i ∈ S_r, v i / (2 * Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf i))) =
          ∑ i ∈ S_r, (1 - u_t / Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf i)) * v i := by
        rw [pow_one, mul_neg, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpos : Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf i) ≠ 0 :=
          (Real.sqrt_pos.mpr (hp_pos t ht_Ioo i)).ne'
        change v i - 2 * u_t * (v i / (2 * Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf i))) =
          (1 - u_t / Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf i)) * v i
        generalize Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf i) = sq_i at hpos ⊢
        field_simp [hpos]
      rwa [hsum_eq] at hadd
    -- Show the derivative is ≥ 0 by Abel summation!
    have hderiv_nn : 0 ≤ ∑ i ∈ S_r,
        (1 - u_t / Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf i)) * v i := by
      let c_seq : ℕ → ℝ := fun i =>
        if h : i < r then
          1 - u_t / Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf ⟨i, by omega⟩)
        else 0
      let d_seq : ℕ → ℝ := fun i => if h : i < k then v ⟨i, h⟩ else 0
      have hsum_eq : (∑ i ∈ S_r,
            (1 - u_t / Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf i)) * v i) =
          ∑ i ∈ Finset.range k, c_seq i * d_seq i := by
        have hrange : ∑ i ∈ Finset.range k, c_seq i * d_seq i = ∑ i : Fin k, c_seq i.1 * d_seq i.1 := by
          rw [sum_fin_eq_sum_range]
          refine Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
        rw [hrange, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.1 < r)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < r),
            c_seq i.1 * d_seq i.1 = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hnot : ¬ i.1 < r := (Finset.mem_filter.mp hi).2
            simp [c_seq, hnot]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hir : i.1 < r := (Finset.mem_filter.mp hi).2
        simp [c_seq, d_seq, hir, i.2]
      rw [hsum_eq]
      -- u_t < √(pθ_{r}) ≤ √(pθ_i) for all i < r
      have hu_lt_r : u_t < Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf ⟨r, hr_lt⟩) := by
        have hSr1 : Finset.univ.filter (fun i : Fin k => i.1 < r + 1) = insert ⟨r, hr_lt⟩ S_r := by
          ext i; simp only [S_r, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hr_not : (⟨r, hr_lt⟩ : Fin k) ∉ S_r := by simp [S_r]
        dsimp [ψ] at hhi_t
        rw [hSr1, Finset.sum_insert hr_not] at hhi_t
        dsimp [u_t, ψ]; linarith
      have hu_pos : 0 < u_t := by dsimp [u_t]; linarith
      have hanti_pθ : Antitone (pθ t ht_Icc).pmf := fun i j hij => by
        dsimp [pθ]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hσ hij) ht_Ioo.1.le)
      apply abel_sum_nonneg c_seq d_seq
      · intro i hi
        dsimp [c_seq]; split_ifs with hir
        · have hle : Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf ⟨r, hr_lt⟩) ≤
              Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf ⟨i, by omega⟩) :=
            Real.sqrt_le_sqrt (hanti_pθ (show (⟨i, by omega⟩ : Fin k) ≤ ⟨r, hr_lt⟩ from hir.le))
          have hpos_i : 0 < Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf ⟨i, by omega⟩) :=
            Real.sqrt_pos.mpr (hp_pos t ht_Ioo _)
          rw [sub_nonneg, div_le_one hpos_i]
          linarith
        · exact le_rfl
      · intro i hi
        dsimp only [c_seq]
        by_cases h1 : i + 1 < r
        · have h2 : i < r := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hle : Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf ⟨i + 1, by omega⟩) ≤
              Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf ⟨i, by omega⟩) :=
            Real.sqrt_le_sqrt (hanti_pθ (show (⟨i, by omega⟩ : Fin k) ≤ ⟨i + 1, by omega⟩ from Nat.le_succ i))
          have hpos1 : 0 < Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf ⟨i + 1, by omega⟩) :=
            Real.sqrt_pos.mpr (hp_pos t ht_Ioo _)
          have hdiv := div_le_div_of_nonneg_left hu_pos.le hpos1 hle
          linarith only [hdiv]
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : i < r
          · simp only [h2, ↓reduceDIte]
            have hle : Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf ⟨r, hr_lt⟩) ≤
                Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf ⟨i, by omega⟩) :=
              Real.sqrt_le_sqrt (hanti_pθ (show (⟨i, by omega⟩ : Fin k) ≤ ⟨r, hr_lt⟩ from h2.le))
            have hpos_i : 0 < Real.sqrt ((1 - t) * (1 / (k : ℝ)) + t * q.pmf ⟨i, by omega⟩) :=
              Real.sqrt_pos.mpr (hp_pos t ht_Ioo _)
            rw [sub_nonneg, div_le_one hpos_i]
            linarith only [hu_lt_r, hle]
          · simp only [h2, ↓reduceDIte, le_rfl]
      · intro j hj
        -- Prefix sum of an antitone zero-sum vector is ≥ 0!
        have htot : ∑ i ∈ Finset.range k, d_seq i = 0 := by
          rw [← hv_sum, sum_fin_eq_sum_range]
        by_cases hj0 : j = 0
        · simp [hj0]
        · by_cases hjk : j = k
          · rw [hjk, htot]
          · have hsplit : ∑ i ∈ Finset.range k, d_seq i =
                (∑ i ∈ Finset.range j, d_seq i) + ∑ i ∈ Finset.Ico j k, d_seq i := by
              rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
                have := Finset.mem_range.mp hx1; have := (Finset.mem_Ico.mp hx2).1; omega)]
              congr 1; ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
            have h1 : (j : ℝ) * v ⟨j, by omega⟩ ≤ ∑ i ∈ Finset.range j, d_seq i := by
              calc (j : ℝ) * v ⟨j, by omega⟩
                  = ∑ _i ∈ Finset.range j, v ⟨j, by omega⟩ := by
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                _ ≤ ∑ i ∈ Finset.range j, d_seq i := by
                    refine Finset.sum_le_sum fun i hi => ?_
                    have hij : i < j := Finset.mem_range.mp hi
                    simp only [d_seq, show i < k by omega, ↓reduceDIte]
                    exact hv_anti (show (⟨i, by omega⟩ : Fin k) ≤ ⟨j, by omega⟩ from hij.le)
            have h2 : ∑ i ∈ Finset.Ico j k, d_seq i ≤ ((k - j : ℕ) : ℝ) * v ⟨j, by omega⟩ := by
              rw [← Nat.card_Ico j k, ← nsmul_eq_mul, ← Finset.sum_const]
              refine Finset.sum_le_sum fun i hi => ?_
              have hij := (Finset.mem_Ico.mp hi).1
              have hik := (Finset.mem_Ico.mp hi).2
              simp only [d_seq, hik, ↓reduceDIte]
              exact hv_anti (show (⟨j, by omega⟩ : Fin k) ≤ ⟨i, hik⟩ from hij)
            have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
            have hkj_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            nlinarith
    exact ⟨_, hderiv_nn, hderiv_g.congr_of_eventuallyEq hφ_eq_g⟩

/-- Global lower bound on `scaledOverlap`: `h(k) ≤ L(P)` for every `P ∈ Δ_{k × k}` (`k ≥ 2`). -/
theorem scaledOverlap_ge_hParam {k : ℕ} (hk : 2 ≤ k) (P : ProbDist (Fin k × Fin k)) :
    hParam k ≤ scaledOverlap P := by
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  calc hParam k = (k : ℝ) * (hParam k / (k : ℝ)) := by field_simp [hkR.ne']
    _ ≤ (k : ℝ) * capPhi P.fst := mul_le_mul_of_nonneg_left (capPhi_ge_uniform hk P.fst) hkR.le
    _ = scaledOverlap (diagDist P.fst) := (scaledOverlap_diag_eq_k_mul_capPhi hkpos P.fst).symm
    _ ≤ scaledOverlap P := scaledOverlap_ge_diag hkpos P

/-! ### Part 2: Compactness, Attainment, and Universal Envelope of `R(k, α)` -/

/-- **Proposition 1, Part 1**: For every `k ≥ 2` and `α ∈ (0, 1)`, `ℱ(k, α)` is nonempty iff
    `F = k(1 - α) ≥ h(k)`, and `L(P_diag) = h(k)`. -/
theorem feasibility_boundary {k : ℕ} (hk : 2 ≤ k) {α : ℝ} :
    (∃ P : ProbDist (Fin k × Fin k), AlternativeK k α P) ↔ hParam k ≤ FParam k α := by
  have hkpos : 0 < k := by omega
  constructor
  · rintro ⟨P, hP⟩
    have hle := (scaledOverlap_le_FParam_iff hkpos P α).mpr hP
    exact (scaledOverlap_ge_hParam hk P).trans hle
  · intro hF
    refine ⟨uniformDiag k hkpos, (scaledOverlap_le_FParam_iff hkpos _ α).mp ?_⟩
    rw [scaledOverlap_uniformDiag k (by omega)]
    exact hF

/-- **Proposition 1, Part 2**: Whenever `k ≥ 2`, `α ∈ (0, 1)`, and `F ≥ h(k)`,
    the variational infimum `R(k, α)` is attained by some `P* ∈ ℱ(k, α)`, and
    `4 α² / k² ≤ R(k, α) ≤ 1 / k - 1 / k² < 1 / k`. -/
theorem variational_attainment_and_envelope {k : ℕ} (hk : 2 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hF : hParam k ≤ FParam k α) :
    (∃ P : ProbDist (Fin k × Fin k), AlternativeK k α P ∧ frobeniusSqK P = variationalK k α) ∧
    4 * α ^ 2 / (k : ℝ) ^ 2 ≤ variationalK k α ∧
    variationalK k α ≤ (1 : ℝ) / k - 1 / (k : ℝ) ^ 2 ∧
    (1 : ℝ) / k - 1 / (k : ℝ) ^ 2 < 1 / (k : ℝ) := by
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  -- Embed ℱ(k, α) into the compact simplex in (Fin k × Fin k → ℝ)
  let simplex : Set (Fin k × Fin k → ℝ) :=
    { f | (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1 }
  let Fset : Set (Fin k × Fin k → ℝ) :=
    { f ∈ simplex | ∀ a b : ProbDist (Fin k),
        α ≤ (1 / 2 : ℝ) * ∑ x : Fin k × Fin k, |f x - (a.prod b).pmf x| }
  have hsimplex_compact : IsCompact simplex := by
    have hclosed : IsClosed simplex := by
      have h1 : IsClosed { f : Fin k × Fin k → ℝ | ∀ x, 0 ≤ f x } := by
        have heq : { f : Fin k × Fin k → ℝ | ∀ x, 0 ≤ f x } =
            ⋂ x : Fin k × Fin k, { f | 0 ≤ f x } := by ext f; simp
        rw [heq]
        exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
      have h2 : IsClosed { f : Fin k × Fin k → ℝ | ∑ x, f x = 1 } :=
        isClosed_eq (by fun_prop) continuous_const
      exact h1.inter h2
    have hbdd : Bornology.IsBounded simplex := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun f hf => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (hf.1 x)]
      calc f x ≤ ∑ y, f y := Finset.single_le_sum (fun y _ => hf.1 y) (Finset.mem_univ x)
        _ = 1 := hf.2
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hF_closed : IsClosed Fset := by
    have h1 : IsClosed { f : Fin k × Fin k → ℝ |
        ∀ a b : ProbDist (Fin k),
          α ≤ (1 / 2 : ℝ) * ∑ x : Fin k × Fin k, |f x - (a.prod b).pmf x| } := by
      have heq : { f : Fin k × Fin k → ℝ |
          ∀ a b : ProbDist (Fin k),
            α ≤ (1 / 2 : ℝ) * ∑ x : Fin k × Fin k, |f x - (a.prod b).pmf x| } =
          ⋂ a : ProbDist (Fin k), ⋂ b : ProbDist (Fin k),
            { f | α ≤ (1 / 2 : ℝ) * ∑ x : Fin k × Fin k, |f x - (a.prod b).pmf x| } := by
        ext f; simp
      rw [heq]
      refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      exact isClosed_le continuous_const (by fun_prop)
    exact hsimplex_compact.isClosed.inter h1
  have hF_compact : IsCompact Fset := hsimplex_compact.of_isClosed_subset hF_closed (fun _ h => h.1)
  have hdiag_alt : AlternativeK k α (uniformDiag k hkpos) :=
    (scaledOverlap_le_FParam_iff hkpos _ α).mp (by rw [scaledOverlap_uniformDiag k (by omega)]; exact hF)
  have hF_ne : Fset.Nonempty :=
    ⟨(uniformDiag k hkpos).pmf, ⟨(uniformDiag k hkpos).nonneg, (uniformDiag k hkpos).sum_one⟩, hdiag_alt⟩
  let obj : (Fin k × Fin k → ℝ) → ℝ := fun f =>
    ∑ x : Fin k × Fin k, (f x - (∑ j : Fin k, f (x.1, j)) * (∑ i : Fin k, f (i, x.2))) ^ 2
  have hobj_cont : Continuous obj := by
    dsimp [obj]; fun_prop
  obtain ⟨fStar, hfStar_mem, hfStar_min⟩ := hF_compact.exists_isMinOn hF_ne hobj_cont.continuousOn
  let PStar : ProbDist (Fin k × Fin k) :=
    { pmf := fStar
      nonneg := hfStar_mem.1.1
      sum_one := hfStar_mem.1.2 }
  have hPStar_alt : AlternativeK k α PStar := hfStar_mem.2
  have hobj_eq (P : ProbDist (Fin k × Fin k)) : obj P.pmf = frobeniusSqK P := rfl
  have hPStar_eq : frobeniusSqK PStar = variationalK k α := by
    unfold variationalK
    apply le_antisymm
    · refine le_csInf ⟨_, PStar, hPStar_alt, rfl⟩ ?_
      rintro _ ⟨P, hP, rfl⟩
      have hPmem : P.pmf ∈ Fset := ⟨⟨P.nonneg, P.sum_one⟩, hP⟩
      exact hfStar_min hPmem
    · refine csInf_le ⟨0, ?_⟩ ⟨PStar, hPStar_alt, rfl⟩
      rintro _ ⟨P, _, rfl⟩; exact frobeniusSqK_nonneg P
  -- Universal lower bound 4 α² / k² ≤ frobeniusSqK P for every P ∈ ℱ(k, α)
  have hlb : 4 * α ^ 2 / (k : ℝ) ^ 2 ≤ variationalK k α := by
    rw [← hPStar_eq]
    have htv : α ≤ tvDistance PStar (PStar.fst.prod PStar.snd) :=
      hPStar_alt PStar.fst PStar.snd
    have hl1 : 2 * α ≤ ∑ x : Fin k × Fin k, |covMatrix PStar x| := by
      unfold tvDistance at htv; unfold covMatrix; linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k × Fin k))
      (fun _ => (1 : ℝ)) (fun x => |covMatrix PStar x|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hsq : (2 * α) ^ 2 ≤ (∑ x : Fin k × Fin k, |covMatrix PStar x|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hl1 2
    have hcast : ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
    rw [hcast] at hcs
    rw [div_le_iff₀ (by positivity)]
    unfold frobeniusSqK
    nlinarith
  -- Universal upper bound via uniformDiag
  have hub : variationalK k α ≤ (1 : ℝ) / k - 1 / (k : ℝ) ^ 2 := by
    rw [← frobeniusSqK_uniformDiag k hkpos]
    unfold variationalK
    refine csInf_le ⟨0, ?_⟩ ⟨uniformDiag k hkpos, hdiag_alt, rfl⟩
    rintro _ ⟨P, _, rfl⟩; exact frobeniusSqK_nonneg P
  have hstrict : (1 : ℝ) / k - 1 / (k : ℝ) ^ 2 < 1 / (k : ℝ) := by
    have : (0 : ℝ) < 1 / (k : ℝ) ^ 2 := by positivity
    linarith
  exact ⟨⟨PStar, hPStar_alt, hPStar_eq⟩, hlb, hub, hstrict⟩

end InfoTheory.PaperProofs.LdpIndependenceInteractivity
