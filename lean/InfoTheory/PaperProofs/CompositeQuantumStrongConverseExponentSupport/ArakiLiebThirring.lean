import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.TraceInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Order

noncomputable section

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-! ### 1. Weyl Log-Majorization Implies Weak Majorization (Sum Bound) -/

lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ l ∈ s, 0 ≤ f l) (r : ℝ) :
    (∏ l ∈ s, f l) ^ r = ∏ l ∈ s, (f l) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a t))
          (Finset.prod_nonneg fun l hl => hf l (Finset.mem_insert_of_mem hl)),
        ih (fun l hl => hf l (Finset.mem_insert_of_mem hl))]

/-- **Weyl's log-majorization inequality**: if `a, b : Fin d → ℝ` are antitone and nonnegative,
and `∏_{i < k} a_i ≤ ∏_{i < k} b_i` for every `k ≤ d`, then `∑ i, a_i ≤ ∑ i, b_i`.
Proved directly via `exp(y) - exp(x) ≥ exp(x) * (y - x)` and Abel summation. -/
lemma weyl_log_majorization {d : ℕ} {a b : Fin d → ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (hb_nn : ∀ i, 0 ≤ b i)
    (ha_anti : Antitone a) (hb_anti : Antitone b)
    (hprod : ∀ k ≤ d, (∏ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < k), a i) ≤
      (∏ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < k), b i)) :
    ∑ i : Fin d, a i ≤ ∑ i : Fin d, b i := by
  -- Find the prefix of indices where a i > 0.
  classical
  -- Count m := #{i | a i > 0}; since a is antitone, a i > 0 ↔ i.1 < m.
  let posSet : Finset (Fin d) := Finset.univ.filter (fun i => 0 < a i)
  set m := posSet.card
  have hm_le : m ≤ d := by
    calc m = posSet.card := rfl
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = d := Fintype.card_fin d
  have hpos_iff : ∀ i : Fin d, 0 < a i ↔ i.1 < m := by
    -- Since a is antitone, posSet is a downward-closed subset of Fin d, hence {i | i.1 < m}.
    have hdown : ∀ i j : Fin d, i ≤ j → j ∈ posSet → i ∈ posSet := by
      intro i j hij hj
      simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le hj (ha_anti hij)
    have hset : posSet = Finset.univ.filter (fun i : Fin d => i.1 < m) := by
      -- Both finsets have cardinality m and posSet is downward closed.
      by_contra hne
      -- Find smallest i ∉ posSet; then all j ≥ i are ∉ posSet, so posSet = {j | j.1 < i.1},
      -- giving m = i.1 and posSet = {j | j.1 < m}, contradiction!
      have hcompl_ne : (Finset.univ \ posSet).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have hpos_univ : posSet = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) hemp
        have hm_eq : m = d := by
          change posSet.card = d
          rw [hpos_univ, Finset.card_univ, Fintype.card_fin]
        apply hne
        ext i; simp [hpos_univ, hm_eq]
      let i₀ := (Finset.univ \ posSet).min' hcompl_ne
      have hi₀_not : i₀ ∉ posSet := (Finset.mem_sdiff.mp (Finset.min'_mem _ hcompl_ne)).2
      have hpos_eq : posSet = Finset.univ.filter (fun j : Fin d => j.1 < i₀.1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj
          by_contra hge
          push Not at hge
          exact hi₀_not (hdown i₀ j hge hj)
        · intro hlt
          by_contra hj
          have hmem : j ∈ Finset.univ \ posSet := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
          have hle := Finset.min'_le _ j hmem
          exact not_lt.mpr hle hlt
      have hcard_lt : (Finset.univ.filter (fun j : Fin d => j.1 < i₀.1)).card = i₀.1 := by
        have hbij : (Finset.univ.filter (fun j : Fin d => j.1 < i₀.1)).card = (Finset.range i₀.1).card := by
          refine Finset.card_bij (fun j _ => j.1) (fun j hj => ?_) (fun _ _ _ _ h => Fin.ext h) (fun n hn => ?_)
          · exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · refine ⟨⟨n, lt_trans (Finset.mem_range.mp hn) i₀.2⟩, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩
        rw [hbij, Finset.card_range]
      have hm_eq : m = i₀.1 := by rw [show m = posSet.card from rfl, hpos_eq, hcard_lt]
      exact hne (hm_eq ▸ hpos_eq)
    intro i
    have : i ∈ posSet ↔ i ∈ Finset.univ.filter (fun j : Fin d => j.1 < m) := by rw [hset]
    simpa [posSet] using this
  -- Every i with i.1 < m also has b i > 0 (otherwise ∏_{j < m} b_j = 0 < ∏_{j < m} a_j).
  have hb_pos : ∀ i : Fin d, i.1 < m → 0 < b i := by
    intro i hi
    have ha_prod_pos : 0 < ∏ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < m), a j :=
      Finset.prod_pos fun j hj => (hpos_iff j).mpr (Finset.mem_filter.mp hj).2
    have hb_prod_pos : 0 < ∏ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < m), b j :=
      lt_of_lt_of_le ha_prod_pos (hprod m hm_le)
    by_contra hle
    push Not at hle
    have hb0 : b i = 0 := le_antisymm hle (hb_nn i)
    have hprod0 : ∏ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < m), b j = 0 :=
      Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hb0
    linarith
  -- If m = 0, all a i = 0 so trivial.
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have ha0 : ∀ i : Fin d, a i = 0 := fun i => by
      have hnot : ¬ 0 < a i := by rw [hpos_iff, hm0]; exact Nat.not_lt_zero _
      exact le_antisymm (not_lt.mp hnot) (ha_nn i)
    simp only [ha0, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun i _ => hb_nn i
  -- For i.1 < m, let x_i = log (a i), y_i = log (b i). Partial sums satisfy ∑_{j < k} (y_j - x_j) ≥ 0.
  let a' : Fin m → ℝ := fun j => a ⟨j.1, lt_of_lt_of_le j.2 hm_le⟩
  let b' : Fin m → ℝ := fun j => b ⟨j.1, lt_of_lt_of_le j.2 hm_le⟩
  have ha'_pos : ∀ j : Fin m, 0 < a' j := fun j => (hpos_iff _).mpr j.2
  have hb'_pos : ∀ j : Fin m, 0 < b' j := fun j => hb_pos _ j.2
  have hsum_a : ∑ i : Fin d, a i = ∑ j : Fin m, a' j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => i.1 < m)]
    have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.1 < m), a i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hnot : ¬ 0 < a i := by rw [hpos_iff]; exact (Finset.mem_filter.mp hi).2
        exact le_antisymm (not_lt.mp hnot) (ha_nn i)
    rw [htail, add_zero]
    symm
    refine Finset.sum_bij (fun j _ => ⟨j.1, lt_of_lt_of_le j.2 hm_le⟩)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hsum_b : ∑ j : Fin m, b' j ≤ ∑ i : Fin d, b i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => i.1 < m)]
    have hhead : ∑ j : Fin m, b' j = ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < m), b i :=
      Finset.sum_bij (fun j _ => ⟨j.1, lt_of_lt_of_le j.2 hm_le⟩)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hhead]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.1 < m)) => hb_nn i]
  -- Partial sums of log(b' j) - log(a' j) are nonnegative for every k ≤ m.
  have hlog_psum : ∀ k ≤ m, 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < k),
      (Real.log (b' j) - Real.log (a' j)) := by
    intro k hk
    have hpa : ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < k), a' j =
        ∏ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < k), a i :=
      Finset.prod_bij (fun j _ => ⟨j.1, lt_of_lt_of_le j.2 hm_le⟩)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi => ⟨⟨i.1, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
        (fun _ _ => rfl)
    have hpb : ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < k), b' j =
        ∏ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < k), b i :=
      Finset.prod_bij (fun j _ => ⟨j.1, lt_of_lt_of_le j.2 hm_le⟩)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi => ⟨⟨i.1, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
        (fun _ _ => rfl)
    have hle := hprod k (le_trans hk hm_le)
    rw [← hpa, ← hpb] at hle
    have hpa_pos : 0 < ∏ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < k), a' j :=
      Finset.prod_pos fun j _ => ha'_pos j
    rw [Finset.sum_sub_distrib, ← Real.log_prod (fun j _ => (hb'_pos j).ne'),
      ← Real.log_prod (fun j _ => (ha'_pos j).ne'), sub_nonneg]
    exact Real.log_le_log hpa_pos hle
  -- By exp(y) - exp(x) ≥ exp(x) * (y - x), b' j - a' j ≥ a' j * (log(b' j) - log(a' j)).
  have hconv : ∀ j : Fin m, a' j * (Real.log (b' j) - Real.log (a' j)) ≤ b' j - a' j := by
    intro j
    have h1 := Real.add_one_le_exp (Real.log (b' j) - Real.log (a' j))
    rw [Real.exp_sub, Real.exp_log (hb'_pos j), Real.exp_log (ha'_pos j)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (ha'_pos j).le
    rw [mul_div_cancel₀ _ (ha'_pos j).ne'] at h2
    linarith
  -- Abel summation: ∑_{j=0}^{m-1} a' j * d_j ≥ 0 since a' is antitone, positive, and partial sums ≥ 0!
  let δ : Fin m → ℝ := fun j => Real.log (b' j) - Real.log (a' j)
  let S : ℕ → ℝ := fun k => ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < k), δ j
  have hS_step : ∀ j : Fin m, δ j = S (j.1 + 1) - S j.1 := by
    intro j
    have hsub : Finset.univ.filter (fun i : Fin m => i.1 < j.1 + 1) =
        insert j (Finset.univ.filter (fun i : Fin m => i.1 < j.1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt hlt
    have hnotmem : j ∉ Finset.univ.filter (fun i : Fin m => i.1 < j.1) := by simp
    simp only [S, hsub, Finset.sum_insert hnotmem]
    ring
  have habel : 0 ≤ ∑ j : Fin m, a' j * δ j := by
    -- Prove by induction on n ≤ m that ∑_{j < n} a' j * δ j ≥ a' ⟨n-1⟩ * S n (for n ≥ 1).
    suffices ∀ n (hn : 0 < n) (hnm : n ≤ m),
        a' ⟨n - 1, by omega⟩ * S n ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < n), a' j * δ j by
      have hm_eq : Finset.univ.filter (fun j : Fin m => j.1 < m) = Finset.univ := by
        ext j; simp [j.2]
      have h := this m hm_pos le_rfl
      rw [hm_eq] at h
      exact le_trans (mul_nonneg (ha'_pos _).le (hlog_psum m le_rfl)) h
    intro n hn hnm
    induction n with
    | zero => exact absurd hn (lt_irrefl 0)
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hfilt : Finset.univ.filter (fun j : Fin m => j.1 < 1) = {⟨0, hm_pos⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        simp only [S, hfilt, Finset.sum_singleton, Nat.sub_self, le_rfl]
      · have hkm : k ≤ m := Nat.le_of_succ_le hnm
        have ih' := ih hk_pos hkm
        let jk : Fin m := ⟨k, hnm⟩
        have hfilt : Finset.univ.filter (fun j : Fin m => j.1 < k + 1) =
            insert jk (Finset.univ.filter (fun j : Fin m => j.1 < k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jk]
          constructor
          · intro hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · exact Or.inr hlt
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | hlt); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt hlt
        have hnotmem : jk ∉ Finset.univ.filter (fun j : Fin m => j.1 < k) := by simp [jk]
        rw [hfilt, Finset.sum_insert hnotmem]
        have hstep : δ jk = S (k + 1) - S k := hS_step jk
        have hanti : a' jk ≤ a' ⟨k - 1, by omega⟩ := ha_anti (by show k - 1 ≤ k; omega)
        have hSk : 0 ≤ S k := hlog_psum k hkm
        have hdiff : 0 ≤ (a' ⟨k - 1, by omega⟩ - a' jk) * S k :=
          mul_nonneg (sub_nonneg.mpr hanti) hSk
        simp only [Nat.add_sub_cancel]
        change a' jk * S (k + 1) ≤ a' jk * δ jk + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < k), a' j * δ j
        rw [hstep]
        linarith
  have hsum_ab : ∑ j : Fin m, a' j ≤ ∑ j : Fin m, b' j := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ => hconv j
    rw [Finset.sum_sub_distrib] at h1
    linarith
  linarith [hsum_a, hsum_b, hsum_ab]

/-! ### 2. `λ_max(Y^{t/2} X^t Y^{t/2}) ≤ λ_max(Y^{1/2} X Y^{1/2})^t` via Löwner-Heinz -/

/-- Helper: two Hermitian matrices with equal real quadratic forms are equal. -/
lemma eq_of_quadForm_eq {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hquad : ∀ u : Fin d → ℂ, (star u ⬝ᵥ (A *ᵥ u)).re = (star u ⬝ᵥ (B *ᵥ u)).re) :
    A = B := by
  have him : ∀ {M : Matrix (Fin d) (Fin d) ℂ}, M.IsHermitian → ∀ u, (star u ⬝ᵥ (M *ᵥ u)).im = 0 := by
    intro M hM u
    have hconj : star (star u ⬝ᵥ (M *ᵥ u)) = star u ⬝ᵥ (M *ᵥ u) := by
      have h1 : star (star u ⬝ᵥ (M *ᵥ u)) = star (M *ᵥ u) ⬝ᵥ u := by
        simp [dotProduct, star_sum, star_mul, mul_comm]
      rw [h1, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hM.eq]
    have hre : (star u ⬝ᵥ (M *ᵥ u)).im = -(star u ⬝ᵥ (M *ᵥ u)).im := by
      have := congrArg Complex.im hconj
      simpa [Complex.star_def] using this.symm
    linarith
  apply le_antisymm
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hB.sub hA, fun u => ?_⟩
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.nonneg_iff]
    exact ⟨by simp [hquad u], by simp [him hA u, him hB u]⟩
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hA.sub hB, fun u => ?_⟩
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.nonneg_iff]
    exact ⟨by simp [hquad u], by simp [him hA u, him hB u]⟩

/-- Scalar homogeneity of `matRpow` for `t ∈ (0, 1)`: `(c • A)^t = c^t • A^t` for `A ≥ 0, c > 0`. -/
lemma matRpow_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef)
    {c t : ℝ} (hc : 0 < c) (ht0 : 0 < t) (ht1 : t < 1) :
    matRpow ((c : ℂ) • A) t = ((c ^ t : ℝ) : ℂ) • matRpow A t := by
  refine eq_of_quadForm_eq (matRpow_isHermitian _ t)
    (posSemidef_smul_real (matRpow_posSemidef A t) (Real.rpow_nonneg hc.le t)).isHermitian fun u => ?_
  have hCpos : 0 < betaConst t := betaConst_pos ht0 ht1
  suffices h : betaConst t * (star u ⬝ᵥ (matRpow ((c : ℂ) • A) t *ᵥ u)).re =
      betaConst t * (star u ⬝ᵥ ((((c ^ t : ℝ) : ℂ) • matRpow A t) *ᵥ u)).re by nlinarith
  rw [← (matRpow_quadForm_integral (posSemidef_smul_real hA hc.le) ht0 ht1 u).2]
  have hR_re : (star u ⬝ᵥ ((((c ^ t : ℝ) : ℂ) • matRpow A t) *ᵥ u)).re =
      c ^ t * (star u ⬝ᵥ (matRpow A t *ᵥ u)).re := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hR_re, mul_left_comm, ← (matRpow_quadForm_integral hA ht0 ht1 u).2]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun lam : ℝ => ((star u ⬝ᵥ u).re -
      lam * (star u ⬝ᵥ (matRpow ((c : ℂ) • A + (lam : ℂ) • 1) (-1) *ᵥ u)).re) * lam ^ (t - 1))
    (0 : ℝ) hc
  simp only [mul_zero] at hsub
  have hinv_smul : ∀ s > (0 : ℝ),
      matRpow ((c : ℂ) • A + ((c * s : ℝ) : ℂ) • 1) (-1) =
      ((c⁻¹ : ℝ) : ℂ) • matRpow (A + (s : ℂ) • 1) (-1) := by
    intro s hs
    have hpd1 : ((c : ℂ) • A + ((c * s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
      posSemidef_add_posDef (posSemidef_smul_real hA hc.le) (posDef_smul_one (mul_pos hc hs))
    have hpd2 : (A + (s : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
      posSemidef_add_posDef hA (posDef_smul_one hs)
    have hfac : (c : ℂ) • A + ((c * s : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        (c : ℂ) • (A + (s : ℂ) • 1) := by
      rw [smul_add, smul_smul, Complex.ofReal_mul]
    have hprod : ((c : ℂ) • A + ((c * s : ℝ) : ℂ) • 1) *
        (((c⁻¹ : ℝ) : ℂ) • matRpow (A + (s : ℂ) • 1) (-1)) = 1 := by
      rw [hfac, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul, matRpow_mul_neg_one hpd2]
    calc matRpow ((c : ℂ) • A + ((c * s : ℝ) : ℂ) • 1) (-1)
        = matRpow ((c : ℂ) • A + ((c * s : ℝ) : ℂ) • 1) (-1) * 1 := (Matrix.mul_one _).symm
      _ = matRpow ((c : ℂ) • A + ((c * s : ℝ) : ℂ) • 1) (-1) *
          (((c : ℂ) • A + ((c * s : ℝ) : ℂ) • 1) *
            (((c⁻¹ : ℝ) : ℂ) • matRpow (A + (s : ℂ) • 1) (-1))) := by rw [hprod]
      _ = (matRpow ((c : ℂ) • A + ((c * s : ℝ) : ℂ) • 1) (-1) *
            ((c : ℂ) • A + ((c * s : ℝ) : ℂ) • 1)) *
          (((c⁻¹ : ℝ) : ℂ) • matRpow (A + (s : ℂ) • 1) (-1)) := (Matrix.mul_assoc _ _ _).symm
      _ = ((c⁻¹ : ℝ) : ℂ) • matRpow (A + (s : ℂ) • 1) (-1) := by
          rw [matRpow_neg_one_mul hpd1, Matrix.one_mul]
  have hfun : ∀ s ∈ Set.Ioi (0 : ℝ),
      ((star u ⬝ᵥ u).re - (c * s) * (star u ⬝ᵥ (matRpow ((c : ℂ) • A + ((c * s : ℝ) : ℂ) • 1) (-1) *ᵥ u)).re) *
        (c * s) ^ (t - 1) =
      c ^ (t - 1) * (((star u ⬝ᵥ u).re - s * (star u ⬝ᵥ (matRpow (A + (s : ℂ) • 1) (-1) *ᵥ u)).re) * s ^ (t - 1)) := by
    intro s hs
    have hs0 : 0 < s := hs
    rw [hinv_smul s hs0, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Real.mul_rpow hc.le hs0.le]
    have hcc : c * s * (c⁻¹ * (star u ⬝ᵥ (matRpow (A + (s : ℂ) • 1) (-1) *ᵥ u)).re) =
        s * (star u ⬝ᵥ (matRpow (A + (s : ℂ) • 1) (-1) *ᵥ u)).re := by
      field_simp [hc.ne']
    rw [hcc]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfun,
    MeasureTheory.integral_const_mul] at hsub
  have hmul := congrArg (c * ·) hsub
  simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
  have hcpow : c * c ^ (t - 1) = c ^ t := by
    calc c * c ^ (t - 1) = c ^ (1 : ℝ) * c ^ (t - 1) := by rw [Real.rpow_one]
      _ = c ^ (1 + (t - 1)) := (Real.rpow_add hc 1 (t - 1)).symm
      _ = c ^ t := by ring_nf
  rw [hcpow] at hmul
  exact hmul.symm

/-- `(Y⁻¹)^t = Y^(-t)` for `Y > 0` and `t ∈ (0, 1)`. -/
lemma matRpow_neg_one_rpow {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y.PosDef)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    matRpow (matRpow Y (-1)) t = matRpow Y (-t) := by
  classical
  refine eq_of_quadForm_eq (matRpow_isHermitian _ t) (matRpow_isHermitian Y (-t)) fun u => ?_
  have hCpos : 0 < betaConst t := betaConst_pos ht0 ht1
  suffices h : betaConst t * (star u ⬝ᵥ (matRpow (matRpow Y (-1)) t *ᵥ u)).re =
      betaConst t * (star u ⬝ᵥ (matRpow Y (-t) *ᵥ u)).re by nlinarith
  rw [← (matRpow_quadForm_integral (matRpow_posSemidef Y (-1)) ht0 ht1 u).2]
  set U : Matrix (Fin d) (Fin d) ℂ := ↑hY.isHermitian.eigenvectorUnitary
  set v : Fin d → ℂ := star U *ᵥ u
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hY.isHermitian.eigenvectorUnitary
  have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hY.isHermitian.eigenvectorUnitary
  have hinv_eq : ∀ lam > (0 : ℝ),
      matRpow (matRpow Y (-1) + (lam : ℂ) • 1) (-1) =
        U * Matrix.diagonal (fun i => ((((hY.isHermitian.eigenvalues i)⁻¹ + lam)⁻¹ : ℝ) : ℂ)) * star U := by
    intro lam hlam
    have hpd : (matRpow Y (-1) + (lam : ℂ) • 1).PosDef :=
      posSemidef_add_posDef (matRpow_posSemidef Y (-1)) (posDef_smul_one hlam)
    set D₁ : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.diagonal (fun i => (((hY.isHermitian.eigenvalues i)⁻¹ + lam : ℝ) : ℂ))
    set D₂ : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.diagonal (fun i => ((((hY.isHermitian.eigenvalues i)⁻¹ + lam)⁻¹ : ℝ) : ℂ))
    have hYinv_spec : matRpow Y (-1) + (lam : ℂ) • 1 = U * D₁ * star U := by
      set D0 : Matrix (Fin d) (Fin d) ℂ :=
        Matrix.diagonal (fun i => ((if hY.isHermitian.eigenvalues i ≤ 0 then 0 else (hY.isHermitian.eigenvalues i) ^ (-1 : ℝ) : ℝ) : ℂ))
      have hYinv : matRpow Y (-1) = U * D0 * star U := by
        simp only [matRpow, hY.isHermitian, ↓reduceDIte, U, D0]
      rw [hYinv]
      calc U * D0 * star U + (lam : ℂ) • 1
          = U * D0 * star U + U * ((lam : ℂ) • 1) * star U := by
              congr 1
              calc (lam : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
                  = (lam : ℂ) • (U * star U) := by rw [← hUUstar]
                _ = ((lam : ℂ) • U) * star U := (Matrix.smul_mul _ _ _).symm
                _ = (U * ((lam : ℂ) • 1)) * star U := by rw [Matrix.mul_smul, Matrix.mul_one]
        _ = U * (D0 + (lam : ℂ) • 1) * star U := by rw [← Matrix.add_mul, ← Matrix.mul_add]
        _ = U * D₁ * star U := by
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij
                have hi : 0 < hY.isHermitian.eigenvalues i := hY.eigenvalues_pos i
                simp only [D0, D₁, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
                  Matrix.one_apply_eq, smul_eq_mul, mul_one, not_le.mpr hi, ↓reduceIte,
                  Real.rpow_neg_one, Complex.ofReal_add]
              · simp only [D0, D₁, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply,
                  Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, add_zero]
    have hD12 : D₁ * D₂ = 1 := by
      simp only [D₁, D₂, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]; congr 1; ext i
      have hpos : 0 < (hY.isHermitian.eigenvalues i)⁻¹ + lam :=
        add_pos (inv_pos.mpr (hY.eigenvalues_pos i)) hlam
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
    have hprod : (matRpow Y (-1) + (lam : ℂ) • 1) * (U * D₂ * star U) = 1 := by
      rw [hYinv_spec]
      calc (U * D₁ * star U) * (U * D₂ * star U)
          = U * (D₁ * (star U * U) * D₂) * star U := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUstarU, Matrix.mul_one, hD12, Matrix.mul_one, hUUstar]
    calc matRpow (matRpow Y (-1) + (lam : ℂ) • 1) (-1)
        = matRpow (matRpow Y (-1) + (lam : ℂ) • 1) (-1) * 1 := (Matrix.mul_one _).symm
      _ = matRpow (matRpow Y (-1) + (lam : ℂ) • 1) (-1) *
          ((matRpow Y (-1) + (lam : ℂ) • 1) * (U * D₂ * star U)) := by rw [hprod]
      _ = (matRpow (matRpow Y (-1) + (lam : ℂ) • 1) (-1) *
            (matRpow Y (-1) + (lam : ℂ) • 1)) * (U * D₂ * star U) := (Matrix.mul_assoc _ _ _).symm
      _ = U * D₂ * star U := by rw [matRpow_neg_one_mul hpd, Matrix.one_mul]
  have hu_eq : (star u ⬝ᵥ u).re = ∑ i : Fin d, ‖v i‖ ^ 2 := by
    have h1 : star u ⬝ᵥ u = star v ⬝ᵥ v := by
      simp only [v]
      have hUU : (star U)ᴴ * star U = 1 := by
        change Uᴴᴴ * star U = 1; rw [Matrix.conjTranspose_conjTranspose]; exact hUUstar
      rw [star_mulVec_dotProduct_mulVec, hUU, Matrix.one_mulVec]
    rw [h1]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hfun : ∀ lam ∈ Set.Ioi (0 : ℝ),
      ((star u ⬝ᵥ u).re - lam * (star u ⬝ᵥ (matRpow (matRpow Y (-1) + (lam : ℂ) • 1) (-1) *ᵥ u)).re) *
        lam ^ (t - 1) =
      ∑ i : Fin d, ‖v i‖ ^ 2 *
        (((hY.isHermitian.eigenvalues i)⁻¹ / ((hY.isHermitian.eigenvalues i)⁻¹ + lam)) * lam ^ (t - 1)) := by
    intro lam hlam
    have hlam0 : 0 < lam := hlam
    have hinv_val : (star u ⬝ᵥ (matRpow (matRpow Y (-1) + (lam : ℂ) • 1) (-1) *ᵥ u)).re =
        ∑ i : Fin d, ‖v i‖ ^ 2 * ((hY.isHermitian.eigenvalues i)⁻¹ + lam)⁻¹ := by
      rw [hinv_eq lam hlam0]
      have h1 : star u ⬝ᵥ ((U * Matrix.diagonal (fun i =>
          ((((hY.isHermitian.eigenvalues i)⁻¹ + lam)⁻¹ : ℝ) : ℂ)) * star U) *ᵥ u) =
          star v ⬝ᵥ (Matrix.diagonal (fun i =>
          ((((hY.isHermitian.eigenvalues i)⁻¹ + lam)⁻¹ : ℝ) : ℂ)) *ᵥ v) := by
        simp only [v]
        rw [star_mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec]
        have hUU : (star U)ᴴ = U := Matrix.conjTranspose_conjTranspose U
        rw [hUU]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmul : star (v i) * (((((hY.isHermitian.eigenvalues i)⁻¹ + lam)⁻¹ : ℝ) : ℂ) * v i) =
          (((((hY.isHermitian.eigenvalues i)⁻¹ + lam)⁻¹ : ℝ) : ℂ)) * (v i * star (v i)) := by ring
      rw [hmul, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, mul_comm]
    rw [hu_eq, hinv_val, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpos : (hY.isHermitian.eigenvalues i)⁻¹ + lam ≠ 0 :=
      (add_pos (inv_pos.mpr (hY.eigenvalues_pos i)) hlam0).ne'
    field_simp [hpos]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfun,
    setIntegral_finset_sum Finset.univ (fun i _ =>
      (integrableOn_rpow_kernel ht0 ht1 (inv_nonneg.mpr (hY.eigenvalues_pos i).le)).const_mul _)]
  have hYnt_val : (star u ⬝ᵥ (matRpow Y (-t) *ᵥ u)).re =
      ∑ i : Fin d, ‖v i‖ ^ 2 * ((hY.isHermitian.eigenvalues i)⁻¹) ^ t := by
    simp only [matRpow, hY.isHermitian, ↓reduceDIte]
    have h1 : star u ⬝ᵥ ((U * Matrix.diagonal (fun i =>
        ((if hY.isHermitian.eigenvalues i ≤ 0 then 0 else (hY.isHermitian.eigenvalues i) ^ (-t) : ℝ) : ℂ)) * star U) *ᵥ u) =
        star v ⬝ᵥ (Matrix.diagonal (fun i =>
        ((if hY.isHermitian.eigenvalues i ≤ 0 then 0 else (hY.isHermitian.eigenvalues i) ^ (-t) : ℝ) : ℂ)) *ᵥ v) := by
      simp only [v]
      rw [star_mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec]
      have hUU : (star U)ᴴ = U := Matrix.conjTranspose_conjTranspose U
      rw [hUU]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : 0 < hY.isHermitian.eigenvalues i := hY.eigenvalues_pos i
    simp only [not_le.mpr hi, ↓reduceIte]
    have hmul : star (v i) * (((hY.isHermitian.eigenvalues i) ^ (-t) : ℝ) : ℂ) * v i =
        (((hY.isHermitian.eigenvalues i) ^ (-t) : ℝ) : ℂ) * (v i * star (v i)) := by ring
    rw [← mul_assoc, hmul, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, Real.inv_rpow hi.le, Real.rpow_neg hi.le, mul_comm]
  rw [hYnt_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_const_mul, rpow_integral_rep ht0 ht1 (inv_nonneg.mpr (hY.eigenvalues_pos i).le)]
  ring

/-- For `X ≥ 0`, `Y > 0`, `t ∈ (0, 1)`, and `M ≥ 0`:
if `Y^{1/2} X Y^{1/2} ≤ M • 1`, then `Y^{t/2} X^t Y^{t/2} ≤ M^t • 1`. -/
lemma rpow_conj_le_of_conj_le {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) {t M : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hM : 0 ≤ M)
    (hle : matRpow Y (1 / 2) * X * matRpow Y (1 / 2) ≤ (M : ℂ) • 1) :
    matRpow Y (t / 2) * matRpow X t * matRpow Y (t / 2) ≤ ((M ^ t : ℝ) : ℂ) • 1 := by
  set Ym := matRpow Y (-1 / 2)
  set Yp := matRpow Y (1 / 2)
  have hYhalf_h : Ymᴴ = Ym := matRpow_isHermitian Y (-1 / 2)
  have hYt_h : (matRpow Y (t / 2))ᴴ = matRpow Y (t / 2) := matRpow_isHermitian Y (t / 2)
  have hX_le : X ≤ (M : ℂ) • matRpow Y (-1) := by
    have hconj := hle.conjTranspose_mul_mul_same Ym
    rw [hYhalf_h] at hconj
    rw [Matrix.le_iff]
    have h1 : Ym * Yp = 1 := by
      rw [matRpow_add hY.isHermitian, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, matRpow_zero_mul hY]
    have h2 : Yp * Ym = 1 := by
      rw [matRpow_add hY.isHermitian, show (1 / 2 : ℝ) + (-1 / 2) = 0 by norm_num, matRpow_zero_mul hY]
    have h3 : Ym * Ym = matRpow Y (-1) := by
      rw [matRpow_add hY.isHermitian, show (-1 / 2 : ℝ) + (-1 / 2) = -1 by norm_num]
    have heq : Ym * ((M : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - Yp * X * Yp) * Ym =
        (M : ℂ) • matRpow Y (-1) - X := by
      calc Ym * ((M : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - Yp * X * Yp) * Ym
          = Ym * ((M : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) * Ym - Ym * (Yp * X * Yp) * Ym := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = (M : ℂ) • (Ym * Ym) - (Ym * Yp) * X * (Yp * Ym) := by
              rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
              simp only [Matrix.mul_assoc]
        _ = (M : ℂ) • matRpow Y (-1) - X := by rw [h3, h1, h2, Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at hconj
  have hMY_psd : ((M : ℂ) • matRpow Y (-1)).PosSemidef :=
    posSemidef_smul_real (matRpow_posSemidef Y (-1)) hM
  have hlh : matRpow X t ≤ matRpow ((M : ℂ) • matRpow Y (-1)) t :=
    loewner_heinz hX hMY_psd hX_le ht0 ht1
  have hMY_rpow : matRpow ((M : ℂ) • matRpow Y (-1)) t = ((M ^ t : ℝ) : ℂ) • matRpow Y (-t) := by
    rcases eq_or_lt_of_le hM with rfl | hM_pos
    · simp only [Complex.ofReal_zero, zero_smul, Real.zero_rpow ht0.ne']
      classical
      simp only [matRpow, Matrix.isHermitian_zero, ↓reduceDIte]
      have h0 : ∀ i : Fin d, (Matrix.isHermitian_zero (n := Fin d) (α := ℂ)).eigenvalues i = 0 :=
        congrFun ((Matrix.isHermitian_zero (n := Fin d) (α := ℂ)).eigenvalues_eq_zero_iff.mpr rfl)
      simp [h0]
    · rw [matRpow_smul (matRpow_posSemidef Y (-1)) hM_pos ht0 ht1,
        matRpow_neg_one_rpow hY ht0 ht1]
  rw [hMY_rpow] at hlh
  have hconj := hlh.conjTranspose_mul_mul_same (matRpow Y (t / 2))
  rw [hYt_h] at hconj
  rw [Matrix.le_iff]
  have heq : matRpow Y (t / 2) * (((M ^ t : ℝ) : ℂ) • matRpow Y (-t) - matRpow X t) * matRpow Y (t / 2) =
      ((M ^ t : ℝ) : ℂ) • 1 - matRpow Y (t / 2) * matRpow X t * matRpow Y (t / 2) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hprod : matRpow Y (t / 2) * matRpow Y (-t) * matRpow Y (t / 2) = 1 := by
      rw [matRpow_add hY.isHermitian, matRpow_add hY.isHermitian,
        show t / 2 + -t + t / 2 = 0 by ring, matRpow_zero_mul hY]
    rw [hprod]
  rwa [heq] at hconj

/-! ### 3. Compound Matrices, Cauchy-Binet, and Araki-Lieb-Thirring -/

/-- Index type for `k × k` minors of a `d × d` matrix: `k`-element subsets of `Fin d`. -/
abbrev MinorIdx (d k : ℕ) := {s : Finset (Fin d) // s.card = k}

/-- `k`-th compound matrix `C_k(A)`: `(I, J)` entry is `det (A.submatrix I J)`. -/
def compoundMat {d : ℕ} (k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (MinorIdx d k) (MinorIdx d k) ℂ :=
  Matrix.of fun I J =>
    (A.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det

lemma compoundMat_one {d : ℕ} (k : ℕ) :
    compoundMat k (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext I J
  simp only [compoundMat, Matrix.of_apply]
  by_cases hIJ : I = J
  · subst hIJ
    rw [Matrix.one_apply_eq]
    have hsub : (1 : Matrix (Fin d) (Fin d) ℂ).submatrix
        (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2) = 1 := by
      ext a b
      simp [Matrix.submatrix_apply, Matrix.one_apply, (I.1.orderEmbOfFin I.2).injective.eq_iff]
    rw [hsub, Matrix.det_one]
  · rw [Matrix.one_apply_ne hIJ]
    -- Since I.1 ≠ J.1 and |I.1| = |J.1|, there is some i ∈ I.1 \ J.1, giving a zero row.
    have hne : I.1 ≠ J.1 := fun h => hIJ (Subtype.ext h)
    have hex : ∃ a : Fin k, I.1.orderEmbOfFin I.2 a ∉ J.1 := by
      by_contra hall
      push Not at hall
      have hsub : I.1 ⊆ J.1 := fun x hx => by
        have hmem : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨a, rfl⟩ := hmem
        exact hall a
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2]))
    obtain ⟨a, ha⟩ := hex
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
    simp only [Matrix.submatrix_apply]
    have hne_ab : I.1.orderEmbOfFin I.2 a ≠ J.1.orderEmbOfFin J.2 b := fun heq =>
      ha (heq ▸ Finset.orderEmbOfFin_mem J.1 J.2 b)
    exact Matrix.one_apply_ne hne_ab

lemma compoundMat_conjTranspose {d : ℕ} (k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (compoundMat k A)ᴴ = compoundMat k Aᴴ := by
  ext I J
  simp only [compoundMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hsub : (Aᴴ).submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2) =
      (A.submatrix (J.1.orderEmbOfFin J.2) (I.1.orderEmbOfFin I.2))ᴴ := by
    ext a b; simp [Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  rw [hsub, Matrix.det_conjTranspose]

lemma compoundMat_diagonal {d : ℕ} (k : ℕ) (f : Fin d → ℂ) :
    compoundMat k (Matrix.diagonal f) = Matrix.diagonal (fun I : MinorIdx d k => ∏ i ∈ I.1, f i) := by
  ext I J
  simp only [compoundMat, Matrix.of_apply]
  by_cases hIJ : I = J
  · subst hIJ
    rw [Matrix.diagonal_apply_eq]
    have hsub : (Matrix.diagonal f).submatrix (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2) =
        Matrix.diagonal (fun a : Fin k => f (I.1.orderEmbOfFin I.2 a)) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · have hne : I.1.orderEmbOfFin I.2 a ≠ I.1.orderEmbOfFin I.2 b :=
          fun h => hab ((I.1.orderEmbOfFin I.2).injective h)
        simp [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hab]
    rw [hsub, Matrix.det_diagonal]
    refine Finset.prod_bij (fun a _ => I.1.orderEmbOfFin I.2 a)
      (fun a _ => Finset.orderEmbOfFin_mem I.1 I.2 a)
      (fun a₁ _ a₂ _ h => (I.1.orderEmbOfFin I.2).injective h)
      (fun x hx => by
        have : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨a, rfl⟩ := this; exact ⟨a, Finset.mem_univ a, rfl⟩)
      (fun _ _ => rfl)
  · rw [Matrix.diagonal_apply_ne _ hIJ]
    have hne : I.1 ≠ J.1 := fun h => hIJ (Subtype.ext h)
    have hex : ∃ a : Fin k, I.1.orderEmbOfFin I.2 a ∉ J.1 := by
      by_contra hall
      push Not at hall
      have hsub : I.1 ⊆ J.1 := fun x hx => by
        have hmem : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨a, rfl⟩ := hmem
        exact hall a
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2]))
    obtain ⟨a, ha⟩ := hex
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
    simp only [Matrix.submatrix_apply]
    have hne_ab : I.1.orderEmbOfFin I.2 a ≠ J.1.orderEmbOfFin J.2 b := fun heq =>
      ha (heq ▸ Finset.orderEmbOfFin_mem J.1 J.2 b)
    exact Matrix.diagonal_apply_ne _ hne_ab

/-- **Cauchy-Binet formula**: `compoundMat k (A * B) = compoundMat k A * compoundMat k B`. -/
theorem compoundMat_mul {d : ℕ} (k : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    compoundMat k (A * B) = compoundMat k A * compoundMat k B := by
  classical
  ext I J
  simp only [compoundMat, Matrix.mul_apply, Matrix.of_apply]
  set r : Fin k ↪o Fin d := I.1.orderEmbOfFin I.2
  set c : Fin k ↪o Fin d := J.1.orderEmbOfFin J.2
  -- Expand det ((A * B).submatrix r c) = ∑ f : Fin k → Fin d, (∏ i, A (r i) (f i)) * det (B (f ·) (c ·)).
  have hexp : ((A * B).submatrix r c).det =
      ∑ f : Fin k → Fin d, (∏ i : Fin k, A (r i) (f i)) *
        (Matrix.of fun i j : Fin k => B (f i) (c j)).det := by
    rw [← Matrix.det_transpose ((A * B).submatrix r c), Matrix.det_apply']
    have hprodT : ∀ σ : Equiv.Perm (Fin k),
        ∏ i : Fin k, ((A * B).submatrix r c)ᵀ (σ i) i =
        ∑ f : Fin k → Fin d, ∏ i : Fin k, (A (r i) (f i) * B (f i) (c (σ i))) := by
      intro σ
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      rw [Fintype.prod_sum]
    simp_rw [hprodT, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Matrix.det_transpose (Matrix.of fun i j : Fin k => B (f i) (c j)), Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, Finset.prod_mul_distrib]
    ring
  rw [hexp]
  -- Drop non-injective f (their determinant vanishes because two rows are equal).
  have hnoninj : ∑ f : Fin k → Fin d, (∏ i : Fin k, A (r i) (f i)) *
        (Matrix.of fun i j : Fin k => B (f i) (c j)).det =
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin d => Function.Injective f),
        (∏ i : Fin k, A (r i) (f i)) * (Matrix.of fun i j : Fin k => B (f i) (c j)).det := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
    have hnot : ¬ Function.Injective f := by simpa using hf
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨i₁, i₂, heq, hne⟩ := hnot
    have hdet0 : (Matrix.of fun i j : Fin k => B (f i) (c j)).det = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun j => by simp [heq])
    simp [hdet0]
  rw [hnoninj]
  -- Reindex injective f : Fin k → Fin d by (K : MinorIdx d k, τ : Equiv.Perm (Fin k)) via f = K ∘ τ!
  have hbij : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin d => Function.Injective f),
        (∏ i : Fin k, A (r i) (f i)) * (Matrix.of fun i j : Fin k => B (f i) (c j)).det =
      ∑ p : MinorIdx d k × Equiv.Perm (Fin k),
        (∏ i : Fin k, A (r i) (p.1.1.orderEmbOfFin p.1.2 (p.2 i))) *
        (Matrix.of fun i j : Fin k => B (p.1.1.orderEmbOfFin p.1.2 (p.2 i)) (c j)).det := by
    symm
    refine Finset.sum_bij
      (fun (p : MinorIdx d k × Equiv.Perm (Fin k)) _ => fun i => p.1.1.orderEmbOfFin p.1.2 (p.2 i))
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (p.1.1.orderEmbOfFin p.1.2).injective.comp p.2.injective⟩)
      (fun p₁ _ p₂ _ heq => ?_)
      (fun f hf => ?_)
      (fun _ _ => rfl)
    · -- Injectivity of (K, τ) ↦ K ∘ τ:
      have hset : p₁.1.1 = p₂.1.1 := by
        have h1 : Set.range (fun i => p₁.1.1.orderEmbOfFin p₁.1.2 (p₁.2 i)) = (p₁.1.1 : Set (Fin d)) := by
          change Set.range (⇑(p₁.1.1.orderEmbOfFin p₁.1.2) ∘ ⇑p₁.2) = (p₁.1.1 : Set (Fin d))
          rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Finset.range_orderEmbOfFin]
        have h2 : Set.range (fun i => p₂.1.1.orderEmbOfFin p₂.1.2 (p₂.2 i)) = (p₂.1.1 : Set (Fin d)) := by
          change Set.range (⇑(p₂.1.1.orderEmbOfFin p₂.1.2) ∘ ⇑p₂.2) = (p₂.1.1 : Set (Fin d))
          rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Finset.range_orderEmbOfFin]
        exact Finset.coe_injective (by rw [← h1, ← h2, heq])
      have hK : p₁.1 = p₂.1 := Subtype.ext hset
      have hτ : p₁.2 = p₂.2 := by
        rcases p₁ with ⟨K₁, τ₁⟩; rcases p₂ with ⟨K₂, τ₂⟩
        dsimp only at hK heq ⊢
        subst hK
        ext i
        exact congrArg Fin.val ((K₁.1.orderEmbOfFin K₁.2).injective (congrFun heq i))
      exact Prod.ext hK hτ
    · -- Surjectivity: given injective f, let K = image f, τ = (orderEmbOfFin)⁻¹ ∘ f!
      have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
      let sK : Finset (Fin d) := Finset.univ.image f
      have hsK : sK.card = k := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      let K : MinorIdx d k := ⟨sK, hsK⟩
      have hmem : ∀ i : Fin k, ∃ j : Fin k, K.1.orderEmbOfFin K.2 j = f i := fun i => by
        have : f i ∈ Set.range (K.1.orderEmbOfFin K.2) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_image_of_mem f (Finset.mem_univ i)
        exact this
      choose g hg using hmem
      have hginj : Function.Injective g := fun i₁ i₂ h => hfinj (by rw [← hg i₁, ← hg i₂, h])
      let τ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      exact ⟨(K, τ), Finset.mem_univ _, funext fun i => hg i⟩
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ => ?_
  -- Pull τ out of det (B (K (τ i)) (c j)) = sign(τ) * det (B (K i) (c j))!
  have hperm : ∀ τ : Equiv.Perm (Fin k),
      (Matrix.of fun i j : Fin k => B (K.1.orderEmbOfFin K.2 (τ i)) (c j)).det =
      (Equiv.Perm.sign τ : ℂ) * (B.submatrix (K.1.orderEmbOfFin K.2) c).det := by
    intro τ
    have heq : (Matrix.of fun i j : Fin k => B (K.1.orderEmbOfFin K.2 (τ i)) (c j)) =
        (B.submatrix (K.1.orderEmbOfFin K.2) c).submatrix τ id := by
      ext i j; rfl
    rw [heq, Matrix.det_permute]
  simp_rw [hperm]
  conv_rhs =>
    rw [← Matrix.det_transpose (A.submatrix r (K.1.orderEmbOfFin K.2)), Matrix.det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
  ring

/-- **Araki-Lieb-Thirring inequality** for `X ≥ 0`, `Y > 0`, and `t ∈ (0, 1)`:
`Tr((Y^{t/2} X^t Y^{t/2})^{1/t}) ≤ Tr(Y^{1/2} X Y^{1/2}) = trReal Y X`. -/
theorem araki_lieb_thirring {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (matRpow (matRpow Y (t / 2) * matRpow X t * matRpow Y (t / 2)) (1 / t)).trace.re ≤
      trReal Y X := by
  classical
  set A := matRpow Y (t / 2) * matRpow X t * matRpow Y (t / 2)
  set B := matRpow Y (1 / 2) * X * matRpow Y (1 / 2)
  have hA_psd : A.PosSemidef := by
    have h1 := (matRpow_posSemidef X t).conjTranspose_mul_mul_same (matRpow Y (t / 2))
    rwa [(matRpow_isHermitian Y (t / 2)).eq] at h1
  have hB_psd : B.PosSemidef := by
    have h1 := hX.conjTranspose_mul_mul_same (matRpow Y (1 / 2))
    rwa [(matRpow_isHermitian Y (1 / 2)).eq] at h1
  -- First note trReal Y X = B.trace.re!
  have hB_tr : B.trace.re = trReal Y X := by
    have hYhalf : matRpow Y (1 / 2) * matRpow Y (1 / 2) = Y := by
      rw [matRpow_add hY.isHermitian, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, matRpow_one hY.posSemidef]
    unfold trReal
    congr 1
    calc B.trace = (matRpow Y (1 / 2) * matRpow Y (1 / 2) * X).trace := by
          simp only [B]; rw [Matrix.trace_mul_cycle]
      _ = (Y * X).trace := by rw [hYhalf]
  rw [← hB_tr]
  -- Sort eigenvalues of A and B in decreasing order.
  obtain ⟨eA, hAe⟩ := exists_antitone_equiv hA_psd.isHermitian.eigenvalues
  obtain ⟨eB, hBe⟩ := exists_antitone_equiv hB_psd.isHermitian.eigenvalues
  let a : Fin d → ℝ := fun i => (hA_psd.isHermitian.eigenvalues (eA i)) ^ (1 / t)
  let b : Fin d → ℝ := fun i => hB_psd.isHermitian.eigenvalues (eB i)
  have ha_nn : ∀ i, 0 ≤ a i := fun i => Real.rpow_nonneg (hA_psd.eigenvalues_nonneg _) _
  have hb_nn : ∀ i, 0 ≤ b i := fun i => hB_psd.eigenvalues_nonneg _
  have ha_anti : Antitone a := fun i j hij =>
    Real.rpow_le_rpow (hA_psd.eigenvalues_nonneg _) (hAe hij) (div_nonneg zero_le_one ht0.le)
  -- Express Tr(A^(1/t)) = ∑ a_i and Tr(B) = ∑ b_i.
  have htrA : (matRpow A (1 / t)).trace.re = ∑ i : Fin d, a i := by
    simp only [matRpow, hA_psd.isHermitian, ↓reduceDIte]
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self hA_psd.isHermitian.eigenvectorUnitary,
      Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum, ← Equiv.sum_comp eA]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_re]
    split_ifs with hle
    · simp only [a]
      rw [le_antisymm hle (hA_psd.eigenvalues_nonneg _), Real.zero_rpow (one_div_ne_zero ht0.ne')]
    · rfl
  have htrB : B.trace.re = ∑ i : Fin d, b i := by
    rw [hB_psd.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum, ← Equiv.sum_comp eB]
    refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  rw [htrA, htrB]
  -- Apply weyl_log_majorization! For each k ≤ d, prove ∏_{i < k} a_i ≤ ∏_{i < k} b_i via compoundMat k!
  refine weyl_log_majorization ha_nn hb_nn ha_anti hBe fun k hk => ?_
  -- Reindex MinorIdx d k by Fin N where N = Fintype.card (MinorIdx d k).
  let N := Fintype.card (MinorIdx d k)
  let eqv : Fin N ≃ MinorIdx d k := (Fintype.equivFin (MinorIdx d k)).symm
  let C : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin N) (Fin N) ℂ :=
    fun M => (compoundMat k M).submatrix eqv eqv
  have hC_mul : ∀ M₁ M₂, C (M₁ * M₂) = C M₁ * C M₂ := fun M₁ M₂ => by
    ext i j
    simp only [C, Matrix.submatrix_apply, Matrix.mul_apply, compoundMat_mul]
    exact (Equiv.sum_comp eqv (fun K => compoundMat k M₁ (eqv i) K * compoundMat k M₂ K (eqv j))).symm
  have hC_one : C 1 = 1 := by
    ext i j
    simp [C, compoundMat_one, Matrix.one_apply, eqv.injective.eq_iff]
  have hC_star : ∀ M, star (C M) = C (star M) := fun M => by
    change (C M)ᴴ = C Mᴴ
    ext i j
    simp only [C, Matrix.conjTranspose_apply, Matrix.submatrix_apply, ← compoundMat_conjTranspose]
  have hC_diag : ∀ f : Fin d → ℂ, C (Matrix.diagonal f) =
      Matrix.diagonal (fun i : Fin N => ∏ l ∈ (eqv i).1, f l) := fun f => by
    ext i j
    simp [C, compoundMat_diagonal, Matrix.diagonal_apply, eqv.injective.eq_iff]
  -- Helper: if M = U * diag(μ) * star U with U unitary, then C(M) = C(U) * diag(∏_{l ∈ I} μ_l) * star(C(U))
  -- and C(U) is unitary!
  have hC_unitary : ∀ {U : Matrix (Fin d) (Fin d) ℂ}, U * star U = 1 → star U * U = 1 →
      C U * star (C U) = 1 ∧ star (C U) * C U = 1 := by
    intro U h1 h2
    have hst : star (C U) = C (star U) := hC_star U
    rw [hst, ← hC_mul, ← hC_mul, h1, h2, hC_one]
    exact ⟨rfl, rfl⟩
  -- Helper: for any M.PosSemidef, C(M).PosSemidef and for s ∈ ℝ (with s > 0 or M.PosDef),
  -- C(matRpow M s) = matRpow (C M) s!
  -- Actually, we only need:
  -- (a) C(X).PosSemidef, C(Y).PosDef
  -- (b) C(matRpow Y s) = matRpow (C Y) s (for s = 1/2 and t/2)
  -- (c) C(matRpow X t) = matRpow (C X) t
  -- (d) C(B) ≤ M_k • 1 where M_k = ∏_{i < k} b_i
  -- (e) M_k^t ≥ ∏_{i < k} (λ_i↓(A)) from C(A) ≤ M_k^t • 1!
  have hC_psd : ∀ {M : Matrix (Fin d) (Fin d) ℂ}, M.PosSemidef → (C M).PosSemidef := by
    intro M hM
    set S := matRpow M (1 / 2)
    have hSh : Sᴴ = S := matRpow_isHermitian M (1 / 2)
    have hM_eq : M = star S * S := by
      change M = Sᴴ * S
      rw [hSh, matRpow_add hM.isHermitian, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, matRpow_one hM]
    rw [hM_eq, hC_mul, ← hC_star]
    exact Matrix.posSemidef_conjTranspose_mul_self (C S)
  have hC_pd : (C Y).PosDef := by
    set U : Matrix (Fin d) (Fin d) ℂ := ↑hY.isHermitian.eigenvectorUnitary
    have hU := hC_unitary (Unitary.coe_mul_star_self hY.isHermitian.eigenvectorUnitary)
      (Unitary.coe_star_mul_self hY.isHermitian.eigenvectorUnitary)
    have hYspec : Y = U * Matrix.diagonal (fun i => (hY.isHermitian.eigenvalues i : ℂ)) * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hY.isHermitian.spectral_theorem
    have hCY : C Y = C U * Matrix.diagonal (fun i : Fin N =>
        ((∏ l ∈ (eqv i).1, hY.isHermitian.eigenvalues l : ℝ) : ℂ)) * star (C U) := by
      conv_lhs => rw [hYspec]
      rw [hC_mul, hC_mul, hC_diag, ← hC_star]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [Complex.ofReal_prod]
      · simp [hij]
    have hdiag_pd : (Matrix.diagonal (fun i : Fin N =>
        ((∏ l ∈ (eqv i).1, hY.isHermitian.eigenvalues l : ℝ) : ℂ))).PosDef := by
      rw [Matrix.posDef_diagonal_iff]
      intro i
      exact Complex.pos_iff.mpr ⟨by rw [Complex.ofReal_re]; exact Finset.prod_pos fun l _ => hY.eigenvalues_pos l, rfl⟩
    rw [hCY]
    set CU := C U
    set DY := Matrix.diagonal (fun i : Fin N =>
      ((∏ l ∈ (eqv i).1, hY.isHermitian.eigenvalues l : ℝ) : ℂ))
    have hCU1 : CU * star CU = 1 := hU.1
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(hdiag_pd.posSemidef.mul_mul_conjTranspose_same CU).isHermitian, fun v hv => ?_⟩
    have hv' : star CU *ᵥ v ≠ 0 := by
      intro h0
      have h1 : v = 0 := by
        calc v = (CU * star CU) *ᵥ v := by rw [hCU1, Matrix.one_mulVec]
          _ = CU *ᵥ (star CU *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      exact hv h1
    have hquad : star v ⬝ᵥ ((CU * DY * star CU) *ᵥ v) = star (star CU *ᵥ v) ⬝ᵥ (DY *ᵥ (star CU *ᵥ v)) := by
      rw [star_mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec]
      have hUU : (star CU)ᴴ = CU := Matrix.conjTranspose_conjTranspose CU
      rw [hUU]
    rw [hquad]
    exact hdiag_pd.dotProduct_mulVec_pos hv'
  -- Helper: C(matRpow M s) = matRpow (C M) s for M ≥ 0 and s ∈ (0, 1) (via uniqueness of positive s-th power!).
  have hC_rpow : ∀ {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1),
      C (matRpow M s) = matRpow (C M) s := by
    intro M hM s hs0 hs1
    set U : Matrix (Fin d) (Fin d) ℂ := ↑hM.isHermitian.eigenvectorUnitary
    have hU := hC_unitary (Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary)
      (Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary)
    have hMspec : M = U * Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hM.isHermitian.spectral_theorem
    have hCM_spec : C M = C U * Matrix.diagonal (fun i : Fin N =>
        ((∏ l ∈ (eqv i).1, hM.isHermitian.eigenvalues l : ℝ) : ℂ)) * star (C U) := by
      conv_lhs => rw [hMspec]
      rw [hC_mul, hC_mul, hC_diag, ← hC_star]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [Complex.ofReal_prod]
      · simp [hij]
    have hCMs_spec : C (matRpow M s) = C U * Matrix.diagonal (fun i : Fin N =>
        (((∏ l ∈ (eqv i).1, hM.isHermitian.eigenvalues l) ^ s : ℝ) : ℂ)) * star (C U) := by
      have hMs : matRpow M s = U * Matrix.diagonal (fun i => (((hM.isHermitian.eigenvalues i) ^ s : ℝ) : ℂ)) * star U := by
        simp only [matRpow, hM.isHermitian, ↓reduceDIte]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq]
          split_ifs with hle
          · rw [le_antisymm hle (hM.eigenvalues_nonneg i), Real.zero_rpow hs0.ne']
          · rfl
        · simp [hij]
      rw [hMs, hC_mul, hC_mul, hC_diag, ← hC_star]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_prod]
        congr 1
        exact (finset_prod_rpow (eqv i).1 hM.isHermitian.eigenvalues (fun l _ => hM.eigenvalues_nonneg l) s).symm
      · simp [hij]
    -- Now prove C(matRpow M s) = matRpow (C M) s via eq_of_quadForm_eq + matRpow_quadForm_integral!
    refine eq_of_quadForm_eq (hC_psd (matRpow_posSemidef M s)).isHermitian (matRpow_isHermitian (C M) s) fun u => ?_
    have hCpos : 0 < betaConst s := betaConst_pos hs0 hs1
    suffices h : betaConst s * (star u ⬝ᵥ (C (matRpow M s) *ᵥ u)).re =
        betaConst s * (star u ⬝ᵥ (matRpow (C M) s *ᵥ u)).re by nlinarith
    rw [← (matRpow_quadForm_integral (hC_psd hM) hs0 hs1 u).2]
    set v : Fin N → ℂ := star (C U) *ᵥ u
    let μ : Fin N → ℝ := fun i => ∏ l ∈ (eqv i).1, hM.isHermitian.eigenvalues l
    have hμ_nn : ∀ i, 0 ≤ μ i := fun i => Finset.prod_nonneg fun l _ => hM.eigenvalues_nonneg l
    have hinv_eq : ∀ lam > (0 : ℝ),
        matRpow (C M + (lam : ℂ) • 1) (-1) =
          C U * Matrix.diagonal (fun i => (((μ i + lam)⁻¹ : ℝ) : ℂ)) * star (C U) := by
      intro lam hlam
      have hpd := posSemidef_add_posDef (hC_psd hM) (posDef_smul_one hlam)
      set D₁ : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i => ((μ i + lam : ℝ) : ℂ))
      set D₂ : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i => (((μ i + lam)⁻¹ : ℝ) : ℂ))
      have hspec : C M + (lam : ℂ) • 1 = C U * D₁ * star (C U) := by
        rw [hCM_spec]
        calc C U * Matrix.diagonal (fun i => (μ i : ℂ)) * star (C U) + (lam : ℂ) • 1
            = C U * Matrix.diagonal (fun i => (μ i : ℂ)) * star (C U) + C U * ((lam : ℂ) • 1) * star (C U) := by
                congr 1
                calc (lam : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
                    = (lam : ℂ) • (C U * star (C U)) := by rw [hU.1]
                  _ = ((lam : ℂ) • C U) * star (C U) := (Matrix.smul_mul _ _ _).symm
                  _ = (C U * ((lam : ℂ) • 1)) * star (C U) := by rw [Matrix.mul_smul, Matrix.mul_one]
          _ = C U * (Matrix.diagonal (fun i => (μ i : ℂ)) + (lam : ℂ) • 1) * star (C U) := by
                rw [Matrix.mul_add, Matrix.add_mul]
          _ = C U * D₁ * star (C U) := by
                congr 2; ext i j
                by_cases hij : i = j
                · subst hij; simp [D₁]
                · simp [D₁, hij]
      have hD12 : D₁ * D₂ = 1 := by
        simp only [D₁, D₂, Matrix.diagonal_mul_diagonal]
        rw [← Matrix.diagonal_one]; congr 1; ext i
        have hpos : 0 < μ i + lam := add_pos_of_nonneg_of_pos (hμ_nn i) hlam
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
      have hprod : (C M + (lam : ℂ) • 1) * (C U * D₂ * star (C U)) = 1 := by
        rw [hspec]
        calc (C U * D₁ * star (C U)) * (C U * D₂ * star (C U))
            = C U * (D₁ * (star (C U) * C U) * D₂) * star (C U) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hU.2, Matrix.mul_one, hD12, Matrix.mul_one, hU.1]
      calc matRpow (C M + (lam : ℂ) • 1) (-1)
          = matRpow (C M + (lam : ℂ) • 1) (-1) * 1 := (Matrix.mul_one _).symm
        _ = matRpow (C M + (lam : ℂ) • 1) (-1) * ((C M + (lam : ℂ) • 1) * (C U * D₂ * star (C U))) := by rw [hprod]
        _ = (matRpow (C M + (lam : ℂ) • 1) (-1) * (C M + (lam : ℂ) • 1)) * (C U * D₂ * star (C U)) := (Matrix.mul_assoc _ _ _).symm
        _ = C U * D₂ * star (C U) := by rw [matRpow_neg_one_mul hpd, Matrix.one_mul]
    have hdiag_quad : ∀ g : Fin N → ℝ,
        (star u ⬝ᵥ ((C U * Matrix.diagonal (fun i => (g i : ℂ)) * star (C U)) *ᵥ u)).re =
        ∑ i : Fin N, ‖v i‖ ^ 2 * g i := by
      intro g
      have h1 : star u ⬝ᵥ ((C U * Matrix.diagonal (fun i => (g i : ℂ)) * star (C U)) *ᵥ u) =
          star v ⬝ᵥ (Matrix.diagonal (fun i => (g i : ℂ)) *ᵥ v) := by
        simp only [v]
        rw [star_mulVec_dotProduct_mulVec, Matrix.mulVec_mulVec]
        have hUU : (star (C U))ᴴ = C U := Matrix.conjTranspose_conjTranspose (C U)
        rw [hUU]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmul : star (v i) * ((g i : ℂ) * v i) = (g i : ℂ) * (v i * star (v i)) := by ring
      rw [hmul, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, mul_comm]
    have hu_eq : (star u ⬝ᵥ u).re = ∑ i : Fin N, ‖v i‖ ^ 2 := by
      have h1 : C U * Matrix.diagonal (fun _ : Fin N => ((1 : ℝ) : ℂ)) * star (C U) = 1 := by
        have hdiag1 : Matrix.diagonal (fun _ : Fin N => ((1 : ℝ) : ℂ)) = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Matrix.one_apply_eq]
          · simp [Matrix.one_apply_ne hij]
        rw [hdiag1, Matrix.mul_one, hU.1]
      have h2 := hdiag_quad (fun _ => 1)
      rw [h1, Matrix.one_mulVec] at h2
      simpa using h2
    have hfun : ∀ lam ∈ Set.Ioi (0 : ℝ),
        ((star u ⬝ᵥ u).re - lam * (star u ⬝ᵥ (matRpow (C M + (lam : ℂ) • 1) (-1) *ᵥ u)).re) * lam ^ (s - 1) =
        ∑ i : Fin N, ‖v i‖ ^ 2 * ((μ i / (μ i + lam)) * lam ^ (s - 1)) := by
      intro lam hlam
      have hlam0 : 0 < lam := hlam
      rw [hinv_eq lam hlam0, hdiag_quad, hu_eq, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpos : μ i + lam ≠ 0 := (add_pos_of_nonneg_of_pos (hμ_nn i) hlam0).ne'
      field_simp [hpos]; ring
    rw [hCMs_spec, hdiag_quad, Finset.mul_sum,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfun,
      setIntegral_finset_sum Finset.univ (fun i _ => (integrableOn_rpow_kernel hs0 hs1 (hμ_nn i)).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_const_mul, rpow_integral_rep hs0 hs1 (hμ_nn i)]
    ring
  -- Now bound C(B) ≤ M_k • 1 where M_k = ∏_{i < k} b_i!
  set M_k : ℝ := ∏ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < k), b i
  have hMk_nn : 0 ≤ M_k := Finset.prod_nonneg fun i _ => hb_nn i
  have hCB_le : C B ≤ (M_k : ℂ) • 1 := by
    -- Every eigenvalue of C(B) is ∏_{l ∈ I} λ_l(B) for |I| = k, which is ≤ ∏_{i < k} b_i = M_k!
    set UB : Matrix (Fin d) (Fin d) ℂ := ↑hB_psd.isHermitian.eigenvectorUnitary
    have hUB := hC_unitary (Unitary.coe_mul_star_self hB_psd.isHermitian.eigenvectorUnitary)
      (Unitary.coe_star_mul_self hB_psd.isHermitian.eigenvectorUnitary)
    have hBspec : B = UB * Matrix.diagonal (fun i => (hB_psd.isHermitian.eigenvalues i : ℂ)) * star UB := by
      simpa [UB, Unitary.conjStarAlgAut_apply, Function.comp_def] using hB_psd.isHermitian.spectral_theorem
    have hCB_spec : C B = C UB * Matrix.diagonal (fun i : Fin N =>
        ((∏ l ∈ (eqv i).1, hB_psd.isHermitian.eigenvalues l : ℝ) : ℂ)) * star (C UB) := by
      conv_lhs => rw [hBspec]
      rw [hC_mul, hC_mul, hC_diag, ← hC_star]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [Complex.ofReal_prod]
      · simp [hij]
    have hprod_le : ∀ I : MinorIdx d k, (∏ l ∈ I.1, hB_psd.isHermitian.eigenvalues l) ≤ M_k := by
      intro I
      -- Map I.1 through eB.symm to get a k-element subset S ⊆ Fin d; sort S by orderEmbOfFin:
      -- for each j : Fin k, j.1 ≤ (S.orderEmbOfFin j).1, so b (S.orderEmbOfFin j) ≤ b ⟨j.1, ...⟩!
      let S : Finset (Fin d) := I.1.image eB.symm
      have hScard : S.card = k := by rw [Finset.card_image_of_injective _ eB.symm.injective, I.2]
      have hprodS : ∏ l ∈ I.1, hB_psd.isHermitian.eigenvalues l = ∏ j : Fin k, b (S.orderEmbOfFin hScard j) := by
        calc ∏ l ∈ I.1, hB_psd.isHermitian.eigenvalues l
            = ∏ x ∈ S, b x := by
                symm
                refine Finset.prod_bij (fun x _ => eB x)
                  (fun x hx => by obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx; simpa using hl)
                  (fun _ _ _ _ h => eB.injective h)
                  (fun l hl => ⟨eB.symm l, Finset.mem_image_of_mem _ hl, eB.apply_symm_apply l⟩)
                  (fun _ _ => rfl)
          _ = ∏ j : Fin k, b (S.orderEmbOfFin hScard j) := by
                symm
                refine Finset.prod_bij (fun j _ => S.orderEmbOfFin hScard j)
                  (fun j _ => Finset.orderEmbOfFin_mem S hScard j)
                  (fun _ _ _ _ h => (S.orderEmbOfFin hScard).injective h)
                  (fun x hx => by
                    have : x ∈ Set.range (S.orderEmbOfFin hScard) := by rw [Finset.range_orderEmbOfFin]; exact hx
                    obtain ⟨j, rfl⟩ := this; exact ⟨j, Finset.mem_univ j, rfl⟩)
                  (fun _ _ => rfl)
      have hMk_eq : M_k = ∏ j : Fin k, b ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
        symm
        refine Finset.prod_bij (fun j _ => ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hprodS, hMk_eq]
      have hprod_mono : ∀ (tset : Finset (Fin k)) (f g : Fin k → ℝ),
          (∀ j ∈ tset, 0 ≤ f j) → (∀ j ∈ tset, f j ≤ g j) →
          ∏ j ∈ tset, f j ≤ ∏ j ∈ tset, g j := by
        intro tset f g hf hfg
        induction tset using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
              (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
                  (fun j hj => hfg j (Finset.mem_insert_of_mem hj)))
              (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj))
              (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))
      refine hprod_mono Finset.univ _ _ (fun j _ => hb_nn _) (fun j _ => ?_)
      have hle_idx : j.1 ≤ (S.orderEmbOfFin hScard j).1 := by
        induction hjn : j.1 generalizing j with
        | zero => exact Nat.zero_le _
        | succ n ih =>
          let j' : Fin k := ⟨n, by omega⟩
          have hlt : j' < j := by show n < j.1; omega
          have hstrict : (S.orderEmbOfFin hScard j').1 < (S.orderEmbOfFin hScard j).1 :=
            (S.orderEmbOfFin hScard).strictMono hlt
          have hih := ih j' (Finset.mem_univ _) rfl
          omega
      exact hBe (Fin.le_iff_val_le_val.mpr hle_idx)
    rw [Matrix.le_iff, hCB_spec]
    have hdiff : (M_k : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
        C UB * Matrix.diagonal (fun i : Fin N =>
          ((∏ l ∈ (eqv i).1, hB_psd.isHermitian.eigenvalues l : ℝ) : ℂ)) * star (C UB) =
        C UB * Matrix.diagonal (fun i : Fin N =>
          ((M_k - ∏ l ∈ (eqv i).1, hB_psd.isHermitian.eigenvalues l : ℝ) : ℂ)) * star (C UB) := by
      calc (M_k : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - C UB * Matrix.diagonal _ * star (C UB)
          = C UB * ((M_k : ℂ) • 1) * star (C UB) - C UB * Matrix.diagonal _ * star (C UB) := by
              congr 1
              calc (M_k : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
                  = (M_k : ℂ) • (C UB * star (C UB)) := by rw [← hUB.1]
                _ = ((M_k : ℂ) • C UB) * star (C UB) := (Matrix.smul_mul _ _ _).symm
                _ = (C UB * ((M_k : ℂ) • 1)) * star (C UB) := by rw [Matrix.mul_smul, Matrix.mul_one]
        _ = C UB * ((M_k : ℂ) • 1 - Matrix.diagonal _) * star (C UB) := by
              rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = C UB * Matrix.diagonal _ * star (C UB) := by
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij]
    rw [hdiff]
    have hdiag_psd : (Matrix.diagonal (fun i : Fin N =>
        ((M_k - ∏ l ∈ (eqv i).1, hB_psd.isHermitian.eigenvalues l : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re, sub_nonneg]; exact hprod_le (eqv i), rfl⟩
    exact hdiag_psd.mul_mul_conjTranspose_same (C UB)
  -- Apply rpow_conj_le_of_conj_le to C(X) and C(Y)!
  have hCB_eq : C B = matRpow (C Y) (1 / 2) * C X * matRpow (C Y) (1 / 2) := by
    simp only [B, hC_mul, hC_rpow hY.posSemidef (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
  have hCA_eq : C A = matRpow (C Y) (t / 2) * matRpow (C X) t * matRpow (C Y) (t / 2) := by
    simp only [A, hC_mul, hC_rpow hY.posSemidef (by linarith : (0 : ℝ) < t / 2) (by linarith : t / 2 < 1),
      hC_rpow hX ht0 ht1]
  have hCA_le : C A ≤ ((M_k ^ t : ℝ) : ℂ) • 1 := by
    rw [hCA_eq]
    exact rpow_conj_le_of_conj_le (hC_psd hX) hC_pd ht0 ht1 hMk_nn (hCB_eq ▸ hCB_le)
  -- Extract the top-k eigenvalue product of A from C(A) ≤ M_k^t • 1!
  set UA : Matrix (Fin d) (Fin d) ℂ := ↑hA_psd.isHermitian.eigenvectorUnitary
  have hUA := hC_unitary (Unitary.coe_mul_star_self hA_psd.isHermitian.eigenvectorUnitary)
    (Unitary.coe_star_mul_self hA_psd.isHermitian.eigenvectorUnitary)
  have hAspec : A = UA * Matrix.diagonal (fun i => (hA_psd.isHermitian.eigenvalues i : ℂ)) * star UA := by
    simpa [UA, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA_psd.isHermitian.spectral_theorem
  set CUA : Matrix (Fin N) (Fin N) ℂ := C UA
  have hCUA2 : star CUA * CUA = 1 := hUA.2
  have hCA_spec : C A = CUA * Matrix.diagonal (fun i : Fin N =>
      ((∏ l ∈ (eqv i).1, hA_psd.isHermitian.eigenvalues l : ℝ) : ℂ)) * star CUA := by
    conv_lhs => rw [hAspec]
    rw [hC_mul, hC_mul, hC_diag, ← hC_star]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_prod]
    · simp [hij]
  let sA : Finset (Fin d) := (Finset.univ.filter (fun i : Fin d => i.1 < k)).image eA
  have hsA_card : sA.card = k := by
    rw [Finset.card_image_of_injective _ eA.injective]
    have hbij : (Finset.univ.filter (fun i : Fin d => i.1 < k)).card = (Finset.range k).card := by
      refine Finset.card_bij (fun i _ => i.1) (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  let i₀ : Fin N := eqv.symm ⟨sA, hsA_card⟩
  let e₀ : Fin N → ℂ := Pi.single i₀ (1 : ℂ)
  let v₀ : Fin N → ℂ := CUA *ᵥ e₀
  have hnonneg := (Complex.nonneg_iff.mp (hCA_le.dotProduct_mulVec_nonneg v₀)).1
  have hv₀_norm : (star v₀ ⬝ᵥ v₀).re = 1 := by
    have h1 : star v₀ ⬝ᵥ v₀ = 1 := by
      simp only [v₀]
      rw [star_mulVec_dotProduct_mulVec]
      change star e₀ ⬝ᵥ ((star CUA * CUA) *ᵥ e₀) = 1
      rw [hCUA2, Matrix.one_mulVec]
      simp [e₀, dotProduct, Pi.single_apply]
    rw [h1, Complex.one_re]
  have hv₀_CA : (star v₀ ⬝ᵥ (C A *ᵥ v₀)).re = ∏ l ∈ sA, hA_psd.isHermitian.eigenvalues l := by
    set DA : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.diagonal (fun i : Fin N => ((∏ l ∈ (eqv i).1, hA_psd.isHermitian.eigenvalues l : ℝ) : ℂ))
    have h1 : star CUA *ᵥ v₀ = e₀ := by
      simp only [v₀, Matrix.mulVec_mulVec, hCUA2, Matrix.one_mulVec]
    have h2 : star v₀ ⬝ᵥ ((CUA * DA * star CUA) *ᵥ v₀) = star e₀ ⬝ᵥ (DA *ᵥ e₀) := by
      calc star (CUA *ᵥ e₀) ⬝ᵥ ((CUA * DA * star CUA) *ᵥ v₀)
          = star (CUA *ᵥ e₀) ⬝ᵥ (CUA *ᵥ (DA *ᵥ (star CUA *ᵥ v₀))) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = star e₀ ⬝ᵥ ((star CUA * CUA) *ᵥ (DA *ᵥ e₀)) := by
              rw [h1, star_mulVec_dotProduct_mulVec]; rfl
        _ = star e₀ ⬝ᵥ (DA *ᵥ e₀) := by rw [hCUA2, Matrix.one_mulVec]
    rw [hCA_spec, h2]
    have h3 : star e₀ ⬝ᵥ (DA *ᵥ e₀) = ((∏ l ∈ (eqv i₀).1, hA_psd.isHermitian.eigenvalues l : ℝ) : ℂ) := by
      simp [e₀, DA, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    rw [h3, Complex.ofReal_re]
    simp [i₀]
  have hprodA_le : ∏ l ∈ sA, hA_psd.isHermitian.eigenvalues l ≤ M_k ^ t := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hv₀_norm, mul_one, hv₀_CA] at hnonneg
    linarith
  -- Raise both sides to 1/t!
  have hprod_eq : ∏ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < k), a i =
      (∏ l ∈ sA, hA_psd.isHermitian.eigenvalues l) ^ (1 / t) := by
    rw [finset_prod_rpow _ _ (fun l _ => hA_psd.eigenvalues_nonneg l)]
    symm
    exact Finset.prod_image (fun x _ y _ h => eA.injective h)
  rw [hprod_eq]
  have h1 := Real.rpow_le_rpow (Finset.prod_nonneg fun l _ => hA_psd.eigenvalues_nonneg l)
    hprodA_le (div_nonneg zero_le_one ht0.le)
  rwa [← Real.rpow_mul hMk_nn, mul_one_div_cancel ht0.ne', Real.rpow_one] at h1

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
end
