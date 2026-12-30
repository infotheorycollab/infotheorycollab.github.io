import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Section V (Part 1): Height-Integral Acyclic Bonferroni Lemma and Sub-Distance Energy Bound

Formalizes:
- **Lemma 4** (`lem:acyclic_bonf`): height-integral acyclic Bonferroni inequality via finite
  level-set step decomposition over sorted likelihood heights (completely elementary, zero measure theory).
- **Theorem 4** (`thm:acyclic_rub`): acyclic agreement-tilted sub-distance energy bound via
  Chebyshev typicality on agreeing/disagreeing coordinates, restricted triple-overlap factorization,
  minimum-degree graph peeling, dual-order arc orientation, and strong induction on distance `d ≤ ⌊nv⌋`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open scoped BigOperators
open InfoTheory Finset Real
open InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter

/-! ### Lemma 4: Height-Integral Acyclic Bonferroni Inequality -/

/-- Elementary integer identity: `m - m(m-1)/2 ≤ 1` for every `m : ℕ` (in `ℝ`). -/
lemma nat_sub_choose_two_le_one (m : ℕ) : (m : ℝ) - ((m * (m - 1) / 2 : ℕ) : ℝ) ≤ 1 := by
  have hcast : ((m * (m - 1) / 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    cases m with
    | zero => simp
    | succ k =>
      have heven : 2 ∣ (k + 1) * k := Nat.even_mul_pred_self (k + 1) |>.two_dvd
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub, Nat.cast_div heven (by norm_num)]
      push_cast; ring
  rw [hcast]
  have hsq : 0 ≤ ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
    rcases m with _ | _ | k
    · norm_num
    · norm_num
    · push_cast; nlinarith
  nlinarith

/-- Telescoping representation of any nonnegative real `v` in a sorted finite set of heights
    `0 = h_0 < h_1 < ... < h_K` containing `0` and `v`. -/
lemma height_step_repr (L : List ℝ) (hsort : L.Pairwise (· < ·)) (h0 : L.head? = some 0)
    {v : ℝ} (hv : v ∈ L) :
    v = ∑ r ∈ Finset.range (L.length - 1),
      ((L.getD (r + 1) 0) - (L.getD r 0)) * (if L.getD (r + 1) 0 ≤ v then 1 else 0) := by
  induction L with
  | nil => simp at h0
  | cons a t _ =>
    simp only [List.head?_cons, Option.some.injEq] at h0
    subst h0
    obtain ⟨m, hm, hvm⟩ := List.mem_iff_getElem.mp hv
    have hlt : ∀ i j (hi : i < (0 :: t).length) (hj : j < (0 :: t).length),
        i < j → (0 :: t)[i] < (0 :: t)[j] := fun i j hi hj hij =>
      List.pairwise_iff_getElem.mp hsort i j hi hj hij
    have hterm : ∀ r ∈ Finset.range ((0 :: t).length - 1),
        (((0 :: t).getD (r + 1) 0) - ((0 :: t).getD r 0)) *
          (if (0 :: t).getD (r + 1) 0 ≤ v then 1 else 0) =
        if r < m then ((0 :: t).getD (r + 1) 0) - ((0 :: t).getD r 0) else 0 := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hr1 : r + 1 < (0 :: t).length := by omega
      have hget : (0 :: t).getD (r + 1) 0 = (0 :: t)[r + 1] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr1]
      rw [hget, ← hvm]
      by_cases hrm : r < m
      · have hle : (0 :: t)[r + 1] ≤ (0 :: t)[m] := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hrm) with heq | hlt'
          · exact le_of_eq (by congr 1)
          · exact (hlt (r + 1) m hr1 hm hlt').le
        rw [if_pos hle, if_pos hrm, mul_one]
      · have hgt : (0 :: t)[m] < (0 :: t)[r + 1] := hlt m (r + 1) hm hr1 (by omega)
        rw [if_neg (not_le.mpr hgt), if_neg hrm, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (Finset.range ((0 :: t).length - 1)).filter (fun r => r < m) = Finset.range m := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    have htele := Finset.sum_range_sub (fun r => (0 :: t).getD r 0) m
    rw [htele]
    have h0get : (0 :: t).getD 0 0 = 0 := by simp
    have hmget : (0 :: t).getD m 0 = v := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, hvm]
    rw [h0get, hmget, sub_zero]

/-- Pointwise acyclic Bonferroni inequality for a single output `y` (core of Lemma 4). -/
lemma acyclic_bonferroni_pointwise {M : ℕ} (V : Finset (Fin M))
    (rk : Fin M → ℕ) (hrk : ∀ i ∈ V, ∀ j ∈ V, rk i = rk j → i = j)
    (F : Finset (Fin M × Fin M))
    (hF : ∀ e ∈ F, e.1 ∈ V ∧ e.2 ∈ V ∧ rk e.1 < rk e.2)
    (p : Fin M → ℝ) (hp : ∀ i ∈ V, 0 ≤ p i)
    (active : Fin M × Fin M → Prop) [DecidablePred active]
    (m0 : Fin M) :
    (∑ e ∈ F, if active e then min (p e.1) (p e.2) else 0) -
    (∑ i ∈ V, ∑ j ∈ V, ∑ k ∈ V,
      if rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F ∧ active (i, j) ∧ active (i, k)
      then min (p i) (min (p j) (p k)) else 0) ≤
    ∑ i ∈ V, if m0 ≠ i then p i else 0 := by
  classical
  -- Step 1: Lower-bound the RHS by `∑_{i ∈ V} p i - max_{i ∈ V} p i` (or `0` if `V = ∅`)
  by_cases hV : V.Nonempty
  · obtain ⟨imax, himax_mem, himax_ge⟩ := Finset.exists_max_image V p hV
    have hrhs_ge : (∑ i ∈ V, p i) - p imax ≤ ∑ i ∈ V, if m0 ≠ i then p i else 0 := by
      have hsplit : (∑ i ∈ V, if m0 ≠ i then p i else 0) =
          (∑ i ∈ V, p i) - (if m0 ∈ V then p m0 else 0) := by
        by_cases hm : m0 ∈ V
        · rw [if_pos hm, ← Finset.add_sum_erase V p hm]
          have h1 : ∑ i ∈ V, (if m0 ≠ i then p i else 0) = ∑ i ∈ V.erase m0, p i := by
            rw [← Finset.add_sum_erase V _ hm]
            simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [if_pos (Ne.symm (Finset.ne_of_mem_erase hi))]
          rw [h1]; ring
        · rw [if_neg hm, sub_zero]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [if_pos (fun h : m0 = i => hm (h ▸ hi))]
      rw [hsplit]
      by_cases hm : m0 ∈ V
      · rw [if_pos hm]; linarith [himax_ge m0 hm]
      · rw [if_neg hm]; linarith [hp imax himax_mem]
    -- Step 2: Build sorted list `L` of distinct values in `insert 0 (V.image p)`
    set vals : Finset ℝ := insert 0 (V.image p)
    set L : List ℝ := vals.sort (· ≤ ·)
    have hL_nodup : L.Nodup := vals.sort_nodup (· ≤ ·)
    have hL_sorted_le : L.Pairwise (· ≤ ·) := vals.pairwise_sort (· ≤ ·)
    have hL_sorted_lt : L.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem] at hL_sorted_le ⊢
      intro i j hi hj hij
      have hle := hL_sorted_le i j hi hj hij
      have hne : L[i] ≠ L[j] := fun heq => (Nat.ne_of_lt hij) ((List.Nodup.getElem_inj_iff hL_nodup).mp heq)
      exact lt_of_le_of_ne hle hne
    have h0_mem : (0 : ℝ) ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self 0 _)
    have hL_nonneg : ∀ x ∈ L, 0 ≤ x := by
      intro x hx
      rw [Finset.mem_sort] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact le_rfl
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
        exact hp i hi
    have hL_head : L.head? = some 0 := by
      cases hL : L with
      | nil => rw [hL] at h0_mem; simp at h0_mem
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq]
        have ha0 : 0 ≤ a := hL_nonneg a (by rw [hL]; simp)
        have ha_le : a ≤ 0 := by
          rw [hL] at h0_mem hL_sorted_le
          rcases List.mem_cons.mp h0_mem with rfl | h0t
          · exact le_rfl
          · exact List.rel_of_pairwise_cons hL_sorted_le h0t
        exact le_antisymm ha_le ha0
    have hmem_p : ∀ i ∈ V, p i ∈ L := fun i hi =>
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem p hi))
    have hstep_nonneg : ∀ r ∈ Finset.range (L.length - 1),
        0 ≤ L.getD (r + 1) 0 - L.getD r 0 := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hr1 : r + 1 < L.length := by omega
      have hr0 : r < L.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr1, List.getElem?_eq_getElem hr0,
        Option.getD_some]
      exact sub_nonneg.mpr (List.pairwise_iff_getElem.mp hL_sorted_le r (r + 1) hr0 hr1 (by omega))
    -- Step 3: For each height `h = L.getD (r + 1) 0`, prove the level-set inequality
    have hlevel : ∀ h : ℝ,
        (∑ e ∈ F, if active e ∧ h ≤ p e.1 ∧ h ≤ p e.2 then (1 : ℝ) else 0) -
        (∑ i ∈ V, ∑ j ∈ V, ∑ k ∈ V,
          if rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F ∧ active (i, j) ∧ active (i, k) ∧
             h ≤ p i ∧ h ≤ p j ∧ h ≤ p k
          then (1 : ℝ) else 0) ≤
        (∑ i ∈ V, if h ≤ p i then (1 : ℝ) else 0) - (if h ≤ p imax then (1 : ℝ) else 0) := by
      intro h
      set Sh : Finset (Fin M) := V.filter (fun i => h ≤ p i)
      -- Active forward out-neighbors of `i` inside `Sh`
      let outH : Fin M → Finset (Fin M) := fun i =>
        Sh.filter (fun j => (i, j) ∈ F ∧ active (i, j))
      -- Rewrite pair count as `∑ i ∈ Sh, (outH i).card`
      have hpair_eq : (∑ e ∈ F, if active e ∧ h ≤ p e.1 ∧ h ≤ p e.2 then (1 : ℝ) else 0) =
          ∑ i ∈ Sh, ((outH i).card : ℝ) := by
        have h1 : ∑ i ∈ Sh, ((outH i).card : ℝ) =
            ∑ i ∈ V, ∑ j ∈ V, if (i, j) ∈ F ∧ active (i, j) ∧ h ≤ p i ∧ h ≤ p j then (1 : ℝ) else 0 := by
          simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
          unfold outH Sh
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : h ≤ p i
          · rw [if_pos hi, Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : h ≤ p j <;> by_cases hf : (i, j) ∈ F <;> by_cases ha : active (i, j) <;>
              simp [hi, hj, hf, ha]
          · rw [if_neg hi]
            symm; exact Finset.sum_eq_zero fun j _ => by simp [hi]
        rw [h1]
        -- Compare `∑ e ∈ F, ...` with `∑ i ∈ V, ∑ j ∈ V, if (i, j) ∈ F ∧ ...`
        rw [← Finset.sum_product']
        have hsub : F ⊆ V ×ˢ V := fun e he => Finset.mem_product.mpr ⟨(hF e he).1, (hF e he).2.1⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun e he => ?_
          simp [he]
        · intro e _ hne
          simp [hne]
      -- Rewrite triple count as `∑ i ∈ Sh, ((outH i).card * ((outH i).card - 1) / 2 : ℕ)`
      have htriple_eq : (∑ i ∈ V, ∑ j ∈ V, ∑ k ∈ V,
            if rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F ∧ active (i, j) ∧ active (i, k) ∧
               h ≤ p i ∧ h ≤ p j ∧ h ≤ p k
            then (1 : ℝ) else 0) =
          ∑ i ∈ Sh, (((outH i).card * ((outH i).card - 1) / 2 : ℕ) : ℝ) := by
        -- For each `i ∈ Sh`, pairs `(j, k) ∈ outH i × outH i` with `rk j < rk k` count `choose (card) 2`
        have hchoose : ∀ S : Finset (Fin M), S ⊆ V →
            (∑ j ∈ S, ∑ k ∈ S, if rk j < rk k then (1 : ℝ) else 0) =
              ((S.card * (S.card - 1) / 2 : ℕ) : ℝ) := by
          intro S hSV
          have hdouble : 2 * (∑ j ∈ S, ∑ k ∈ S, if rk j < rk k then (1 : ℝ) else 0) =
              (S.card : ℝ) * ((S.card : ℝ) - 1) := by
            have hswap : (∑ j ∈ S, ∑ k ∈ S, if rk j < rk k then (1 : ℝ) else 0) =
                ∑ j ∈ S, ∑ k ∈ S, if rk k < rk j then (1 : ℝ) else 0 := by
              rw [Finset.sum_comm]
            have hadd : (∑ j ∈ S, ∑ k ∈ S, if rk j < rk k then (1 : ℝ) else 0) +
                (∑ j ∈ S, ∑ k ∈ S, if rk k < rk j then (1 : ℝ) else 0) =
                ∑ j ∈ S, ∑ k ∈ S, if j ≠ k then (1 : ℝ) else 0 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k hk => ?_
              rcases lt_trichotomy (rk j) (rk k) with hlt | heq | hgt
              · have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hlt
                simp [hlt, not_lt.mpr hlt.le, hne]
              · have hjeq : j = k := hrk j (hSV hj) k (hSV hk) heq
                simp [hjeq]
              · have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hgt
                simp [hgt, not_lt.mpr hgt.le, hne]
            have hne_sum : (∑ j ∈ S, ∑ k ∈ S, if j ≠ k then (1 : ℝ) else 0) =
                (S.card : ℝ) * ((S.card : ℝ) - 1) := by
              have hinner : ∀ j ∈ S, (∑ k ∈ S, if j ≠ k then (1 : ℝ) else 0) = (S.card : ℝ) - 1 := by
                intro j hj
                rw [← Finset.add_sum_erase S _ hj]
                simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
                have h1 : ∑ k ∈ S.erase j, (if j ≠ k then (1 : ℝ) else 0) = (S.erase j).card := by
                  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
                  refine Finset.sum_congr rfl fun k hk => ?_
                  rw [if_pos (Ne.symm (Finset.ne_of_mem_erase hk))]
                rw [h1, Finset.card_erase_of_mem hj, Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩), Nat.cast_one]
              rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
            linarith
          have hcast : ((S.card * (S.card - 1) / 2 : ℕ) : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) / 2 := by
            cases hc : S.card with
            | zero => simp
            | succ k =>
              have heven : 2 ∣ (k + 1) * k := Nat.even_mul_pred_self (k + 1) |>.two_dvd
              have hsub : k + 1 - 1 = k := by omega
              rw [hsub, Nat.cast_div heven (by norm_num)]
              push_cast; ring
          rw [hcast]; linarith
        unfold Sh
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : h ≤ p i
        · rw [if_pos hi, ← hchoose (outH i) (fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1)]
          unfold outH Sh
          simp_rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h6 : h ≤ p j <;> by_cases h2 : (i, j) ∈ F <;> by_cases h4 : active (i, j)
          · simp only [h6, h2, h4, and_self, ↓reduceIte]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases h1 : rk j < rk k <;> by_cases h3 : (i, k) ∈ F <;>
              by_cases h5 : active (i, k) <;> by_cases h7 : h ≤ p k <;>
              simp [hi, h1, h2, h3, h4, h5, h6, h7]
          all_goals
            simp only [h6, h2, h4, and_false, false_and, ↓reduceIte]
            exact Finset.sum_eq_zero fun k _ => by simp [hi, h6, h2, h4]
        · rw [if_neg hi]
          exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [hi]
      rw [hpair_eq, htriple_eq, ← Finset.sum_sub_distrib]
      -- Now evaluate RHS in terms of `Sh.card`
      have hrhs_level : (∑ i ∈ V, if h ≤ p i then (1 : ℝ) else 0) - (if h ≤ p imax then (1 : ℝ) else 0) =
          if Sh.Nonempty then (Sh.card : ℝ) - 1 else 0 := by
        have hcard : (∑ i ∈ V, if h ≤ p i then (1 : ℝ) else 0) = (Sh.card : ℝ) := by
          unfold Sh; rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
        rw [hcard]
        by_cases hne : Sh.Nonempty
        · rw [if_pos hne]
          obtain ⟨i0, hi0⟩ := hne
          have hhi0 := Finset.mem_filter.mp hi0
          have himax_le : h ≤ p imax := hhi0.2.trans (himax_ge i0 hhi0.1)
          rw [if_pos himax_le]
        · rw [if_neg hne]
          have hempty : Sh = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          have hnot : ¬ (h ≤ p imax) := fun hle => hne ⟨imax, Finset.mem_filter.mpr ⟨himax_mem, hle⟩⟩
          rw [hempty, Finset.card_empty, Nat.cast_zero, if_neg hnot, sub_zero]
      rw [hrhs_level]
      by_cases hne : Sh.Nonempty
      · rw [if_pos hne]
        obtain ⟨itop, hitop_mem, hitop_ge⟩ := Finset.exists_max_image Sh rk hne
        have hout_top : outH itop = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          have hj1 := Finset.mem_filter.mp hj
          have hlt := (hF (itop, j) hj1.2.1).2.2
          have hle := hitop_ge j hj1.1
          exact not_lt_of_ge hle hlt
        rw [← Finset.add_sum_erase Sh _ hitop_mem, hout_top]
        simp only [Finset.card_empty, zero_mul, Nat.zero_div, Nat.cast_zero, sub_self, zero_add]
        calc ∑ i ∈ Sh.erase itop, (((outH i).card : ℝ) - (((outH i).card * ((outH i).card - 1) / 2 : ℕ) : ℝ))
            ≤ ∑ _i ∈ Sh.erase itop, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => nat_sub_choose_two_le_one (outH i).card
          _ = ((Sh.erase itop).card : ℝ) := by simp
          _ = (Sh.card : ℝ) - 1 := by
              rw [Finset.card_erase_of_mem hitop_mem, Nat.cast_sub (Finset.card_pos.mpr hne), Nat.cast_one]
      · rw [if_neg hne, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    -- Step 4: Multiply `hlevel (L.getD (r + 1) 0)` by `L.getD (r + 1) 0 - L.getD r 0 ≥ 0` and sum over `r`
    have hsum_levels :
        ∑ r ∈ Finset.range (L.length - 1), (L.getD (r + 1) 0 - L.getD r 0) *
          ((∑ e ∈ F, if active e ∧ L.getD (r + 1) 0 ≤ p e.1 ∧ L.getD (r + 1) 0 ≤ p e.2 then (1 : ℝ) else 0) -
           (∑ i ∈ V, ∑ j ∈ V, ∑ k ∈ V,
             if rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F ∧ active (i, j) ∧ active (i, k) ∧
                L.getD (r + 1) 0 ≤ p i ∧ L.getD (r + 1) 0 ≤ p j ∧ L.getD (r + 1) 0 ≤ p k
             then (1 : ℝ) else 0)) ≤
        ∑ r ∈ Finset.range (L.length - 1), (L.getD (r + 1) 0 - L.getD r 0) *
          ((∑ i ∈ V, if L.getD (r + 1) 0 ≤ p i then (1 : ℝ) else 0) -
           (if L.getD (r + 1) 0 ≤ p imax then (1 : ℝ) else 0)) :=
      Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hlevel _) (hstep_nonneg r hr)
    -- Step 5: Evaluate each sum via `height_step_repr`
    have hmem_min2 : ∀ a b : ℝ, a ∈ L → b ∈ L → min a b ∈ L := fun a b ha hb => by
      rcases le_total a b with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> assumption
    have heval_rhs :
        (∑ r ∈ Finset.range (L.length - 1), (L.getD (r + 1) 0 - L.getD r 0) *
          ((∑ i ∈ V, if L.getD (r + 1) 0 ≤ p i then (1 : ℝ) else 0) -
           (if L.getD (r + 1) 0 ≤ p imax then (1 : ℝ) else 0))) =
        (∑ i ∈ V, p i) - p imax := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i hi => (height_step_repr L hL_sorted_lt hL_head (hmem_p i hi)).symm
      · exact (height_step_repr L hL_sorted_lt hL_head (hmem_p imax himax_mem)).symm
    have heval_pair :
        (∑ r ∈ Finset.range (L.length - 1), (L.getD (r + 1) 0 - L.getD r 0) *
          (∑ e ∈ F, if active e ∧ L.getD (r + 1) 0 ≤ p e.1 ∧ L.getD (r + 1) 0 ≤ p e.2 then (1 : ℝ) else 0)) =
        ∑ e ∈ F, if active e then min (p e.1) (p e.2) else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he => ?_
      by_cases ha : active e
      · rw [if_pos ha]
        have hmin_mem : min (p e.1) (p e.2) ∈ L :=
          hmem_min2 _ _ (hmem_p e.1 (hF e he).1) (hmem_p e.2 (hF e he).2.1)
        rw [height_step_repr L hL_sorted_lt hL_head hmin_mem]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [ha, le_min_iff]
      · rw [if_neg ha]
        exact Finset.sum_eq_zero fun r _ => by simp [ha]
    have heval_triple :
        (∑ r ∈ Finset.range (L.length - 1), (L.getD (r + 1) 0 - L.getD r 0) *
          (∑ i ∈ V, ∑ j ∈ V, ∑ k ∈ V,
            if rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F ∧ active (i, j) ∧ active (i, k) ∧
               L.getD (r + 1) 0 ≤ p i ∧ L.getD (r + 1) 0 ≤ p j ∧ L.getD (r + 1) 0 ≤ p k
            then (1 : ℝ) else 0)) =
        ∑ i ∈ V, ∑ j ∈ V, ∑ k ∈ V,
          if rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F ∧ active (i, j) ∧ active (i, k)
          then min (p i) (min (p j) (p k)) else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases hcond : rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F ∧ active (i, j) ∧ active (i, k)
      · rw [if_pos hcond]
        have hmin_mem : min (p i) (min (p j) (p k)) ∈ L :=
          hmem_min2 _ _ (hmem_p i hi) (hmem_min2 _ _ (hmem_p j hj) (hmem_p k hk))
        rw [height_step_repr L hL_sorted_lt hL_head hmin_mem]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [hcond, le_min_iff, and_assoc]
      · rw [if_neg hcond]
        exact Finset.sum_eq_zero fun r _ => by
          have hnot : ¬ (rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F ∧ active (i, j) ∧ active (i, k) ∧
              L.getD (r + 1) 0 ≤ p i ∧ L.getD (r + 1) 0 ≤ p j ∧ L.getD (r + 1) 0 ≤ p k) := by
            intro h; exact hcond ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
          rw [if_neg hnot, mul_zero]
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hsum_levels
    rw [heval_pair, heval_triple] at hsum_levels
    have heval_rhs' :
        (∑ r ∈ Finset.range (L.length - 1), (L.getD (r + 1) 0 - L.getD r 0) *
          (∑ i ∈ V, if L.getD (r + 1) 0 ≤ p i then (1 : ℝ) else 0)) -
        (∑ r ∈ Finset.range (L.length - 1), (L.getD (r + 1) 0 - L.getD r 0) *
          (if L.getD (r + 1) 0 ≤ p imax then (1 : ℝ) else 0)) =
        (∑ i ∈ V, p i) - p imax := by
      rw [← Finset.sum_sub_distrib]
      simpa [mul_sub] using heval_rhs
    rw [heval_rhs'] at hsum_levels
    exact hsum_levels.trans hrhs_ge
  · -- `V = ∅`: both sides are `0`
    have hVe : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hV
    have hFe : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he; exact (hVe ▸ (hF e he).1) |> Finset.notMem_empty _
    simp [hVe, hFe]

/-- **Lemma 4 (`lem:acyclic_bonf`, Height-Integral Acyclic Bonferroni Inequality):**
    Summing the pointwise height-integral inequality over all outputs `y ∈ Ω`. -/
theorem lem_acyclic_bonferroni {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {M : ℕ}
    (V : Finset (Fin M))
    (rk : Fin M → ℕ) (hrk : ∀ i ∈ V, ∀ j ∈ V, rk i = rk j → i = j)
    (F : Finset (Fin M × Fin M))
    (hF : ∀ e ∈ F, e.1 ∈ V ∧ e.2 ∈ V ∧ rk e.1 < rk e.2)
    (p : Fin M → Ω → ℝ) (hp : ∀ i ∈ V, ∀ y, 0 ≤ p i y)
    (E : Fin M × Fin M → Finset Ω)
    (dec : Ω → Fin M) :
    (∑ e ∈ F, ∑ y ∈ E e, min (p e.1 y) (p e.2 y)) -
    (∑ i ∈ V, ∑ j ∈ V, ∑ k ∈ V,
      if rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F
      then ∑ y ∈ E (i, j) ∩ E (i, k), min (p i y) (min (p j y) (p k y)) else 0) ≤
    ∑ i ∈ V, ∑ y : Ω, if dec y ≠ i then p i y else 0 := by
  classical
  have hpt : ∀ y : Ω,
      (∑ e ∈ F, if y ∈ E e then min (p e.1 y) (p e.2 y) else 0) -
      (∑ i ∈ V, ∑ j ∈ V, ∑ k ∈ V,
        if rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F ∧ y ∈ E (i, j) ∧ y ∈ E (i, k)
        then min (p i y) (min (p j y) (p k y)) else 0) ≤
      ∑ i ∈ V, if dec y ≠ i then p i y else 0 := fun y =>
    acyclic_bonferroni_pointwise V rk hrk F hF (fun i => p i y) (fun i hi => hp i hi y)
      (fun e => y ∈ E e) (dec y)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hpt y)
  rw [Finset.sum_sub_distrib] at hsum
  have h1 : (∑ y : Ω, ∑ e ∈ F, if y ∈ E e then min (p e.1 y) (p e.2 y) else 0) =
      ∑ e ∈ F, ∑ y ∈ E e, min (p e.1 y) (p e.2 y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : (∑ y : Ω, ∑ i ∈ V, ∑ j ∈ V, ∑ k ∈ V,
        if rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F ∧ y ∈ E (i, j) ∧ y ∈ E (i, k)
        then min (p i y) (min (p j y) (p k y)) else 0) =
      ∑ i ∈ V, ∑ j ∈ V, ∑ k ∈ V,
        if rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F
        then ∑ y ∈ E (i, j) ∩ E (i, k), min (p i y) (min (p j y) (p k y)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hcond : rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F
    · rw [if_pos hcond]
      have hrew : ∀ y : Ω,
          (if rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F ∧ y ∈ E (i, j) ∧ y ∈ E (i, k)
           then min (p i y) (min (p j y) (p k y)) else 0) =
          if y ∈ E (i, j) ∩ E (i, k) then min (p i y) (min (p j y) (p k y)) else 0 := by
        intro y; simp [hcond, Finset.mem_inter]
      simp_rw [hrew, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · rw [if_neg hcond]
      exact Finset.sum_eq_zero fun y _ => by
        have hnot : ¬ (rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F ∧ y ∈ E (i, j) ∧ y ∈ E (i, k)) :=
          fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩
        simp [hnot]
  have h3 : (∑ y : Ω, ∑ i ∈ V, if dec y ≠ i then p i y else 0) =
      ∑ i ∈ V, ∑ y : Ω, if dec y ≠ i then p i y else 0 := Finset.sum_comm
  rw [h1, h2, h3] at hsum
  exact hsum

/-! ### Graph Peeling and Dual-Order Acyclic Orientation Helpers -/

/-- **Minimum-degree peeling:** If a symmetric irreflexive adjacency relation `adj` on `U`
    has strictly more than `|U| * τ` unordered pairs (equivalently `∑_{i ∈ U} deg_U(i) > 2 |U| τ`),
    then there exists a nonempty `V ⊆ U` such that every `i ∈ V` has strictly more than `τ` neighbors in `V`. -/
lemma graph_peeling {M : ℕ} (adj : Fin M → Fin M → Prop) [DecidableRel adj]
    (hsym : ∀ i j, adj i j → adj j i) (hirr : ∀ i, ¬ adj i i)
    (U : Finset (Fin M)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hgt : 2 * (U.card : ℝ) * τ < ∑ i ∈ U, ((U.filter (adj i)).card : ℝ)) :
    ∃ V ⊆ U, V.Nonempty ∧ ∀ i ∈ V, τ < ((V.filter (adj i)).card : ℝ) := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | ind k ih =>
    by_cases hall : ∀ i ∈ U, τ < ((U.filter (adj i)).card : ℝ)
    · have hUne : U.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h] at hgt
        simp at hgt
      exact ⟨U, Subset.rfl, hUne, hall⟩
    · push Not at hall
      obtain ⟨v, hvU, hvdeg⟩ := hall
      set U' := U.erase v
      have hcard' : U'.card < k := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem hvU
      have hsum_drop :
          ∑ i ∈ U, ((U.filter (adj i)).card : ℝ) =
          ∑ i ∈ U', ((U'.filter (adj i)).card : ℝ) + 2 * ((U.filter (adj v)).card : ℝ) := by
        rw [← Finset.add_sum_erase U _ hvU]
        have hstep : ∑ i ∈ U', ((U.filter (adj i)).card : ℝ) =
            ∑ i ∈ U', ((U'.filter (adj i)).card : ℝ) + ((U.filter (adj v)).card : ℝ) := by
          have hpt : ∀ i ∈ U', ((U.filter (adj i)).card : ℝ) =
              ((U'.filter (adj i)).card : ℝ) + (if adj v i then (1 : ℝ) else 0) := by
            intro i hi
            have hne : i ≠ v := Finset.ne_of_mem_erase hi
            by_cases hadj : adj v i
            · rw [if_pos hadj]
              have hmem : v ∈ U.filter (adj i) := Finset.mem_filter.mpr ⟨hvU, hsym v i hadj⟩
              have heq : U'.filter (adj i) = (U.filter (adj i)).erase v := by
                ext x; simp [U', Finset.mem_erase, Finset.mem_filter]; tauto
              rw [heq, Finset.card_erase_of_mem hmem,
                  Nat.cast_sub (Finset.card_pos.mpr ⟨v, hmem⟩), Nat.cast_one]
              ring
            · rw [if_neg hadj, add_zero]
              congr 2
              ext x; simp only [U', Finset.mem_filter, Finset.mem_erase]
              constructor
              · intro hx; exact ⟨⟨fun h => hadj (h ▸ hsym i x hx.2), hx.1⟩, hx.2⟩
              · intro hx; exact ⟨hx.1.2, hx.2⟩
          rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
          congr 1
          have hcnt : (∑ i ∈ U', if adj v i then (1 : ℝ) else 0) = ((U.filter (adj v)).card : ℝ) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter,
                ← Finset.add_sum_erase U _ hvU, if_neg (hirr v), zero_add]
          exact hcnt
        linarith
      have hcard_eq : (U.card : ℝ) = (U'.card : ℝ) + 1 := by
        have hpos : 0 < U.card := Finset.card_pos.mpr ⟨v, hvU⟩
        rw [Finset.card_erase_of_mem hvU, Nat.cast_sub hpos, Nat.cast_one]; ring
      have hgt' : 2 * (U'.card : ℝ) * τ < ∑ i ∈ U', ((U'.filter (adj i)).card : ℝ) := by
        nlinarith
      obtain ⟨V, hVU', hVne, hVdeg⟩ := ih U'.card hcard' U' hgt' rfl
      exact ⟨V, hVU'.trans (Finset.erase_subset v U), hVne, hVdeg⟩

/-- **Dual-order arc orientation:** Given any set of directed arcs `A ⊆ V × V` with `i ≠ j`,
    either the natural order `rk₁ i = i.1` or its reverse `rk₂ i = M - i.1` orients at least
    half the arcs forward. -/
lemma exists_half_forward_order {M : ℕ} (V : Finset (Fin M))
    (A : Finset (Fin M × Fin M)) (hA : ∀ e ∈ A, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) :
    ∃ rk : Fin M → ℕ,
      (∀ i ∈ V, ∀ j ∈ V, rk i = rk j → i = j) ∧
      (A.card : ℝ) / 2 ≤ ((A.filter (fun e => rk e.1 < rk e.2)).card : ℝ) := by
  let rk1 : Fin M → ℕ := fun i => i.1
  let rk2 : Fin M → ℕ := fun i => M - i.1
  have hrk1 : ∀ i ∈ V, ∀ j ∈ V, rk1 i = rk1 j → i = j := fun i _ j _ h => Fin.ext h
  have hrk2 : ∀ i ∈ V, ∀ j ∈ V, rk2 i = rk2 j → i = j := fun i _ j _ h => by
    apply Fin.ext; dsimp [rk2] at h; have := i.2; have := j.2; omega
  have hpart : (A.filter (fun e => rk1 e.1 < rk1 e.2)).card +
      (A.filter (fun e => rk2 e.1 < rk2 e.2)).card = A.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e
      simp only [Finset.mem_union, Finset.mem_filter, rk1, rk2]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro he
        have hne : e.1.1 ≠ e.2.1 := fun h => (hA e he).2.2 (Fin.ext h)
        have h1 := e.1.2; have h2 := e.2.2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨he, hlt⟩
        · exact Or.inr ⟨he, by omega⟩
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter, rk1, rk2] at h1 h2
      have := e.1.2; have := e.2.2; omega
  have hpartR : ((A.filter (fun e => rk1 e.1 < rk1 e.2)).card : ℝ) +
      ((A.filter (fun e => rk2 e.1 < rk2 e.2)).card : ℝ) = (A.card : ℝ) := by exact_mod_cast hpart
  by_cases h : (A.card : ℝ) / 2 ≤ ((A.filter (fun e => rk1 e.1 < rk1 e.2)).card : ℝ)
  · exact ⟨rk1, hrk1, h⟩
  · exact ⟨rk2, hrk2, by linarith⟩

/-! ### Theorem 4: Acyclic Agreement-Tilted Sub-Distance Energy Bound -/

/-- The linear-maximum exponent `H(v)` of Theorem 4:
    `H(v) = max_{0 ≤ w ≤ v} [(1 - (3/2) w) log₂ D + w (2b + (1/2) log₂ B + log₂ L)]`.
    Since the bracket is linear in `w`, its maximum on `[0, v]` is attained at `w = 0` or `w = v`. -/
def Hv (z D B L v : ℝ) : ℝ :=
  max (log2 D) ((1 - (3 / 2) * v) * log2 D + v * (2 * bParam z + (1 / 2) * log2 B + log2 L))

lemma linear_le_Hv {z D B L v w : ℝ} (hw0 : 0 ≤ w) (hwv : w ≤ v) (hv0 : 0 < v) :
    (1 - (3 / 2) * w) * log2 D + w * (2 * bParam z + (1 / 2) * log2 B + log2 L) ≤ Hv z D B L v := by
  unfold Hv
  set f0 := log2 D
  set fv := (1 - (3 / 2) * v) * log2 D + v * (2 * bParam z + (1 / 2) * log2 B + log2 L)
  have hlin : (1 - (3 / 2) * w) * log2 D + w * (2 * bParam z + (1 / 2) * log2 B + log2 L) =
      (1 - w / v) * f0 + (w / v) * fv := by
    unfold f0 fv; field_simp [ne_of_gt hv0]; ring
  rw [hlin]
  have h1 : 0 ≤ w / v := div_nonneg hw0 hv0.le
  have h2 : w / v ≤ 1 := (div_le_one hv0).mpr hwv
  have h3 : (1 - w / v) * f0 ≤ (1 - w / v) * max f0 fv :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
  have h4 : (w / v) * fv ≤ (w / v) * max f0 fv :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) h1
  linarith

/-- Admissible agreement-position tilt tuple `(u, g₀, g₁, D, B, L)` for Theorem 4. -/
structure AdmissibleTilt {β : Type*} [Fintype β] (W : DMC Bool β) where
  u : ℝ
  hu0 : 0 < u
  hu1 : u < 1 / 2
  g : Bool → β → ℝ
  hg_pos : ∀ x y, 0 < g x y
  hg_mean : ∀ x : Bool, ∑ y : β, W.trans x y * log2 (g x y) = 0
  D : ℝ
  B : ℝ
  L : ℝ
  hD_pos : 0 < D
  hB_pos : 0 < B
  hL_pos : 0 < L
  hD : ∀ x : Bool, ∑ y : β, W.trans x y * (g x y) ^ 2 ≤ D
  hB : ∀ x : Bool, ∑ y : β, (W.trans x y) ^ (1 - 2 * u) * (W.trans (!x) y) ^ (2 * u) ≤ B
  hL : ∀ x : Bool, ∑ y : β, (W.trans x y) ^ (1 - u) * (W.trans (!x) y) ^ u * g x y ≤ L
  hratio_lo : bhatt W ≤ L / Real.sqrt (B * D)
  hratio_hi : L / Real.sqrt (B * D) ≤ 1

/-- Restricted agreement event `E_{ij}` for words `x_i, x_j : Fin n → Bool`. -/
def agreeEvent {β : Type*} [Fintype β] {n : ℕ} (g : Bool → β → ℝ)
    (xi xj : Fin n → Bool) : Finset (Fin n → β) :=
  Finset.univ.filter fun y =>
    (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3)) ≤
      ∏ h ∈ Finset.univ.filter (fun h : Fin n => xi h = xj h), g (xi h) (y h)

/-- Step 2 of Theorem 4: restricted triple-overlap bound for any three words `x_i, x_j, x_k`
    with `d_{ij} = d_{ik} = d` and `d_{jk} = m`. -/
lemma step2_restricted_triple_overlap {β : Type*} [Fintype β] [DecidableEq β] (W : DMC Bool β)
    (T : AdmissibleTilt W) {n : ℕ} (xi xj xk : Fin n → Bool)
    {d m : ℕ} (hdj : hammingDist xi xj = d) (hdk : hammingDist xi xk = d) (hjk : hammingDist xj xk = m) :
    ∑ y ∈ agreeEvent T.g xi xj ∩ agreeEvent T.g xi xk,
      min ((W.power n).trans xi y) (min ((W.power n).trans xj y) ((W.power n).trans xk y)) ≤
    (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
      T.D ^ ((n : ℝ) - (d : ℝ) - (m : ℝ) / 2) *
      T.B ^ ((d : ℝ) - (m : ℝ) / 2) *
      T.L ^ (m : ℝ) := by
  classical
  -- Partition coordinates `Fin n` into 4 sets
  let Aij : Finset (Fin n) := Finset.univ.filter fun h => xi h = xj h
  let Aik : Finset (Fin n) := Finset.univ.filter fun h => xi h = xk h
  let S0 : Finset (Fin n) := Aij ∩ Aik
  let Sk : Finset (Fin n) := Aij \ Aik
  let Sj : Finset (Fin n) := Aik \ Aij
  let Si : Finset (Fin n) := (Aij ∪ Aik)ᶜ
  -- Cardinality relations: `Si.card + Sj.card = d`, `Si.card + Sk.card = d`, `Sj.card + Sk.card = m`
  have hcard_Si_Sj : Si.card + Sj.card = d := by
    rw [← hdj]; unfold hammingDist
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext h
      simp only [Si, Sj, Aij, Aik, Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : xi h = xj h <;> by_cases h2 : xi h = xk h <;> simp [h1, h2]
    · rw [Finset.disjoint_left]; intro h h1 h2
      simp only [Si, Sj, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff] at h1 h2
      exact h1 (Or.inr h2.1)
  have hcard_Si_Sk : Si.card + Sk.card = d := by
    rw [← hdk]; unfold hammingDist
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext h
      simp only [Si, Sk, Aij, Aik, Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : xi h = xj h <;> by_cases h2 : xi h = xk h <;> simp [h1, h2]
    · rw [Finset.disjoint_left]; intro h h1 h2
      simp only [Si, Sk, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff] at h1 h2
      exact h1 (Or.inl h2.1)
  have hcard_Sj_Sk : Sj.card + Sk.card = m := by
    rw [← hjk]; unfold hammingDist
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext h
      simp only [Sj, Sk, Aij, Aik, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases xi h <;> cases xj h <;> cases xk h <;> simp
    · rw [Finset.disjoint_left]; intro h h1 h2
      simp only [Sj, Sk, Finset.mem_sdiff] at h1 h2; exact h1.2 h2.1
  have hcard_all : S0.card + Si.card + Sj.card + Sk.card = n := by
    have hdisj0k : Disjoint S0 Sk := by
      rw [Finset.disjoint_left]; intro h h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have h1 : S0.card + Sk.card = Aij.card := by
      rw [← Finset.card_union_of_disjoint hdisj0k]
      congr 1; ext h; simp only [S0, Sk, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have h2 : Aij.card + (Si.card + Sj.card) = n := by
      rw [hcard_Si_Sj, ← hdj]; unfold Aij hammingDist
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun h : Fin n => xi h = xj h)
      simpa using this
    omega
  -- Pointwise bound on `y ∈ agreeEvent T.g xi xj ∩ agreeEvent T.g xi xk`
  let fac : Fin n → β → ℝ := fun h b =>
    (W.trans (xi h) b) ^ (1 - 2 * T.u) * (W.trans (xj h) b) ^ T.u * (W.trans (xk h) b) ^ T.u *
    (if h ∈ S0 then (T.g (xi h) b) ^ 2 else if h ∈ Sk ∪ Sj then T.g (xi h) b else 1)
  have hfac_nonneg : ∀ h b, 0 ≤ fac h b := fun h b => by
    unfold fac
    have := Real.rpow_nonneg (W.nonneg (xi h) b) (1 - 2 * T.u)
    have := Real.rpow_nonneg (W.nonneg (xj h) b) T.u
    have := Real.rpow_nonneg (W.nonneg (xk h) b) T.u
    have := (T.hg_pos (xi h) b).le
    split_ifs <;> positivity
  have hpt : ∀ y ∈ agreeEvent T.g xi xj ∩ agreeEvent T.g xi xk,
      min ((W.power n).trans xi y) (min ((W.power n).trans xj y) ((W.power n).trans xk y)) ≤
      (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) * ∏ h : Fin n, fac h (y h) := by
    intro y hy
    have hy1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
    have hy2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
    -- `min(a, min(b, c)) ≤ a^{1-2u} b^u c^u`
    have hmin_rpow : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
        min a (min b c) ≤ a ^ (1 - 2 * T.u) * b ^ T.u * c ^ T.u := by
      intro a b c ha hb hc
      set μ := min a (min b c)
      have hμ0 : 0 ≤ μ := le_min ha (le_min hb hc)
      have hμa : μ ≤ a := min_le_left _ _
      have hμb : μ ≤ b := (min_le_right _ _).trans (min_le_left _ _)
      have hμc : μ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
      have h12u : 0 < 1 - 2 * T.u := by linarith [T.hu1]
      have hu0 : 0 ≤ T.u := T.hu0.le
      rcases eq_or_lt_of_le hμ0 with hμz | hμp
      · rw [← hμz]; positivity
      · calc μ = μ ^ (1 - 2 * T.u) * μ ^ T.u * μ ^ T.u := by
              rw [← Real.rpow_add hμp, ← Real.rpow_add hμp]
              have : 1 - 2 * T.u + T.u + T.u = 1 := by ring
              rw [this, Real.rpow_one]
          _ ≤ a ^ (1 - 2 * T.u) * b ^ T.u * c ^ T.u := by
              gcongr
    have hmin := hmin_rpow _ _ _ ((W.power n).nonneg xi y) ((W.power n).nonneg xj y) ((W.power n).nonneg xk y)
    -- Product of agreement factors is `≥ 2^{-2 n^{2/3}}`
    have hprod_ge : (2 : ℝ) ^ (-(2 * (n : ℝ) ^ ((2 : ℝ) / 3))) ≤
        (∏ h ∈ Aij, T.g (xi h) (y h)) * (∏ h ∈ Aik, T.g (xi h) (y h)) := by
      have hmul := mul_le_mul hy1 hy2 (Real.rpow_pos_of_pos zero_lt_two _).le
        (Finset.prod_nonneg fun h _ => (T.hg_pos _ _).le)
      rw [← Real.rpow_add zero_lt_two] at hmul
      convert hmul using 2; ring
    have hprod_eq : (∏ h ∈ Aij, T.g (xi h) (y h)) * (∏ h ∈ Aik, T.g (xi h) (y h)) =
        ∏ h : Fin n, (if h ∈ S0 then (T.g (xi h) (y h)) ^ 2 else if h ∈ Sk ∪ Sj then T.g (xi h) (y h) else 1) := by
      have hAij : ∏ h ∈ Aij, T.g (xi h) (y h) =
          (∏ h ∈ S0, T.g (xi h) (y h)) * (∏ h ∈ Sk, T.g (xi h) (y h)) := by
        have hdisj0k : Disjoint S0 Sk := by
          rw [Finset.disjoint_left]; intro h h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        rw [← Finset.prod_union hdisj0k]; congr 1
        ext h; simp only [S0, Sk, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hAik : ∏ h ∈ Aik, T.g (xi h) (y h) =
          (∏ h ∈ S0, T.g (xi h) (y h)) * (∏ h ∈ Sj, T.g (xi h) (y h)) := by
        rw [← Finset.prod_union (by rw [Finset.disjoint_left]; intro h h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1)]
        congr 1; ext h; simp only [S0, Sj, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [hAij, hAik]
      have hdisj : Disjoint Sk Sj := by
        rw [Finset.disjoint_left]; intro h h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      have hdisj0 : Disjoint S0 (Sk ∪ Sj) := by
        rw [Finset.disjoint_left]; intro h h1 h2
        rcases Finset.mem_union.mp h2 with hk | hj
        · exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_inter.mp h1).2
        · exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp h1).1
      have hrhs : (∏ h : Fin n, if h ∈ S0 then (T.g (xi h) (y h)) ^ 2 else if h ∈ Sk ∪ Sj then T.g (xi h) (y h) else 1) =
          (∏ h ∈ S0, (T.g (xi h) (y h)) ^ 2) * (∏ h ∈ Sk ∪ Sj, T.g (xi h) (y h)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun h => h ∈ S0)]
        congr 1
        · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact Finset.prod_congr rfl fun h hh => by rw [if_pos hh]
        · have h1 : ∀ h ∈ Finset.univ.filter (fun h => h ∉ S0),
              (if h ∈ S0 then (T.g (xi h) (y h)) ^ 2 else if h ∈ Sk ∪ Sj then T.g (xi h) (y h) else 1) =
              if h ∈ Sk ∪ Sj then T.g (xi h) (y h) else 1 := fun h hh => by
            rw [if_neg (Finset.mem_filter.mp hh).2]
          rw [Finset.prod_congr rfl h1, ← Finset.prod_filter]
          congr 1; ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨Finset.disjoint_right.mp hdisj0 h2, h2⟩⟩
      rw [hrhs, Finset.prod_union hdisj, Finset.prod_pow]
      ring
    have h1_le : 1 ≤ (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
        ∏ h : Fin n, (if h ∈ S0 then (T.g (xi h) (y h)) ^ 2 else if h ∈ Sk ∪ Sj then T.g (xi h) (y h) else 1) := by
      rw [← hprod_eq]
      have hmul := mul_le_mul_of_nonneg_left hprod_ge (Real.rpow_pos_of_pos zero_lt_two (2 * (n : ℝ) ^ ((2 : ℝ) / 3))).le
      rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    -- Factor `p_i^{1-2u} p_j^u p_k^u`
    have hpow_fac : ((W.power n).trans xi y) ^ (1 - 2 * T.u) *
        ((W.power n).trans xj y) ^ T.u * ((W.power n).trans xk y) ^ T.u =
        ∏ h : Fin n, ((W.trans (xi h) (y h)) ^ (1 - 2 * T.u) *
          (W.trans (xj h) (y h)) ^ T.u * (W.trans (xk h) (y h)) ^ T.u) := by
      unfold DMC.power
      dsimp only
      rw [prod_rpow' _ _ (fun h => W.nonneg _ _), prod_rpow' _ _ (fun h => W.nonneg _ _),
          prod_rpow' _ _ (fun h => W.nonneg _ _), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    calc min ((W.power n).trans xi y) (min ((W.power n).trans xj y) ((W.power n).trans xk y))
        ≤ (((W.power n).trans xi y) ^ (1 - 2 * T.u) * ((W.power n).trans xj y) ^ T.u * ((W.power n).trans xk y) ^ T.u) * 1 := by
          rw [mul_one]; exact hmin
      _ ≤ (((W.power n).trans xi y) ^ (1 - 2 * T.u) * ((W.power n).trans xj y) ^ T.u * ((W.power n).trans xk y) ^ T.u) *
            ((2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
              ∏ h : Fin n, (if h ∈ S0 then (T.g (xi h) (y h)) ^ 2 else if h ∈ Sk ∪ Sj then T.g (xi h) (y h) else 1)) :=
          mul_le_mul_of_nonneg_left h1_le (mul_nonneg (mul_nonneg
            (Real.rpow_nonneg ((W.power n).nonneg xi y) _) (Real.rpow_nonneg ((W.power n).nonneg xj y) _))
            (Real.rpow_nonneg ((W.power n).nonneg xk y) _))
      _ = (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) * ∏ h : Fin n, fac h (y h) := by
          rw [hpow_fac, mul_left_comm, ← Finset.prod_mul_distrib]
  -- Sum over `y ∈ E_{ij} ∩ E_{ik}` ≤ sum over all `y : Fin n → β` = product over `h : Fin n`
  calc ∑ y ∈ agreeEvent T.g xi xj ∩ agreeEvent T.g xi xk,
        min ((W.power n).trans xi y) (min ((W.power n).trans xj y) ((W.power n).trans xk y))
      ≤ ∑ y ∈ agreeEvent T.g xi xj ∩ agreeEvent T.g xi xk,
          (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) * ∏ h : Fin n, fac h (y h) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ y : Fin n → β, (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) * ∏ h : Fin n, fac h (y h) :=
        Finset.sum_le_univ_sum_of_nonneg fun y =>
          mul_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le (Finset.prod_nonneg fun h _ => hfac_nonneg h (y h))
    _ = (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) * ∏ h : Fin n, ∑ b : β, fac h b := by
        rw [← Finset.mul_sum, ← Fintype.prod_sum]
    _ ≤ (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
          ∏ h : Fin n, (if h ∈ S0 then T.D else if h ∈ Sk ∪ Sj then T.L else T.B) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos zero_lt_two _).le
        have hprod_mono : ∀ (s : Finset (Fin n)) (f g : Fin n → ℝ),
            (∀ h ∈ s, 0 ≤ f h) → (∀ h ∈ s, f h ≤ g h) → ∏ h ∈ s, f h ≤ ∏ h ∈ s, g h := by
          intro s f g hf hfg
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
              (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)) (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
              (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
              (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))
        refine hprod_mono Finset.univ _ _ (fun h _ => Finset.sum_nonneg fun b _ => hfac_nonneg h b) fun h _ => ?_
        -- Bound `∑ b, fac h b` in each of the 4 coordinate types
        by_cases h0 : h ∈ S0
        · rw [if_pos h0]
          have hxj : xj h = xi h := (Finset.mem_filter.mp (Finset.mem_inter.mp h0).1).2.symm
          have hxk : xk h = xi h := (Finset.mem_filter.mp (Finset.mem_inter.mp h0).2).2.symm
          have hsum_eq : ∑ b : β, fac h b = ∑ b : β, W.trans (xi h) b * (T.g (xi h) b) ^ 2 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            unfold fac; rw [if_pos h0, hxj, hxk]
            rcases eq_or_lt_of_le (W.nonneg (xi h) b) with hwz | hwp
            · rw [← hwz, Real.zero_rpow (by linarith [T.hu1])]; simp
            · rw [← Real.rpow_add hwp, ← Real.rpow_add hwp]
              have : 1 - 2 * T.u + T.u + T.u = 1 := by ring
              rw [this, Real.rpow_one]
          rw [hsum_eq]; exact T.hD (xi h)
        · rw [if_neg h0]
          by_cases hkj : h ∈ Sk ∪ Sj
          · rw [if_pos hkj]
            have hsum_eq : ∑ b : β, fac h b =
                ∑ b : β, (W.trans (xi h) b) ^ (1 - T.u) * (W.trans (!(xi h)) b) ^ T.u * T.g (xi h) b := by
              refine Finset.sum_congr rfl fun b _ => ?_
              unfold fac; rw [if_neg h0, if_pos hkj]
              rcases Finset.mem_union.mp hkj with hk | hj
              · have hxj : xj h = xi h := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2.symm
                have hxk : xk h = !(xi h) := by
                  have hne : xi h ≠ xk h := fun heq => (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ h, heq⟩)
                  cases h1 : xi h <;> cases h2 : xk h <;> simp_all
                rw [hxj, hxk]
                rcases eq_or_lt_of_le (W.nonneg (xi h) b) with hwz | hwp
                · rw [← hwz, Real.zero_rpow (by linarith [T.hu1]), Real.zero_rpow (ne_of_gt T.hu0),
                      Real.zero_rpow (by linarith [T.hu1])]; simp
                · rw [← Real.rpow_add hwp]; congr 3; ring
              · have hxk : xk h = xi h := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2.symm
                have hxj : xj h = !(xi h) := by
                  have hne : xi h ≠ xj h := fun heq => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ h, heq⟩)
                  cases h1 : xi h <;> cases h2 : xj h <;> simp_all
                rw [hxj, hxk, mul_right_comm ((W.trans (xi h) b) ^ (1 - 2 * T.u))]
                rcases eq_or_lt_of_le (W.nonneg (xi h) b) with hwz | hwp
                · rw [← hwz, Real.zero_rpow (by linarith [T.hu1]), Real.zero_rpow (ne_of_gt T.hu0),
                      Real.zero_rpow (by linarith [T.hu1])]; simp
                · rw [← Real.rpow_add hwp]; congr 3; ring
            rw [hsum_eq]; exact T.hL (xi h)
          · rw [if_neg hkj]
            have hxj : xj h = !(xi h) := by
              have hne : xi h ≠ xj h := fun heq => by
                by_cases heqk : xi h = xk h
                · exact h0 (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ h, heq⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ h, heqk⟩⟩)
                · exact hkj (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ h, heq⟩,
                     fun hm => heqk (Finset.mem_filter.mp hm).2⟩))
              cases h1 : xi h <;> cases h2 : xj h <;> simp_all
            have hxk : xk h = !(xi h) := by
              have hne : xi h ≠ xk h := fun heq => by
                by_cases heqj : xi h = xj h
                · exact h0 (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ h, heqj⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ h, heq⟩⟩)
                · exact hkj (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ h, heq⟩,
                     fun hm => heqj (Finset.mem_filter.mp hm).2⟩))
              cases h1 : xi h <;> cases h2 : xk h <;> simp_all
            have hsum_eq : ∑ b : β, fac h b =
                ∑ b : β, (W.trans (xi h) b) ^ (1 - 2 * T.u) * (W.trans (!(xi h)) b) ^ (2 * T.u) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              unfold fac; rw [if_neg h0, if_neg hkj, mul_one, hxj, hxk, mul_assoc]
              rcases eq_or_lt_of_le (W.nonneg (!(xi h)) b) with hwz | hwp
              · rw [← hwz, Real.zero_rpow (ne_of_gt T.hu0), Real.zero_rpow (by linarith [T.hu0])]; simp
              · rw [← Real.rpow_add hwp]; congr 2; ring
            rw [hsum_eq]; exact T.hB (xi h)
    _ = (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
          T.D ^ ((n : ℝ) - (d : ℝ) - (m : ℝ) / 2) *
          T.B ^ ((d : ℝ) - (m : ℝ) / 2) *
          T.L ^ (m : ℝ) := by
        -- Evaluate product of constants over `S0`, `Sk ∪ Sj`, `Si`
        have hdisj : Disjoint Sk Sj := by
          rw [Finset.disjoint_left]; intro h h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
        have hdisj0 : Disjoint S0 (Sk ∪ Sj) := by
          rw [Finset.disjoint_left]; intro h h1 h2
          rcases Finset.mem_union.mp h2 with hk | hj
          · exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_inter.mp h1).2
          · exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp h1).1
        have hprod_const : (∏ h : Fin n, if h ∈ S0 then T.D else if h ∈ Sk ∪ Sj then T.L else T.B) =
            T.D ^ S0.card * T.L ^ (Sk ∪ Sj).card * T.B ^ Si.card := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun h => h ∈ S0)]
          have hpart1 : (∏ h ∈ Finset.univ.filter (fun h => h ∈ S0),
              if h ∈ S0 then T.D else if h ∈ Sk ∪ Sj then T.L else T.B) = T.D ^ S0.card := by
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
            rw [Finset.prod_congr rfl (fun h hh => if_pos hh), Finset.prod_const]
          have hpart2 : (∏ h ∈ Finset.univ.filter (fun h => h ∉ S0),
              if h ∈ S0 then T.D else if h ∈ Sk ∪ Sj then T.L else T.B) =
              T.L ^ (Sk ∪ Sj).card * T.B ^ Si.card := by
            rw [← Finset.prod_filter_mul_prod_filter_not _ (fun h => h ∈ Sk ∪ Sj)]
            congr 1
            · have hf : (Finset.univ.filter (fun h => h ∉ S0)).filter (fun h => h ∈ Sk ∪ Sj) = Sk ∪ Sj := by
                ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun h => h.2, fun h => ⟨Finset.disjoint_right.mp hdisj0 h, h⟩⟩
              rw [hf]
              rw [Finset.prod_congr rfl (fun h hh => by rw [if_neg (Finset.disjoint_right.mp hdisj0 hh), if_pos hh]),
                  Finset.prod_const]
            · have hf : (Finset.univ.filter (fun h => h ∉ S0)).filter (fun h => h ∉ Sk ∪ Sj) = Si := by
                ext h; simp only [Si, S0, Sk, Sj, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_compl, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
                tauto
              rw [hf]
              rw [Finset.prod_congr rfl (fun h hh => by
                have hnot0 : h ∉ S0 := by
                  simp only [Si, S0, Finset.mem_compl, Finset.mem_union, Finset.mem_inter] at hh ⊢; tauto
                have hnotkj : h ∉ Sk ∪ Sj := by
                  simp only [Si, Sk, Sj, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff] at hh ⊢; tauto
                rw [if_neg hnot0, if_neg hnotkj]), Finset.prod_const]
          rw [hpart1, hpart2]; ring
        rw [hprod_const, Finset.card_union_of_disjoint hdisj, add_comm Sk.card Sj.card, hcard_Sj_Sk]
        have hS0_real : (S0.card : ℝ) = (n : ℝ) - (d : ℝ) - (m : ℝ) / 2 := by
          have : (S0.card : ℝ) + (Si.card : ℝ) + (Sj.card : ℝ) + (Sk.card : ℝ) = (n : ℝ) := by exact_mod_cast hcard_all
          have h1 : (Si.card : ℝ) + (Sj.card : ℝ) = (d : ℝ) := by exact_mod_cast hcard_Si_Sj
          have h2 : (Si.card : ℝ) + (Sk.card : ℝ) = (d : ℝ) := by exact_mod_cast hcard_Si_Sk
          have h3 : (Sj.card : ℝ) + (Sk.card : ℝ) = (m : ℝ) := by exact_mod_cast hcard_Sj_Sk
          linarith
        have hSi_real : (Si.card : ℝ) = (d : ℝ) - (m : ℝ) / 2 := by
          have h1 : (Si.card : ℝ) + (Sj.card : ℝ) = (d : ℝ) := by exact_mod_cast hcard_Si_Sj
          have h2 : (Si.card : ℝ) + (Sk.card : ℝ) = (d : ℝ) := by exact_mod_cast hcard_Si_Sk
          have h3 : (Sj.card : ℝ) + (Sk.card : ℝ) = (m : ℝ) := by exact_mod_cast hcard_Sj_Sk
          linarith
        rw [← Real.rpow_natCast T.D, ← Real.rpow_natCast T.L, ← Real.rpow_natCast T.B,
            hS0_real, hSi_real]
        ring

/-- Finite Chebyshev inequality for a product distribution `∏_h μ_h(y_h)` and additive statistic
    `∑_h f_h(y_h)` with zero mean `∑_b μ_h(b) f_h(b) = 0` and variance bound `∑_b μ_h(b) f_h(b)^2 ≤ σ²`:
    `∑_{y : |∑_h f_h(y_h)| > t} ∏_h μ_h(y_h) ≤ n σ² / t²`. -/
lemma product_chebyshev {β : Type*} [Fintype β] {n : ℕ}
    (μ : Fin n → β → ℝ) (hμ0 : ∀ h b, 0 ≤ μ h b) (hμ1 : ∀ h, ∑ b : β, μ h b = 1)
    (f : Fin n → β → ℝ) (hmean : ∀ h, ∑ b : β, μ h b * f h b = 0)
    {σsq t : ℝ} (hvar : ∀ h, ∑ b : β, μ h b * (f h b) ^ 2 ≤ σsq) (ht : 0 < t) :
    (∑ y ∈ Finset.univ.filter (fun y : Fin n → β => t < |∑ h : Fin n, f h (y h)|),
      ∏ h : Fin n, μ h (y h)) ≤ (n : ℝ) * σsq / t ^ 2 := by
  -- Compute exact second moment `∑_y (∏_h μ_h(y_h)) (∑_h f_h(y_h))² = ∑_h ∑_b μ_h(b) f_h(b)²`
  have hsecond : ∑ y : Fin n → β, (∏ h : Fin n, μ h (y h)) * (∑ h : Fin n, f h (y h)) ^ 2 =
      ∑ h : Fin n, ∑ b : β, μ h b * (f h b) ^ 2 := by
    have hexp : ∀ y : Fin n → β, (∑ h : Fin n, f h (y h)) ^ 2 =
        ∑ h₁ : Fin n, ∑ h₂ : Fin n, f h₁ (y h₁) * f h₂ (y h₂) := fun y => by
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h₁)]
    have hdiag : (∑ y : Fin n → β, (∏ h : Fin n, μ h (y h)) * (f h₁ (y h₁) * f h₁ (y h₁))) =
        ∑ b : β, μ h₁ b * (f h₁ b) ^ 2 := by
      have hfac : ∀ y : Fin n → β, (∏ h : Fin n, μ h (y h)) * (f h₁ (y h₁) * f h₁ (y h₁)) =
          ∏ h : Fin n, (if h = h₁ then μ h (y h) * (f h (y h)) ^ 2 else μ h (y h)) := by
        intro y
        conv_lhs => rw [← Finset.mul_prod_erase Finset.univ (fun h => μ h (y h)) (Finset.mem_univ h₁)]
        conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h₁)]
        simp only [↓reduceIte]
        have hcongr : ∏ h ∈ Finset.univ.erase h₁, (if h = h₁ then μ h (y h) * (f h (y h)) ^ 2 else μ h (y h)) =
            ∏ h ∈ Finset.univ.erase h₁, μ h (y h) :=
          Finset.prod_congr rfl fun h hh => if_neg (Finset.ne_of_mem_erase hh)
        rw [hcongr, sq]; ring
      simp_rw [hfac]
      rw [← Fintype.prod_sum (fun h b => if h = h₁ then μ h b * (f h b) ^ 2 else μ h b)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h₁)]
      simp only [↓reduceIte]
      have hone : ∏ h ∈ Finset.univ.erase h₁, ∑ b : β, (if h = h₁ then μ h b * (f h b) ^ 2 else μ h b) = 1 :=
        Finset.prod_eq_one fun h hh => by simp [Finset.ne_of_mem_erase hh, hμ1 h]
      rw [hone, mul_one]
    have hoff : ∑ h₂ ∈ Finset.univ.erase h₁,
        ∑ y : Fin n → β, (∏ h : Fin n, μ h (y h)) * (f h₁ (y h₁) * f h₂ (y h₂)) = 0 := by
      refine Finset.sum_eq_zero fun h₂ hh₂ => ?_
      have hne : h₂ ≠ h₁ := Finset.ne_of_mem_erase hh₂
      have hfac : ∀ y : Fin n → β, (∏ h : Fin n, μ h (y h)) * (f h₁ (y h₁) * f h₂ (y h₂)) =
          ∏ h : Fin n, (if h = h₁ then μ h (y h) * f h (y h)
                        else if h = h₂ then μ h (y h) * f h (y h) else μ h (y h)) := by
        intro y
        conv_lhs =>
          rw [← Finset.mul_prod_erase Finset.univ (fun h => μ h (y h)) (Finset.mem_univ h₁),
              ← Finset.mul_prod_erase (Finset.univ.erase h₁) (fun h => μ h (y h)) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ h₂⟩)]
        conv_rhs =>
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h₁),
              ← Finset.mul_prod_erase (Finset.univ.erase h₁) _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ h₂⟩)]
        simp only [↓reduceIte, hne]
        have hcongr : ∏ h ∈ (Finset.univ.erase h₁).erase h₂,
            (if h = h₁ then μ h (y h) * f h (y h) else if h = h₂ then μ h (y h) * f h (y h) else μ h (y h)) =
            ∏ h ∈ (Finset.univ.erase h₁).erase h₂, μ h (y h) :=
          Finset.prod_congr rfl fun h hh => by
            rw [if_neg (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hh)),
                if_neg (Finset.ne_of_mem_erase hh)]
        rw [hcongr]; ring
      simp_rw [hfac]
      rw [← Fintype.prod_sum (fun h b => if h = h₁ then μ h b * f h b else if h = h₂ then μ h b * f h b else μ h b)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h₁)]
      simp only [↓reduceIte, hmean h₁, zero_mul]
    rw [hdiag, hoff, add_zero]
  -- Markov's inequality on `(|∑ f_h|)^2 ≥ t^2`
  have hmarkov : t ^ 2 * (∑ y ∈ Finset.univ.filter (fun y : Fin n → β => t < |∑ h : Fin n, f h (y h)|),
      ∏ h : Fin n, μ h (y h)) ≤
      ∑ y : Fin n → β, (∏ h : Fin n, μ h (y h)) * (∑ h : Fin n, f h (y h)) ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ y ∈ Finset.univ.filter (fun y : Fin n → β => t < |∑ h : Fin n, f h (y h)|),
          t ^ 2 * ∏ h : Fin n, μ h (y h)
        ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin n → β => t < |∑ h : Fin n, f h (y h)|),
            (∏ h : Fin n, μ h (y h)) * (∑ h : Fin n, f h (y h)) ^ 2 := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hlt := (Finset.mem_filter.mp hy).2
          have hsq : t ^ 2 ≤ (∑ h : Fin n, f h (y h)) ^ 2 := by
            nlinarith [hlt, ht, sq_abs (∑ h : Fin n, f h (y h))]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hsq (Finset.prod_nonneg fun h _ => hμ0 h (y h))
      _ ≤ ∑ y : Fin n → β, (∏ h : Fin n, μ h (y h)) * (∑ h : Fin n, f h (y h)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun y =>
            mul_nonneg (Finset.prod_nonneg fun h _ => hμ0 h (y h)) (sq_nonneg _)
  have hvar_sum : ∑ h : Fin n, ∑ b : β, μ h b * (f h b) ^ 2 ≤ (n : ℝ) * σsq := by
    calc ∑ h : Fin n, ∑ b : β, μ h b * (f h b) ^ 2 ≤ ∑ _h : Fin n, σsq := Finset.sum_le_sum fun h _ => hvar h
      _ = (n : ℝ) * σsq := by simp
  rw [le_div_iff₀ (sq_pos_of_pos ht), mul_comm]
  linarith [hmarkov, hsecond, hvar_sum]

/-- Step 1 of Theorem 4: restricted pair-overlap lower bound for equal-weight codewords
    `xi, xj` at Hamming distance `d`. -/
lemma step1_restricted_pair_overlap {β : Type*} [Fintype β] [DecidableEq β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) (T : AdmissibleTilt W) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ (n : ℕ), n₀ ≤ n →
      ∀ (xi xj : Fin n → Bool),
        (Finset.univ.filter fun h => xi h = true).card = (Finset.univ.filter fun h => xj h = true).card →
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3)) * (bhatt W) ^ (hammingDist xi xj) ≤
          ∑ y ∈ agreeEvent T.g xi xj, min ((W.power n).trans xi y) ((W.power n).trans xj y) := by
  classical
  -- Variance bounds `σg²` and `σΛ²`
  let σgSq : ℝ := max (∑ b : β, W.trans false b * (log2 (T.g false b)) ^ 2)
                      (∑ b : β, W.trans true b * (log2 (T.g true b)) ^ 2)
  let σΛSq : ℝ := ∑ b : β,
    if W.trans false b = 0 ∨ W.trans true b = 0 then 0
    else (Real.sqrt (W.trans false b * W.trans true b) / bhatt W) *
      (log2 (W.trans false b / W.trans true b)) ^ 2
  have hσg0 : 0 ≤ σgSq := le_trans (Finset.sum_nonneg fun b _ => mul_nonneg (W.nonneg false b) (sq_nonneg _)) (le_max_left _ _)
  have hσΛ0 : 0 ≤ σΛSq := Finset.sum_nonneg fun b _ => by
    split_ifs; · exact le_rfl
    · have := hW.1; positivity
  let Mvar := max σgSq σΛSq
  let n₀ : ℕ := max 1 (Nat.ceil ((4 * Mvar) ^ 3) + 1)
  refine ⟨n₀, le_max_left _ _, fun n hn xi xj heqw => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_bound : (n : ℝ) * Mvar / ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 ≤ 1 / 4 := by
    have hpow : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
    rw [hpow, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
    have h4M : (4 * Mvar) ^ 3 ≤ (n : ℝ) := by
      have h1 : Nat.ceil ((4 * Mvar) ^ 3) ≤ n := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h4M_le : 4 * Mvar ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have hnonneg : 0 ≤ 4 * Mvar := by linarith [le_max_left σgSq σΛSq]
      have h1 := Real.rpow_le_rpow (by positivity) h4M (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast (4 * Mvar), ← Real.rpow_mul hnonneg] at h1
      norm_num at h1; exact h1
    have hsplit : (n : ℝ) ^ ((4 : ℝ) / 3) = (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [show (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) by rw [Real.rpow_one],
          ← Real.rpow_add hn_pos]; congr 1; norm_num
    rw [hsplit]
    nlinarith [hn_pos]
  -- Define coordinate tilted distribution `μ h b`
  let μ : Fin n → β → ℝ := fun h b =>
    if xi h = xj h then W.trans (xi h) b
    else Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W
  have hμ0 : ∀ h b, 0 ≤ μ h b := fun h b => by
    unfold μ; split_ifs
    · exact W.nonneg _ _
    · exact div_nonneg (Real.sqrt_nonneg _) hW.1.le
  have hμ1 : ∀ h, ∑ b : β, μ h b = 1 := fun h => by
    unfold μ; split_ifs with heq
    · exact W.sum_one _
    · rw [← Finset.sum_div]
      have hne : xi h ≠ xj h := heq
      have hsum : ∑ b : β, Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) = bhatt W := by
        rw [pair_bhatt W (xi h) (xj h), agree, if_neg hne]
      rw [hsum, div_self (ne_of_gt hW.1)]
  -- Coordinate function `fg h b` for agreement tilt log
  let fg : Fin n → β → ℝ := fun h b => if xi h = xj h then log2 (T.g (xi h) b) else 0
  have hfg_mean : ∀ h, ∑ b : β, μ h b * fg h b = 0 := fun h => by
    unfold μ fg; split_ifs with heq
    · exact T.hg_mean (xi h)
    · simp
  have hfg_var : ∀ h, ∑ b : β, μ h b * (fg h b) ^ 2 ≤ Mvar := fun h => by
    unfold μ fg; split_ifs with heq
    · cases xi h
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
    · simp; exact le_trans hσg0 (le_max_left _ _)
  -- Coordinate function `fΛ h b` for LLR (centered by orientation!)
  let μ01 : ℝ := ∑ b : β, (if W.trans false b = 0 ∨ W.trans true b = 0 then 0
      else (Real.sqrt (W.trans false b * W.trans true b) / bhatt W) * log2 (W.trans false b / W.trans true b))
  let fΛ : Fin n → β → ℝ := fun h b =>
    if xi h = xj h then 0
    else if W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0 then 0
    else log2 (W.trans (xi h) b / W.trans (xj h) b) - (if xi h = false then μ01 else -μ01)
  -- Since `xi, xj` have equal weight, `#{h : xi h = false ∧ xj h = true} = #{h : xi h = true ∧ xj h = false}`
  have hbal : (Finset.univ.filter fun h : Fin n => xi h = false ∧ xj h = true).card =
      (Finset.univ.filter fun h : Fin n => xi h = true ∧ xj h = false).card := by
    have h1 : (Finset.univ.filter fun h : Fin n => xi h = true).card =
        (Finset.univ.filter fun h : Fin n => xi h = true ∧ xj h = true).card +
        (Finset.univ.filter fun h : Fin n => xi h = true ∧ xj h = false).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext h; simp; cases xj h <;> simp
      · rw [Finset.disjoint_left]; intro h h1 h2; simp at h1 h2; exact Bool.noConfusion (h1.2.symm.trans h2.2)
    have h2 : (Finset.univ.filter fun h : Fin n => xj h = true).card =
        (Finset.univ.filter fun h : Fin n => xi h = true ∧ xj h = true).card +
        (Finset.univ.filter fun h : Fin n => xi h = false ∧ xj h = true).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext h; simp; cases xi h <;> simp
      · rw [Finset.disjoint_left]; intro h h1 h2; simp at h1 h2; exact Bool.noConfusion (h1.1.symm.trans h2.1)
    omega
  -- Notice `∑_h fΛ h (y h) = ∑_{h : xi h ≠ xj h} log₂(W(y_h|xi_h)/W(y_h|xj_h))` whenever `∏_h μ h (y h) > 0`!
  -- Because the constant offsets `μ01` and `-μ01` cancel by `hbal`!
  have hfΛ_mean : ∀ h, ∑ b : β, μ h b * fΛ h b = 0 := fun h => by
    unfold μ fΛ
    by_cases heq : xi h = xj h
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      have hsum_zero : ∀ (c : ℝ),
          (∑ b : β, (Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W) *
            (if W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0 then 0
             else log2 (W.trans (xi h) b / W.trans (xj h) b) - c)) =
          (∑ b : β, if W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0 then 0
            else (Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W) *
              log2 (W.trans (xi h) b / W.trans (xj h) b)) - c := by
        intro c
        have h1 : ∑ b : β, (Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W) *
            (if W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0 then 0
             else log2 (W.trans (xi h) b / W.trans (xj h) b) - c) =
            (∑ b : β, if W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0 then 0
              else (Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W) *
                log2 (W.trans (xi h) b / W.trans (xj h) b)) -
            c * (∑ b : β, Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hz : W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0
          · rw [if_pos hz, if_pos hz, mul_zero, zero_sub]
            rcases hz with h0 | h0 <;> simp [h0]
          · rw [if_neg hz, if_neg hz]; ring
        rw [h1]
        have hsum1 : ∑ b : β, Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W = 1 := by
          rw [← Finset.sum_div, pair_bhatt W (xi h) (xj h), agree, if_neg heq, div_self (ne_of_gt hW.1)]
        rw [hsum1, mul_one]
      rw [hsum_zero]
      cases hxi : xi h <;> cases hxj : xj h
      · exact absurd (hxi.trans hxj.symm) heq
      · simp [μ01]
      · simp only [Bool.true_eq_false, ↓reduceIte, sub_neg_eq_add]
        have hflip : (∑ b : β, if W.trans true b = 0 ∨ W.trans false b = 0 then 0
            else (Real.sqrt (W.trans true b * W.trans false b) / bhatt W) *
              log2 (W.trans true b / W.trans false b)) = -μ01 := by
          unfold μ01
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hz : W.trans false b = 0 ∨ W.trans true b = 0
          · have hz' : W.trans true b = 0 ∨ W.trans false b = 0 := hz.symm
            rw [if_pos hz, if_pos hz', neg_zero]
          · have hz' : ¬ (W.trans true b = 0 ∨ W.trans false b = 0) := fun h => hz h.symm
            rw [if_neg hz, if_neg hz']
            push Not at hz
            rw [mul_comm (W.trans true b), log2_div hz.2 hz.1, log2_div hz.1 hz.2]
            ring
        rw [hflip, neg_add_cancel]
      · exact absurd (hxi.trans hxj.symm) heq
  have hfΛ_var : ∀ h, ∑ b : β, μ h b * (fΛ h b) ^ 2 ≤ Mvar := fun h => by
    -- `Var(X - E[X]) = E[X²] - (E[X])² ≤ E[X²] = σΛSq ≤ Mvar`
    unfold μ fΛ
    by_cases heq : xi h = xj h
    · simp [heq]; exact le_trans hσΛ0 (le_max_right _ _)
    · simp only [heq, ↓reduceIte]
      set c := if xi h = false then μ01 else -μ01
      have hvar_le : ∑ b : β, (Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W) *
          (if W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0 then 0
           else log2 (W.trans (xi h) b / W.trans (xj h) b) - c) ^ 2 ≤ σΛSq := by
        have hmean_c : ∑ b : β, (if W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0 then 0
            else (Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W) *
              log2 (W.trans (xi h) b / W.trans (xj h) b)) = c := by
          have hm := hfΛ_mean h
          unfold μ fΛ at hm; simp only [heq, ↓reduceIte] at hm
          have h1 : ∑ b : β, (Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W) *
              (if W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0 then 0
               else log2 (W.trans (xi h) b / W.trans (xj h) b) - c) =
              (∑ b : β, if W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0 then 0
                else (Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W) *
                  log2 (W.trans (xi h) b / W.trans (xj h) b)) - c := by
            have hsum1 : ∑ b : β, Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W = 1 := by
              rw [← Finset.sum_div, pair_bhatt W (xi h) (xj h), agree, if_neg heq, div_self (ne_of_gt hW.1)]
            conv_rhs => rw [← mul_one c, ← hsum1]
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hz : W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0
            · rw [if_pos hz, if_pos hz, mul_zero, zero_sub]
              rcases hz with h0 | h0 <;> simp [h0]
            · rw [if_neg hz, if_neg hz]; ring
          linarith
        have hsum1 : ∑ b : β, Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W = 1 := by
          rw [← Finset.sum_div, pair_bhatt W (xi h) (xj h), agree, if_neg heq, div_self (ne_of_gt hW.1)]
        have hexpand : ∑ b : β, (Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W) *
            (if W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0 then 0
             else log2 (W.trans (xi h) b / W.trans (xj h) b) - c) ^ 2 =
            (∑ b : β, if W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0 then 0
              else (Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W) *
                (log2 (W.trans (xi h) b / W.trans (xj h) b)) ^ 2) - c ^ 2 := by
          have hpt : ∀ b : β, (Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W) *
              (if W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0 then 0
               else log2 (W.trans (xi h) b / W.trans (xj h) b) - c) ^ 2 =
              (if W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0 then 0
               else (Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W) *
                 (log2 (W.trans (xi h) b / W.trans (xj h) b)) ^ 2) -
              2 * c * (if W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0 then 0
               else (Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W) *
                 log2 (W.trans (xi h) b / W.trans (xj h) b)) +
              c ^ 2 * (Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W) := by
            intro b
            by_cases hz : W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0
            · rw [if_pos hz, if_pos hz, if_pos hz]
              rcases hz with h0 | h0 <;> simp [h0]
            · rw [if_neg hz, if_neg hz, if_neg hz]; ring
          simp_rw [hpt]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmean_c, hsum1]
          ring
        have hσeq : (∑ b : β, if W.trans (xi h) b = 0 ∨ W.trans (xj h) b = 0 then 0
            else (Real.sqrt (W.trans (xi h) b * W.trans (xj h) b) / bhatt W) *
              (log2 (W.trans (xi h) b / W.trans (xj h) b)) ^ 2) = σΛSq := by
          unfold σΛSq
          refine Finset.sum_congr rfl fun b _ => ?_
          cases hxi : xi h <;> cases hxj : xj h
          · exact absurd (hxi.trans hxj.symm) heq
          · rfl
          · by_cases hz : W.trans false b = 0 ∨ W.trans true b = 0
            · rw [if_pos hz, if_pos hz.symm]
            · rw [if_neg hz, if_neg (fun h => hz h.symm)]
              push Not at hz
              rw [mul_comm (W.trans true b), log2_div hz.2 hz.1, log2_div hz.1 hz.2]
              ring
          · exact absurd (hxi.trans hxj.symm) heq
        rw [hexpand, hσeq]
        nlinarith [sq_nonneg c]
      exact hvar_le.trans (le_max_right _ _)
  -- Apply `product_chebyshev` to `fg` and `fΛ` with `t = n^{2/3}`
  have ht_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  have hcheb_g := (product_chebyshev μ hμ0 hμ1 fg hfg_mean hfg_var ht_pos).trans hM_bound
  have hcheb_Λ := (product_chebyshev μ hμ0 hμ1 fΛ hfΛ_mean hfΛ_var ht_pos).trans hM_bound
  -- Define good set `G`
  let BadG : Finset (Fin n → β) := Finset.univ.filter fun y => (n : ℝ) ^ ((2 : ℝ) / 3) < |∑ h : Fin n, fg h (y h)|
  let BadΛ : Finset (Fin n → β) := Finset.univ.filter fun y => (n : ℝ) ^ ((2 : ℝ) / 3) < |∑ h : Fin n, fΛ h (y h)|
  let G : Finset (Fin n → β) := (BadG ∪ BadΛ)ᶜ
  have hμ_tot : ∑ y : Fin n → β, ∏ h : Fin n, μ h (y h) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun h _ => hμ1 h
  have hG_mass : (1 / 2 : ℝ) ≤ ∑ y ∈ G, ∏ h : Fin n, μ h (y h) := by
    have hcomp : (∑ y ∈ G, ∏ h : Fin n, μ h (y h)) + (∑ y ∈ BadG ∪ BadΛ, ∏ h : Fin n, μ h (y h)) = 1 := by
      rw [← Finset.sum_union disjoint_compl_left]
      have huniv : G ∪ (BadG ∪ BadΛ) = Finset.univ := by ext y; simp [G]; tauto
      rw [huniv, hμ_tot]
    have hunion : (∑ y ∈ BadG ∪ BadΛ, ∏ h : Fin n, μ h (y h)) ≤
        (∑ y ∈ BadG, ∏ h : Fin n, μ h (y h)) + (∑ y ∈ BadΛ, ∏ h : Fin n, μ h (y h)) := by
      have h := Finset.sum_union_inter (s₁ := BadG) (s₂ := BadΛ) (f := fun y : Fin n → β => ∏ h : Fin n, μ h (y h))
      have hnn : 0 ≤ ∑ y ∈ BadG ∩ BadΛ, ∏ h : Fin n, μ h (y h) :=
        Finset.sum_nonneg fun y _ => Finset.prod_nonneg fun h _ => hμ0 h (y h)
      linarith
    linarith
  -- Every `y ∈ G` with `∏ h, μ h (y h) > 0` lies in `agreeEvent T.g xi xj` and has
  -- `min(p_i y, p_j y) ≥ 2^{-n^{2/3}} * z^d * ∏ h, μ h (y h)`
  have hG_sub : ∀ y ∈ G, y ∈ agreeEvent T.g xi xj := by
    intro y hy
    have hnot : y ∉ BadG := fun h => (Finset.mem_compl.mp hy) (Finset.mem_union_left _ h)
    have hle : |∑ h : Fin n, fg h (y h)| ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
      simp only [BadG, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
    have hge : -(n : ℝ) ^ ((2 : ℝ) / 3) ≤ ∑ h : Fin n, fg h (y h) := (abs_le.mp hle).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
    have hsum_log : ∑ h : Fin n, fg h (y h) =
        log2 (∏ h ∈ Finset.univ.filter (fun h : Fin n => xi h = xj h), T.g (xi h) (y h)) := by
      unfold fg
      rw [← Finset.sum_filter]
      have hpos : ∀ h ∈ Finset.univ.filter (fun h : Fin n => xi h = xj h), T.g (xi h) (y h) ≠ 0 :=
        fun h _ => ne_of_gt (T.hg_pos _ _)
      unfold log2
      rw [Real.log_prod hpos, Finset.sum_div]
    rw [hsum_log] at hge
    have hprod_pos : 0 < ∏ h ∈ Finset.univ.filter (fun h : Fin n => xi h = xj h), T.g (xi h) (y h) :=
      Finset.prod_pos fun h _ => T.hg_pos _ _
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hge
    rwa [two_rpow_log2 hprod_pos] at hpow
  -- Pointwise lower bound on `min(p_i y, p_j y)` for `y ∈ G`
  have hG_pt : ∀ y ∈ G,
      (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3)) * (bhatt W) ^ (hammingDist xi xj) * (∏ h : Fin n, μ h (y h)) ≤
      min ((W.power n).trans xi y) ((W.power n).trans xj y) := by
    intro y hy
    rcases eq_or_lt_of_le (Finset.prod_nonneg fun h _ => hμ0 h (y h)) with hμz | hμp
    · rw [← hμz, mul_zero]; exact le_min ((W.power n).nonneg xi y) ((W.power n).nonneg xj y)
    · -- All coordinates have `μ h (y h) > 0`, hence `W.trans (xi h) (y h) > 0` and `W.trans (xj h) (y h) > 0`
      have hcoord_pos : ∀ h : Fin n, 0 < W.trans (xi h) (y h) ∧ 0 < W.trans (xj h) (y h) := by
        intro h
        have hμh : 0 < μ h (y h) := by
          by_contra hle
          have h0 : μ h (y h) = 0 := le_antisymm (not_lt.mp hle) (hμ0 h (y h))
          have := Finset.prod_eq_zero (f := fun h => μ h (y h)) (Finset.mem_univ h) h0
          linarith
        unfold μ at hμh
        split_ifs at hμh with heq
        · rw [← heq]; exact ⟨hμh, hμh⟩
        · have hs : 0 < Real.sqrt (W.trans (xi h) (y h) * W.trans (xj h) (y h)) := by
            have := (div_pos_iff_of_pos_right hW.1).mp hμh; exact this
          have hmul := Real.sqrt_pos.mp hs
          have h0 := W.nonneg (xi h) (y h); have h1 := W.nonneg (xj h) (y h)
          exact ⟨lt_of_le_of_ne h0 (fun hz => by rw [← hz, zero_mul] at hmul; linarith),
                 lt_of_le_of_ne h1 (fun hz => by rw [← hz, mul_zero] at hmul; linarith)⟩
      have hpi_pos : 0 < (W.power n).trans xi y := by unfold DMC.power; dsimp only; exact Finset.prod_pos fun h _ => (hcoord_pos h).1
      have hpj_pos : 0 < (W.power n).trans xj y := by unfold DMC.power; dsimp only; exact Finset.prod_pos fun h _ => (hcoord_pos h).2
      -- `z^d * ∏ h, μ h (y h) = √(p_i y * p_j y)`
      have hsqrt_eq : (bhatt W) ^ (hammingDist xi xj) * (∏ h : Fin n, μ h (y h)) =
          Real.sqrt ((W.power n).trans xi y * (W.power n).trans xj y) := by
        have hfac : (bhatt W) ^ (hammingDist xi xj) * (∏ h : Fin n, μ h (y h)) =
            ∏ h : Fin n, Real.sqrt (W.trans (xi h) (y h) * W.trans (xj h) (y h)) := by
          have hpow : (bhatt W) ^ (hammingDist xi xj) =
              ∏ h : Fin n, (if xi h = xj h then 1 else bhatt W) := by
            unfold hammingDist
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun h => xi h = xj h)]
            have h1 : ∏ h ∈ Finset.univ.filter (fun h => xi h = xj h), (if xi h = xj h then (1 : ℝ) else bhatt W) = 1 :=
              Finset.prod_eq_one fun h hh => if_pos (Finset.mem_filter.mp hh).2
            have h2 : ∏ h ∈ Finset.univ.filter (fun h => ¬ xi h = xj h), (if xi h = xj h then (1 : ℝ) else bhatt W) =
                (bhatt W) ^ (Finset.univ.filter (fun h => xi h ≠ xj h)).card := by
              rw [Finset.prod_congr rfl (fun h hh => if_neg (Finset.mem_filter.mp hh).2), Finset.prod_const]
            rw [h1, one_mul, h2]
          rw [hpow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun h _ => ?_
          unfold μ; split_ifs with heq
          · rw [one_mul, heq, Real.sqrt_mul_self (W.nonneg _ _)]
          · exact mul_div_cancel₀ _ (ne_of_gt hW.1)
        rw [hfac]
        unfold DMC.power; dsimp only
        rw [← Finset.prod_mul_distrib, Real.sqrt_prod Finset.univ (fun h _ => mul_nonneg (W.nonneg _ _) (W.nonneg _ _))]
      -- `∑ h, fΛ h (y h) = log₂(p_i y / p_j y)`
      have hLLR_eq : ∑ h : Fin n, fΛ h (y h) = log2 ((W.power n).trans xi y / (W.power n).trans xj y) := by
        have h1 : ∑ h : Fin n, fΛ h (y h) =
            (∑ h : Fin n, log2 (W.trans (xi h) (y h) / W.trans (xj h) (y h))) -
            (∑ h : Fin n, if xi h = xj h then 0 else if xi h = false then μ01 else -μ01) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun h _ => ?_
          unfold fΛ
          by_cases heq : xi h = xj h
          · rw [if_pos heq, if_pos heq, sub_zero, heq, div_self (ne_of_gt (hcoord_pos h).2), log2_one]
          · rw [if_neg heq, if_neg heq]
            have hnz : ¬ (W.trans (xi h) (y h) = 0 ∨ W.trans (xj h) (y h) = 0) := by
              push Not; exact ⟨ne_of_gt (hcoord_pos h).1, ne_of_gt (hcoord_pos h).2⟩
            rw [if_neg hnz]
        have hcancel : (∑ h : Fin n, if xi h = xj h then 0 else if xi h = false then μ01 else -μ01) = 0 := by
          have hpt : ∀ h : Fin n, (if xi h = xj h then (0 : ℝ) else if xi h = false then μ01 else -μ01) =
              (if xi h = false ∧ xj h = true then μ01 else 0) -
              (if xi h = true ∧ xj h = false then μ01 else 0) := by
            intro h; cases xi h <;> cases xj h <;> simp
          simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hbal, sub_self]
        rw [h1, hcancel, sub_zero]
        unfold DMC.power log2; dsimp only
        rw [← Finset.prod_div_distrib, Real.log_prod (fun h _ => div_ne_zero (ne_of_gt (hcoord_pos h).1) (ne_of_gt (hcoord_pos h).2)),
            Finset.sum_div]
      -- From `y ∉ BadΛ`, `|log₂(p_i y / p_j y)| ≤ n^{2/3}`
      have hnotΛ : y ∉ BadΛ := fun h => (Finset.mem_compl.mp hy) (Finset.mem_union_right _ h)
      have hΛle : |log2 ((W.power n).trans xi y / (W.power n).trans xj y)| ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← hLLR_eq]
        simp only [BadΛ, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotΛ; exact hnotΛ
      rw [mul_assoc, hsqrt_eq]
      -- `min(a, b) = √(ab) * 2^{-|log₂(a/b)|/2} ≥ √(ab) * 2^{-n^{2/3}}`
      have hmin_le : (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3)) * Real.sqrt ((W.power n).trans xi y * (W.power n).trans xj y) ≤
          min ((W.power n).trans xi y) ((W.power n).trans xj y) := by
        have h1 : (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3)) ≤ (2 : ℝ) ^ (-|log2 ((W.power n).trans xi y / (W.power n).trans xj y)| / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [abs_nonneg (log2 ((W.power n).trans xi y / (W.power n).trans xj y))])
        have h2 : (2 : ℝ) ^ (-|log2 ((W.power n).trans xi y / (W.power n).trans xj y)| / 2) *
            Real.sqrt ((W.power n).trans xi y * (W.power n).trans xj y) =
            min ((W.power n).trans xi y) ((W.power n).trans xj y) := by
          rcases le_total ((W.power n).trans xi y) ((W.power n).trans xj y) with hle | hle
          · rw [min_eq_left hle]
            have hlog_neg : log2 ((W.power n).trans xi y / (W.power n).trans xj y) ≤ 0 := by
              rw [log2_div (ne_of_gt hpi_pos) (ne_of_gt hpj_pos)]
              linarith [log2_le_log2 hpi_pos hle]
            rw [abs_of_nonpos hlog_neg, neg_neg, div_eq_mul_inv, Real.rpow_mul (by norm_num),
                two_rpow_log2 (div_pos hpi_pos hpj_pos), ← one_div, ← Real.sqrt_eq_rpow,
                ← Real.sqrt_mul (div_nonneg hpi_pos.le hpj_pos.le)]
            have : (W.power n).trans xi y / (W.power n).trans xj y * ((W.power n).trans xi y * (W.power n).trans xj y) =
                ((W.power n).trans xi y) ^ 2 := by field_simp [ne_of_gt hpj_pos]
            rw [this, Real.sqrt_sq hpi_pos.le]
          · rw [min_eq_right hle]
            have hlog_pos : 0 ≤ log2 ((W.power n).trans xi y / (W.power n).trans xj y) := by
              rw [log2_div (ne_of_gt hpi_pos) (ne_of_gt hpj_pos)]
              linarith [log2_le_log2 hpj_pos hle]
            rw [abs_of_nonneg hlog_pos, neg_div, div_eq_mul_inv, Real.rpow_neg (by norm_num),
                Real.rpow_mul (by norm_num), two_rpow_log2 (div_pos hpi_pos hpj_pos),
                ← one_div 2, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
            have : ((W.power n).trans xi y / (W.power n).trans xj y)⁻¹ * ((W.power n).trans xi y * (W.power n).trans xj y) =
                ((W.power n).trans xj y) ^ 2 := by field_simp [ne_of_gt hpi_pos]
            rw [this, Real.sqrt_sq hpj_pos.le]
        rw [← h2]
        exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      exact hmin_le
  calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3)) * (bhatt W) ^ (hammingDist xi xj)
      ≤ (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3)) * (bhatt W) ^ (hammingDist xi xj) * (∑ y ∈ G, ∏ h : Fin n, μ h (y h)) := by
        have hpos : 0 ≤ (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3)) * (bhatt W) ^ (hammingDist xi xj) := by
          have := hW.1; positivity
        nlinarith [hG_mass]
    _ = ∑ y ∈ G, (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3)) * (bhatt W) ^ (hammingDist xi xj) * (∏ h : Fin n, μ h (y h)) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ y ∈ G, min ((W.power n).trans xi y) ((W.power n).trans xj y) := Finset.sum_le_sum hG_pt
    _ ≤ ∑ y ∈ agreeEvent T.g xi xj, min ((W.power n).trans xi y) ((W.power n).trans xj y) :=
        Finset.sum_le_sum_of_subset_of_nonneg hG_sub fun y _ _ =>
          le_min ((W.power n).nonneg xi y) ((W.power n).nonneg xj y)

set_option maxHeartbeats 800000 in
/-- **Theorem 4 (`thm:acyclic_rub`, Acyclic Agreement-Tilted Sub-Distance Energy Bound):** -/
theorem thm_acyclic_rub {β : Type*} [Fintype β] [DecidableEq β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) (T : AdmissibleTilt W)
    {v E : ℝ} (hv0 : 0 < v) (hv1 : v < 1 / 2) (hE : Hv (bhatt W) T.D T.B T.L v < E) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ (M : ℕ) (enc : Fin M → Fin n → Bool) (dec : (Fin n → β) → Fin M)
        (εn : ℝ),
        0 < εn → εn ≤ (2 : ℝ) ^ (-(n : ℝ) * E) →
        -- Equal-weight code
        (∃ w : ℕ, ∀ i : Fin M, (Finset.univ.filter fun h => enc i h = true).card = w) →
        -- Conditional error bound `ε_i ≤ ε_n`
        (∀ i : Fin M, (∑ y : Fin n → β, if dec y ≠ i then (W.power n).trans (enc i) y else 0) ≤ εn) →
        ∀ (U : Finset (Fin M)),
          (∑ i ∈ U, ∑ j ∈ U, if i.1 < j.1 ∧ (hammingDist (enc i) (enc j) : ℝ) ≤ (n : ℝ) * v
            then (bhatt W) ^ (hammingDist (enc i) (enc j)) else 0) ≤
          16 * ((Nat.floor ((n : ℝ) * v) : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) *
            (U.card : ℝ) * εn := by
  classical
  obtain ⟨n₀, hn₀1, hpair_lb⟩ := step1_restricted_pair_overlap W hW T
  -- Choose `N₀ ≥ n₀` such that `2^{-nE} < 1/2` and `64 * n * 2^{4 n^{2/3}} * 2^{-n(E - H(v))} ≤ 1/2`
  have hE_pos : 0 < E - Hv (bhatt W) T.D T.B T.L v := sub_pos.mpr hE
  -- Actually `H(v) ≥ log₂ D ≥ 0` because `D ≥ ∑ P_x g_x² ≥ (∑ P_x g_x)² ≥ (2^{∑ P_x log₂ g_x})² = 1`!
  have hD_ge1 : 1 ≤ T.D := by
    have hjen : Real.exp (∑ b : β, W.trans false b * Real.log (T.g false b)) ≤
        ∑ b : β, W.trans false b * Real.exp (Real.log (T.g false b)) := by
      simpa [smul_eq_mul] using convexOn_exp.map_sum_le (t := Finset.univ)
        (w := W.trans false) (p := fun b => Real.log (T.g false b))
        (fun b _ => W.nonneg false b) (W.sum_one false) (fun _ _ => Set.mem_univ _)
    have hmean0 : ∑ b : β, W.trans false b * Real.log (T.g false b) = 0 := by
      have hm := T.hg_mean false
      unfold log2 at hm
      have hln2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
      have h1 : (∑ b : β, W.trans false b * Real.log (T.g false b)) / Real.log 2 = 0 := by
        rw [Finset.sum_div]; convert hm using 1; exact Finset.sum_congr rfl fun b _ => by ring
      exact (div_eq_zero_iff.mp h1).resolve_right hln2
    rw [hmean0, Real.exp_zero] at hjen
    have hsum_g : ∑ b : β, W.trans false b * Real.exp (Real.log (T.g false b)) =
        ∑ b : β, W.trans false b * T.g false b :=
      Finset.sum_congr rfl fun b _ => by rw [Real.exp_log (T.hg_pos false b)]
    rw [hsum_g] at hjen
    -- By Cauchy-Schwarz, `(∑ P_0 g_0)² ≤ ∑ P_0 g_0² ≤ D`
    have hcs : (∑ b : β, W.trans false b * T.g false b) ^ 2 ≤
        (∑ b : β, W.trans false b) * (∑ b : β, W.trans false b * (T.g false b) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun b => Real.sqrt (W.trans false b))
        (fun b => Real.sqrt (W.trans false b) * T.g false b)
      have h1 : ∀ b : β, Real.sqrt (W.trans false b) * (Real.sqrt (W.trans false b) * T.g false b) =
          W.trans false b * T.g false b := fun b => by
        rw [← mul_assoc, Real.mul_self_sqrt (W.nonneg false b)]
      have h2 : ∀ b : β, (Real.sqrt (W.trans false b)) ^ 2 = W.trans false b := fun b =>
        Real.sq_sqrt (W.nonneg false b)
      have h3 : ∀ b : β, (Real.sqrt (W.trans false b) * T.g false b) ^ 2 =
          W.trans false b * (T.g false b) ^ 2 := fun b => by
        rw [mul_pow, Real.sq_sqrt (W.nonneg false b)]
      simp_rw [h1, h2, h3] at h; exact h
    rw [W.sum_one, one_mul] at hcs
    nlinarith [T.hD false]
  have hHv_nonneg : 0 ≤ Hv (bhatt W) T.D T.B T.L v := by
    unfold Hv
    exact le_trans (by rw [← log2_one]; exact log2_le_log2 zero_lt_one hD_ge1) (le_max_left _ _)
  have hE_gt0 : 0 < E := lt_of_le_of_lt hHv_nonneg hE
  -- Asymptotic bound: `64 * n * 2^{4 n^{2/3}} * 2^{-n(E - H(v))} → 0` and `2^{-nE} → 0`
  have hN0_exists : ∃ N₀ : ℕ, n₀ ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      (2 : ℝ) ^ (-(n : ℝ) * E) < 1 / 2 ∧
      64 * (n : ℝ) * (2 : ℝ) ^ (4 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
        (2 : ℝ) ^ (-(n : ℝ) * (E - Hv (bhatt W) T.D T.B T.L v)) ≤ 1 / 2 := by
    -- Elementary polynomial-vs-exponential bound: for large `n`,
    -- `log₂(128 n) + 4 n^{2/3} ≤ n (E - H(v))` and `1 < n E`
    set δ := E - Hv (bhatt W) T.D T.B T.L v
    have hδ0 : 0 < δ := hE_pos
    -- Use `n^{2/3} ≤ (δ/8) n` for `n ≥ (32/δ)^3` and `128 n ≤ 2^{(δ/2) n}` via `2^x ≥ x^2 / 2`!
    -- Even simpler: `Real.exp y ≥ 1 + y + y^2 / 2` for `y ≥ 0`!
    let N1 : ℕ := max n₀ (max (Nat.ceil (2 / E) + 1)
      (max (Nat.ceil ((8 / δ) ^ 3) + 1) (Nat.ceil (1024 / ((δ * Real.log 2) ^ 2)) + 1)))
    refine ⟨N1, le_max_left _ _, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans hn₀1 (le_trans (le_max_left _ _) hn)
      exact Nat.cast_pos.mpr (by omega)
    constructor
    · -- `2^{-nE} < 1/2 ↔ 1 < n E`
      have h1 : 2 / E < (n : ℝ) := by
        have : Nat.ceil (2 / E) + 1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
        have h2 : 2 / E ≤ (Nat.ceil (2 / E) : ℝ) := Nat.le_ceil _
        have h3 : ((Nat.ceil (2 / E) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        push_cast at h3; linarith
      have hnE : 1 < (n : ℝ) * E := by
        have := (div_lt_iff₀ hE_gt0).mp h1; linarith
      have hpow : (2 : ℝ) ^ (-(n : ℝ) * E) < (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      exact hpow.trans_eq (by norm_num)
    · -- Split `2^{-nδ} = 2^{-nδ/2} * 2^{-nδ/2}`:
      -- `4 n^{2/3} ≤ n δ / 2` and `128 n ≤ 2^{n δ / 2}`
      have h1 : 4 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) * δ / 2 := by
        have hcb : (8 / δ) ^ 3 ≤ (n : ℝ) := by
          have : Nat.ceil ((8 / δ) ^ 3) + 1 ≤ n :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
          have h2 : (8 / δ) ^ 3 ≤ (Nat.ceil ((8 / δ) ^ 3) : ℝ) := Nat.le_ceil _
          have h3 : ((Nat.ceil ((8 / δ) ^ 3) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          push_cast at h3; linarith
        have hcr : 8 / δ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
          have hpow := Real.rpow_le_rpow (by positivity) hcb (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [← Real.rpow_natCast (8 / δ), ← Real.rpow_mul (by positivity)] at hpow
          have h3 : ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 := by norm_num
          rw [h3, Real.rpow_one] at hpow; exact hpow
        have hsplit : (n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hmul : (8 / δ) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) := by
          calc (8 / δ) * (n : ℝ) ^ ((2 : ℝ) / 3)
              ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) :=
                mul_le_mul_of_nonneg_right hcr (Real.rpow_pos_of_pos hn_pos _).le
            _ = (n : ℝ) := by rw [mul_comm, ← hsplit]
        have := mul_le_mul_of_nonneg_left hmul hδ0.le
        field_simp [ne_of_gt hδ0] at this; linarith
      have h2 : 128 * (n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * δ / 2) := by
        set y := ((n : ℝ) * δ / 2) * Real.log 2
        have hy0 : 0 ≤ y := by have := Real.log_pos one_lt_two; positivity
        have hexp : y ^ 2 / 2 ≤ Real.exp y := by
          have hsum := Real.sum_le_exp_of_nonneg hy0 3
          simp [Finset.sum_range_succ, Nat.factorial] at hsum
          nlinarith
        have h2y : (2 : ℝ) ^ ((n : ℝ) * δ / 2) = Real.exp y := by
          rw [Real.rpow_def_of_pos zero_lt_two]; unfold y; ring_nf
        rw [h2y]
        have hn_big : 1024 / ((δ * Real.log 2) ^ 2) ≤ (n : ℝ) := by
          have : Nat.ceil (1024 / ((δ * Real.log 2) ^ 2)) + 1 ≤ n :=
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
          have h3 : ((Nat.ceil (1024 / ((δ * Real.log 2) ^ 2)) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          have h4 := Nat.le_ceil (1024 / ((δ * Real.log 2) ^ 2))
          push_cast at h3; linarith
        have hsq_pos : 0 < (δ * Real.log 2) ^ 2 := sq_pos_of_pos (mul_pos hδ0 (Real.log_pos one_lt_two))
        have h1024 : 1024 ≤ (n : ℝ) * (δ * Real.log 2) ^ 2 := (div_le_iff₀ hsq_pos).mp hn_big
        have hy2 : 128 * (n : ℝ) ≤ y ^ 2 / 2 := by
          unfold y
          have : ((n : ℝ) * δ / 2 * Real.log 2) ^ 2 / 2 = (n : ℝ) * ((n : ℝ) * (δ * Real.log 2) ^ 2) / 8 := by ring
          rw [this]; nlinarith
        exact hy2.trans hexp
      have hpow1 : (2 : ℝ) ^ (4 * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤ (2 : ℝ) ^ ((n : ℝ) * δ / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      have hprod : 128 * (n : ℝ) * (2 : ℝ) ^ (4 * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤ (2 : ℝ) ^ ((n : ℝ) * δ) := by
        have hsplit : (2 : ℝ) ^ ((n : ℝ) * δ) = (2 : ℝ) ^ ((n : ℝ) * δ / 2) * (2 : ℝ) ^ ((n : ℝ) * δ / 2) := by
          rw [← Real.rpow_add zero_lt_two]; congr 1; ring
        rw [hsplit]
        exact mul_le_mul h2 hpow1 (Real.rpow_pos_of_pos zero_lt_two _).le (Real.rpow_pos_of_pos zero_lt_two _).le
      have hmul_inv := mul_le_mul_of_nonneg_right hprod (Real.rpow_pos_of_pos zero_lt_two (-(n : ℝ) * δ)).le
      rw [← Real.rpow_add zero_lt_two] at hmul_inv
      have hzero : (n : ℝ) * δ + -(n : ℝ) * δ = 0 := by ring
      rw [hzero, Real.rpow_zero] at hmul_inv
      linarith
  obtain ⟨N₀, hN0_ge, hN0_prop⟩ := hN0_exists
  refine ⟨N₀, fun n hn M enc dec εn hε0 hε_le ⟨w, heqw⟩ herr => ?_⟩
  have hpair := hpair_lb n (le_trans hN0_ge hn)
  have hN0n := hN0_prop n hn
  set cn : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3))
  have hcn_pos : 0 < cn := by unfold cn; positivity
  set Tau : ℝ := 8 * εn / cn
  have hTau_pos : 0 < Tau := div_pos (by linarith) hcn_pos
  -- Strong induction on `d ∈ {0, ..., ⌊nv⌋}`:
  -- Every `U ⊆ Fin M` has at most `|U| * Tau * z^{-d}` unordered pairs at distance `d`
  -- (equivalently `∑_{i ∈ U} deg_{U, d}(i) ≤ 2 * |U| * Tau * z^{-d}`).
  have hind : ∀ d : ℕ, d ≤ Nat.floor ((n : ℝ) * v) →
      ∀ U : Finset (Fin M),
        (∑ i ∈ U, ((U.filter (fun j => hammingDist (enc i) (enc j) = d ∧ i ≠ j)).card : ℝ)) ≤
        2 * (U.card : ℝ) * (Tau * (bhatt W) ^ (-(d : ℝ))) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd U
      by_cases hd0 : d = 0
      · -- `d = 0`: no distinct pair can have `hammingDist = 0` because `1 ≤ 2 εn < 1`
        subst hd0
        have hzero : ∀ i ∈ U, (U.filter (fun j => hammingDist (enc i) (enc j) = 0 ∧ i ≠ j)).card = 0 := by
          intro i _
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro j hj
          have hjf := (Finset.mem_filter.mp hj).2
          have henc : enc i = enc j := by
            ext h
            by_contra hne
            have hpos : 0 < hammingDist (enc i) (enc j) :=
              Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hne⟩⟩
            omega
          -- Disjointness of decoding regions gives `1 = ∑_y min(p_i y, p_j y) ≤ ε_i + ε_j ≤ 2 ε_n < 1`
          have hsum1 : (1 : ℝ) ≤ (∑ y : Fin n → β, if dec y ≠ i then (W.power n).trans (enc i) y else 0) +
              (∑ y : Fin n → β, if dec y ≠ j then (W.power n).trans (enc j) y else 0) := by
            rw [← Finset.sum_add_distrib, henc, ← (W.power n).sum_one (enc j)]
            refine Finset.sum_le_sum fun y _ => ?_
            by_cases hdi : dec y = i
            · have hdj : dec y ≠ j := fun h => hjf.2 (hdi.symm.trans h)
              rw [if_neg (not_not.mpr hdi), if_pos hdj, zero_add]
            · rw [if_pos hdi]
              have : 0 ≤ (if dec y ≠ j then (W.power n).trans (enc j) y else 0) := by
                split_ifs <;> [exact (W.power n).nonneg _ _; exact le_rfl]
              linarith
          have h2ε : 2 * εn < 1 := by linarith [hN0n.1, hε_le]
          linarith [herr i, herr j]
        rw [Finset.sum_eq_zero (fun i hi => by rw [hzero i hi, Nat.cast_zero])]
        have := hW.1; positivity
      · -- `1 ≤ d ≤ ⌊nv⌋`: proof by contradiction via peeling + orientation + Lemma 4
        by_contra hgt
        push Not at hgt
        set adj : Fin M → Fin M → Prop := fun i j => hammingDist (enc i) (enc j) = d ∧ i ≠ j
        have hsym : ∀ i j, adj i j → adj j i := fun i j h => by
          refine ⟨?_, h.2.symm⟩
          have : hammingDist (enc j) (enc i) = hammingDist (enc i) (enc j) := by
            unfold hammingDist; congr 1; ext idx; simp [ne_comm]
          rw [this]; exact h.1
        have hirr : ∀ i, ¬ adj i i := fun i h => h.2 rfl
        have hzd_pos : 0 < (bhatt W) ^ (d : ℝ) := Real.rpow_pos_of_pos hW.1 _
        have hznd_pos : 0 < (bhatt W) ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hW.1 _
        have hzd_mul : (bhatt W) ^ (d : ℝ) * (bhatt W) ^ (-(d : ℝ)) = 1 := by
          rw [← Real.rpow_add hW.1, add_neg_cancel, Real.rpow_zero]
        -- Peeling produces nonempty `V ⊆ U` with `deg_V(i) > Tau * z^{-d}` for all `i ∈ V`
        obtain ⟨V, hVU, hVne, hVdeg⟩ := graph_peeling adj hsym hirr U (mul_nonneg hTau_pos.le hznd_pos.le) hgt
        set K : ℕ := Nat.ceil (Tau * (bhatt W) ^ (-(d : ℝ)))
        have hK_ge_deg : ∀ i ∈ V, K ≤ (V.filter (adj i)).card := fun i hi =>
          Nat.ceil_le.mpr (hVdeg i hi).le
        -- Pick an edge `(i₀, j₀)` in `G[V]` to certify `c_n z^d ≤ 2 ε_n`, hence `4 ≤ Tau z^{-d}` and `K ≤ 2 Tau z^{-d}`
        obtain ⟨i₀, hi₀⟩ := hVne
        have hdeg0_pos : 0 < (V.filter (adj i₀)).card := by
          have h1 : (0 : ℝ) < ((V.filter (adj i₀)).card : ℝ) := lt_of_le_of_lt (by positivity) (hVdeg i₀ hi₀)
          exact Nat.cast_pos.mp h1
        obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hdeg0_pos
        have hj₀_adj := (Finset.mem_filter.mp hj₀).2
        have hpair_edge : cn * (bhatt W) ^ d ≤ 2 * εn := by
          have hlb := hpair (enc i₀) (enc j₀) ((heqw i₀).trans (heqw j₀).symm)
          rw [hj₀_adj.1] at hlb
          have hub : ∑ y ∈ agreeEvent T.g (enc i₀) (enc j₀),
              min ((W.power n).trans (enc i₀) y) ((W.power n).trans (enc j₀) y) ≤
              (∑ y : Fin n → β, if dec y ≠ i₀ then (W.power n).trans (enc i₀) y else 0) +
              (∑ y : Fin n → β, if dec y ≠ j₀ then (W.power n).trans (enc j₀) y else 0) := by
            calc ∑ y ∈ agreeEvent T.g (enc i₀) (enc j₀),
                  min ((W.power n).trans (enc i₀) y) ((W.power n).trans (enc j₀) y)
                ≤ ∑ y : Fin n → β, min ((W.power n).trans (enc i₀) y) ((W.power n).trans (enc j₀) y) :=
                  Finset.sum_le_univ_sum_of_nonneg fun y => le_min ((W.power n).nonneg _ _) ((W.power n).nonneg _ _)
              _ ≤ ∑ y : Fin n → β, ((if dec y ≠ i₀ then (W.power n).trans (enc i₀) y else 0) +
                    (if dec y ≠ j₀ then (W.power n).trans (enc j₀) y else 0)) := by
                  refine Finset.sum_le_sum fun y _ => ?_
                  by_cases hdi : dec y = i₀
                  · have hdj : dec y ≠ j₀ := fun h => hj₀_adj.2 (hdi.symm.trans h)
                    rw [if_neg (not_not.mpr hdi), if_pos hdj, zero_add]
                    exact min_le_right _ _
                  · rw [if_pos hdi]
                    have : 0 ≤ (if dec y ≠ j₀ then (W.power n).trans (enc j₀) y else 0) := by
                      split_ifs <;> [exact (W.power n).nonneg _ _; exact le_rfl]
                    linarith [min_le_left ((W.power n).trans (enc i₀) y) ((W.power n).trans (enc j₀) y)]
              _ = _ := Finset.sum_add_distrib
          linarith [herr i₀, herr j₀]
        have hTau_ge4 : 4 ≤ Tau * (bhatt W) ^ (-(d : ℝ)) := by
          unfold Tau
          have hpow : (bhatt W) ^ (d : ℝ) = (bhatt W) ^ d := Real.rpow_natCast _ _
          have h1 : cn ≤ 2 * εn * (bhatt W) ^ (-(d : ℝ)) := by
            have := mul_le_mul_of_nonneg_right hpair_edge hznd_pos.le
            rw [mul_assoc, ← hpow, hzd_mul, mul_one] at this; exact this
          rw [div_mul_eq_mul_div, le_div_iff₀ hcn_pos]
          linarith
        have hK_ge : Tau * (bhatt W) ^ (-(d : ℝ)) ≤ (K : ℝ) := Nat.le_ceil _
        have hK_le : (K : ℝ) ≤ 2 * (Tau * (bhatt W) ^ (-(d : ℝ))) := by
          have hlt := Nat.ceil_lt_add_one (mul_nonneg hTau_pos.le hznd_pos.le)
          linarith
        -- Choose `K` neighbors `N(i) ⊆ V.filter (adj i)` for each `i ∈ V`
        have hex_sub : ∀ i ∈ V, ∃ S : Finset (Fin M), S ⊆ V.filter (adj i) ∧ S.card = K :=
          fun i hi => Finset.exists_subset_card_eq (hK_ge_deg i hi)
        choose N hN_sub hN_card using hex_sub
        let A : Finset (Fin M × Fin M) :=
          V.biUnion fun i => if hi : i ∈ V then (N i hi).image (fun j => (i, j)) else ∅
        have hA_mem : ∀ e, e ∈ A ↔ ∃ hi : e.1 ∈ V, e.2 ∈ N e.1 hi := by
          intro ⟨i, j⟩
          simp only [A, Finset.mem_biUnion]
          constructor
          · rintro ⟨i', hi', hmem⟩
            rw [dif_pos hi'] at hmem
            obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hmem
            cases heq
            exact ⟨hi', hj'⟩
          · rintro ⟨hi, hj⟩
            exact ⟨i, hi, by rw [dif_pos hi]; exact Finset.mem_image_of_mem _ hj⟩
        have hA_valid : ∀ e ∈ A, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2 := by
          intro e he
          obtain ⟨hi, hj⟩ := (hA_mem e).mp he
          have hf := Finset.mem_filter.mp (hN_sub e.1 hi hj)
          exact ⟨hi, hf.1, hf.2.2⟩
        have hA_card : A.card = V.card * K := by
          unfold A
          rw [Finset.card_biUnion]
          · have h1 : ∀ i ∈ V, (if hi : i ∈ V then (N i hi).image (fun j => (i, j)) else ∅).card = K := by
              intro i hi
              rw [dif_pos hi, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), hN_card i hi]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
          · intro i hi j hj hne
            dsimp only [Function.onFun]
            have hi' : i ∈ V := hi; have hj' : j ∈ V := hj
            rw [dif_pos hi', dif_pos hj', Finset.disjoint_left]
            intro e he1 he2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he1
            obtain ⟨_, _, heq⟩ := Finset.mem_image.mp he2
            exact hne (Prod.mk.inj heq).1.symm
        -- Dual-order orientation gives `rk` with `|F| ≥ |V| * K / 2`
        obtain ⟨rk, hrk_inj, hF_card⟩ := exists_half_forward_order V A hA_valid
        let F := A.filter fun e => rk e.1 < rk e.2
        have hF_valid : ∀ e ∈ F, e.1 ∈ V ∧ e.2 ∈ V ∧ rk e.1 < rk e.2 := fun e he => by
          have h1 := Finset.mem_filter.mp he
          exact ⟨(hA_valid e h1.1).1, (hA_valid e h1.1).2.1, h1.2⟩
        -- Apply Lemma 4 to `(V, rk, F)` with events `agreeEvent T.g (enc e.1) (enc e.2)`
        have hbonf := lem_acyclic_bonferroni V rk hrk_inj F hF_valid
          (fun i y => (W.power n).trans (enc i) y) (fun i _ y => (W.power n).nonneg _ _)
          (fun e => agreeEvent T.g (enc e.1) (enc e.2)) dec
        -- Pair term lower bound: `≥ (1/2) |V| K c_n z^d`
        have hpair_term : (1 / 2 : ℝ) * (V.card : ℝ) * (K : ℝ) * cn * (bhatt W) ^ d ≤
            ∑ e ∈ F, ∑ y ∈ agreeEvent T.g (enc e.1) (enc e.2),
              min ((W.power n).trans (enc e.1) y) ((W.power n).trans (enc e.2) y) := by
          have hpt : ∀ e ∈ F, cn * (bhatt W) ^ d ≤
              ∑ y ∈ agreeEvent T.g (enc e.1) (enc e.2),
                min ((W.power n).trans (enc e.1) y) ((W.power n).trans (enc e.2) y) := by
            intro e he
            obtain ⟨hi, hj⟩ := (hA_mem e).mp (Finset.mem_filter.mp he).1
            have hd_eq : hammingDist (enc e.1) (enc e.2) = d := (Finset.mem_filter.mp (hN_sub e.1 hi hj)).2.1
            have hlb := hpair (enc e.1) (enc e.2) ((heqw e.1).trans (heqw e.2).symm)
            rw [hd_eq] at hlb; exact hlb
          calc (1 / 2 : ℝ) * (V.card : ℝ) * (K : ℝ) * cn * (bhatt W) ^ d
              = ((A.card : ℝ) / 2) * (cn * (bhatt W) ^ d) := by rw [hA_card, Nat.cast_mul]; ring
            _ ≤ (F.card : ℝ) * (cn * (bhatt W) ^ d) :=
                mul_le_mul_of_nonneg_right hF_card (by have := hW.1; positivity)
            _ = ∑ _e ∈ F, cn * (bhatt W) ^ d := by simp
            _ ≤ _ := Finset.sum_le_sum hpt
        -- Triple term upper bound: `≤ |V| * n * K * Tau * 2^{2 n^{2/3}} * z^{-d} * D^{n - 3d/2} B^{d/2} L^d`
        set tripleBound : ℝ := (V.card : ℝ) * (n : ℝ) * (K : ℝ) * Tau *
            (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
            (bhatt W) ^ (-(d : ℝ)) * T.D ^ ((n : ℝ) - (3 / 2) * (d : ℝ)) *
            T.B ^ ((d : ℝ) / 2) * T.L ^ (d : ℝ)
        have htriple_term :
            (∑ i ∈ V, ∑ j ∈ V, ∑ k ∈ V,
              if rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F
              then ∑ y ∈ agreeEvent T.g (enc i) (enc j) ∩ agreeEvent T.g (enc i) (enc k),
                min ((W.power n).trans (enc i) y) (min ((W.power n).trans (enc j) y) ((W.power n).trans (enc k) y))
              else 0) ≤ tripleBound := by
          -- Bound each `i ∈ V` separately by grouping pairs `(j, k)` in `N^+(i)` by `m = hammingDist (enc j) (enc k) ∈ {1, ..., n}`
          have hper_i : ∀ i ∈ V,
              (∑ j ∈ V, ∑ k ∈ V,
                if rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F
                then ∑ y ∈ agreeEvent T.g (enc i) (enc j) ∩ agreeEvent T.g (enc i) (enc k),
                  min ((W.power n).trans (enc i) y) (min ((W.power n).trans (enc j) y) ((W.power n).trans (enc k) y))
                else 0) ≤
              (n : ℝ) * (K : ℝ) * Tau * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
                (bhatt W) ^ (-(d : ℝ)) * T.D ^ ((n : ℝ) - (3 / 2) * (d : ℝ)) *
                T.B ^ ((d : ℝ) / 2) * T.L ^ (d : ℝ) := by
            intro i hi
            let Nplus : Finset (Fin M) := V.filter fun j => (i, j) ∈ F
            have hNp_card : Nplus.card ≤ K := by
              have hsub : Nplus ⊆ N i hi := fun j hj => by
                have hf := (Finset.mem_filter.mp hj).2
                exact ((hA_mem (i, j)).mp (Finset.mem_filter.mp hf).1).2
              exact (Finset.card_le_card hsub).trans (le_of_eq (hN_card i hi))
            -- For each `m ∈ {1, ..., n}`, bound pairs `{j, k} ⊆ Nplus` at distance `m`
            have hcount_m : ∀ m : ℕ, 1 ≤ m → m ≤ n →
                ((∑ j ∈ Nplus, ∑ k ∈ Nplus,
                  if rk j < rk k ∧ hammingDist (enc j) (enc k) = m then (1 : ℝ) else 0)) ≤
                (K : ℝ) * Tau * (bhatt W) ^ (-(min m d : ℝ)) := by
              intro m hm1 _
              by_cases hmd : m < d
              · -- Use induction hypothesis `ih m hmd` on `U' = Nplus`!
                have hih := ih m hmd (le_trans hmd.le hd) Nplus
                have hdouble : 2 * (∑ j ∈ Nplus, ∑ k ∈ Nplus,
                    if rk j < rk k ∧ hammingDist (enc j) (enc k) = m then (1 : ℝ) else 0) =
                    ∑ j ∈ Nplus, ((Nplus.filter (fun k => hammingDist (enc j) (enc k) = m ∧ j ≠ k)).card : ℝ) := by
                  have h1 : ∀ j ∈ Nplus, ((Nplus.filter (fun k => hammingDist (enc j) (enc k) = m ∧ j ≠ k)).card : ℝ) =
                      ∑ k ∈ Nplus, if hammingDist (enc j) (enc k) = m ∧ j ≠ k then (1 : ℝ) else 0 := by
                    intro j _; rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
                  rw [Finset.sum_congr rfl h1]
                  have hswap : (∑ j ∈ Nplus, ∑ k ∈ Nplus,
                      if rk j < rk k ∧ hammingDist (enc j) (enc k) = m then (1 : ℝ) else 0) =
                      ∑ j ∈ Nplus, ∑ k ∈ Nplus,
                        if rk k < rk j ∧ hammingDist (enc j) (enc k) = m then (1 : ℝ) else 0 := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
                    have hsymd : hammingDist (enc k) (enc j) = hammingDist (enc j) (enc k) := by
                      unfold hammingDist; congr 1; ext idx; simp [ne_comm]
                    rw [hsymd]
                  have hadd : (∑ j ∈ Nplus, ∑ k ∈ Nplus,
                      if rk j < rk k ∧ hammingDist (enc j) (enc k) = m then (1 : ℝ) else 0) +
                      (∑ j ∈ Nplus, ∑ k ∈ Nplus,
                        if rk k < rk j ∧ hammingDist (enc j) (enc k) = m then (1 : ℝ) else 0) =
                      ∑ j ∈ Nplus, ∑ k ∈ Nplus, if hammingDist (enc j) (enc k) = m ∧ j ≠ k then (1 : ℝ) else 0 := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j hj => ?_
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun k hk => ?_
                    have hjV := (Finset.mem_filter.mp hj).1
                    have hkV := (Finset.mem_filter.mp hk).1
                    rcases lt_trichotomy (rk j) (rk k) with hlt | heq | hgt
                    · have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hlt
                      by_cases hdm : hammingDist (enc j) (enc k) = m <;> simp [hlt, not_lt.mpr hlt.le, hne, hdm]
                    · have hjeq : j = k := hrk_inj j hjV k hkV heq
                      simp [hjeq]
                    · have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hgt
                      by_cases hdm : hammingDist (enc j) (enc k) = m <;> simp [hgt, not_lt.mpr hgt.le, hne, hdm]
                  linarith
                have hmin_eq : min (m : ℝ) (d : ℝ) = (m : ℝ) := min_eq_left (Nat.cast_le.mpr hmd.le)
                rw [hmin_eq]
                have hNpK : (Nplus.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hNp_card
                have hpos : 0 ≤ Tau * (bhatt W) ^ (-(m : ℝ)) := by have := hW.1; positivity
                nlinarith
              · -- `m ≥ d`: total pairs in `Nplus` is `≤ K² / 2 ≤ K * Tau * z^{-d}`
                have hmin_eq : min (m : ℝ) (d : ℝ) = (d : ℝ) := min_eq_right (Nat.cast_le.mpr (not_lt.mp hmd))
                rw [hmin_eq]
                have htot : 2 * (∑ j ∈ Nplus, ∑ k ∈ Nplus,
                    if rk j < rk k ∧ hammingDist (enc j) (enc k) = m then (1 : ℝ) else 0) ≤
                    (Nplus.card : ℝ) * (Nplus.card : ℝ) := by
                  have h1 : (∑ j ∈ Nplus, ∑ k ∈ Nplus,
                      if rk j < rk k ∧ hammingDist (enc j) (enc k) = m then (1 : ℝ) else 0) ≤
                      ∑ j ∈ Nplus, ∑ k ∈ Nplus, if rk j < rk k then (1 : ℝ) else 0 :=
                    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
                      split_ifs with h1 h2
                      · exact le_rfl
                      · exact absurd h1.1 h2
                      · norm_num
                      · exact le_rfl
                  have hswap : (∑ j ∈ Nplus, ∑ k ∈ Nplus, if rk j < rk k then (1 : ℝ) else 0) =
                      ∑ j ∈ Nplus, ∑ k ∈ Nplus, if rk k < rk j then (1 : ℝ) else 0 := Finset.sum_comm
                  have hadd : (∑ j ∈ Nplus, ∑ k ∈ Nplus, if rk j < rk k then (1 : ℝ) else 0) +
                      (∑ j ∈ Nplus, ∑ k ∈ Nplus, if rk k < rk j then (1 : ℝ) else 0) ≤
                      ∑ _j ∈ Nplus, ∑ _k ∈ Nplus, (1 : ℝ) := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_le_sum fun j _ => ?_
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_le_sum fun k _ => ?_
                    rcases lt_trichotomy (rk j) (rk k) with hlt | heq | hgt
                    · rw [if_pos hlt, if_neg (not_lt.mpr hlt.le)]; norm_num
                    · rw [heq, if_neg (lt_irrefl _)]; norm_num
                    · rw [if_neg (not_lt.mpr hgt.le), if_pos hgt]; norm_num
                  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hadd
                  linarith
                have hNpK : (Nplus.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hNp_card
                nlinarith [hK_le]
            -- Ratio monotonicity: `z^{-min(m, d)} * D^{n-d-m/2} B^{d-m/2} L^m ≤ z^{-d} D^{n-3d/2} B^{d/2} L^d`
            have hpeak : ∀ m : ℕ, 1 ≤ m → m ≤ n →
                (bhatt W) ^ (-(min m d : ℝ)) *
                  T.D ^ ((n : ℝ) - (d : ℝ) - (m : ℝ) / 2) *
                  T.B ^ ((d : ℝ) - (m : ℝ) / 2) *
                  T.L ^ (m : ℝ) ≤
                (bhatt W) ^ (-(d : ℝ)) *
                  T.D ^ ((n : ℝ) - (3 / 2) * (d : ℝ)) *
                  T.B ^ ((d : ℝ) / 2) *
                  T.L ^ (d : ℝ) := by
              intro m _ _
              have hBD : Real.sqrt (T.B * T.D) = T.B ^ ((1 : ℝ) / 2) * T.D ^ ((1 : ℝ) / 2) := by
                rw [Real.sqrt_eq_rpow, Real.mul_rpow T.hB_pos.le T.hD_pos.le]
              have hfactor : ∀ x : ℝ,
                  T.D ^ ((n : ℝ) - (d : ℝ) - x / 2) * T.B ^ ((d : ℝ) - x / 2) * T.L ^ x =
                  T.D ^ ((n : ℝ) - (d : ℝ)) * T.B ^ (d : ℝ) * (T.L / Real.sqrt (T.B * T.D)) ^ x := by
                intro x
                rw [hBD, Real.div_rpow T.hL_pos.le (mul_nonneg (Real.rpow_pos_of_pos T.hB_pos _).le (Real.rpow_pos_of_pos T.hD_pos _).le),
                    Real.mul_rpow (Real.rpow_pos_of_pos T.hB_pos _).le (Real.rpow_pos_of_pos T.hD_pos _).le,
                    ← Real.rpow_mul T.hB_pos.le, ← Real.rpow_mul T.hD_pos.le]
                have hDsplit : T.D ^ ((n : ℝ) - (d : ℝ) - x / 2) = T.D ^ ((n : ℝ) - (d : ℝ)) / T.D ^ (x / 2) :=
                  Real.rpow_sub T.hD_pos _ _
                have hBsplit : T.B ^ ((d : ℝ) - x / 2) = T.B ^ (d : ℝ) / T.B ^ (x / 2) :=
                  Real.rpow_sub T.hB_pos _ _
                rw [hDsplit, hBsplit]
                have h1 : (1 : ℝ) / 2 * x = x / 2 := by ring
                rw [h1]
                field_simp [ne_of_gt (Real.rpow_pos_of_pos T.hD_pos _), ne_of_gt (Real.rpow_pos_of_pos T.hB_pos _)]
              have hLHS := hfactor (m : ℝ)
              have hRHS := hfactor (d : ℝ)
              have hD_rew : T.D ^ ((n : ℝ) - (3 / 2) * (d : ℝ)) = T.D ^ ((n : ℝ) - (d : ℝ) - (d : ℝ) / 2) := by
                congr 1; ring
              have hB_rew : T.B ^ ((d : ℝ) / 2) = T.B ^ ((d : ℝ) - (d : ℝ) / 2) := by
                congr 1; ring
              rw [hD_rew, hB_rew]
              have hmul_lhs : (bhatt W) ^ (-(min m d : ℝ)) *
                  T.D ^ ((n : ℝ) - (d : ℝ) - (m : ℝ) / 2) * T.B ^ ((d : ℝ) - (m : ℝ) / 2) * T.L ^ (m : ℝ) =
                  (T.D ^ ((n : ℝ) - (d : ℝ)) * T.B ^ (d : ℝ)) *
                    ((bhatt W) ^ (-(min m d : ℝ)) * (T.L / Real.sqrt (T.B * T.D)) ^ (m : ℝ)) := by
                calc (bhatt W) ^ (-(min m d : ℝ)) * T.D ^ ((n : ℝ) - (d : ℝ) - (m : ℝ) / 2) *
                      T.B ^ ((d : ℝ) - (m : ℝ) / 2) * T.L ^ (m : ℝ)
                    = (bhatt W) ^ (-(min m d : ℝ)) *
                        (T.D ^ ((n : ℝ) - (d : ℝ) - (m : ℝ) / 2) * T.B ^ ((d : ℝ) - (m : ℝ) / 2) * T.L ^ (m : ℝ)) := by ring
                  _ = (bhatt W) ^ (-(min m d : ℝ)) *
                        (T.D ^ ((n : ℝ) - (d : ℝ)) * T.B ^ (d : ℝ) * (T.L / Real.sqrt (T.B * T.D)) ^ (m : ℝ)) := by rw [hLHS]
                  _ = _ := by ring
              have hmul_rhs : (bhatt W) ^ (-(d : ℝ)) *
                  T.D ^ ((n : ℝ) - (d : ℝ) - (d : ℝ) / 2) * T.B ^ ((d : ℝ) - (d : ℝ) / 2) * T.L ^ (d : ℝ) =
                  (T.D ^ ((n : ℝ) - (d : ℝ)) * T.B ^ (d : ℝ)) *
                    ((bhatt W) ^ (-(d : ℝ)) * (T.L / Real.sqrt (T.B * T.D)) ^ (d : ℝ)) := by
                calc (bhatt W) ^ (-(d : ℝ)) * T.D ^ ((n : ℝ) - (d : ℝ) - (d : ℝ) / 2) *
                      T.B ^ ((d : ℝ) - (d : ℝ) / 2) * T.L ^ (d : ℝ)
                    = (bhatt W) ^ (-(d : ℝ)) *
                        (T.D ^ ((n : ℝ) - (d : ℝ) - (d : ℝ) / 2) * T.B ^ ((d : ℝ) - (d : ℝ) / 2) * T.L ^ (d : ℝ)) := by ring
                  _ = (bhatt W) ^ (-(d : ℝ)) *
                        (T.D ^ ((n : ℝ) - (d : ℝ)) * T.B ^ (d : ℝ) * (T.L / Real.sqrt (T.B * T.D)) ^ (d : ℝ)) := by rw [hRHS]
                  _ = _ := by ring
              rw [hmul_lhs, hmul_rhs]
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.rpow_pos_of_pos T.hD_pos _).le (Real.rpow_pos_of_pos T.hB_pos _).le)
              set ρratio := T.L / Real.sqrt (T.B * T.D)
              have hρ_pos : 0 < ρratio := div_pos T.hL_pos (Real.sqrt_pos.mpr (mul_pos T.hB_pos T.hD_pos))
              by_cases hmd : m ≤ d
              · have hmin_eq : min (m : ℝ) (d : ℝ) = (m : ℝ) := min_eq_left (Nat.cast_le.mpr hmd)
                rw [hmin_eq]
                have h1 : (bhatt W) ^ (-(m : ℝ)) * ρratio ^ (m : ℝ) = (ρratio / bhatt W) ^ (m : ℝ) := by
                  rw [Real.div_rpow hρ_pos.le hW.1.le, Real.rpow_neg hW.1.le, div_eq_inv_mul]
                have h2 : (bhatt W) ^ (-(d : ℝ)) * ρratio ^ (d : ℝ) = (ρratio / bhatt W) ^ (d : ℝ) := by
                  rw [Real.div_rpow hρ_pos.le hW.1.le, Real.rpow_neg hW.1.le, div_eq_inv_mul]
                rw [h1, h2]
                exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hW.1).mpr T.hratio_lo) (Nat.cast_le.mpr hmd)
              · have hdm : d ≤ m := (not_le.mp hmd).le
                have hmin_eq : min (m : ℝ) (d : ℝ) = (d : ℝ) := min_eq_right (Nat.cast_le.mpr hdm)
                rw [hmin_eq]
                refine mul_le_mul_of_nonneg_left ?_ hznd_pos.le
                exact Real.rpow_le_rpow_of_exponent_ge hρ_pos T.hratio_hi (Nat.cast_le.mpr hdm)
            -- Sum over `m ∈ Finset.Icc 1 n`
            have hbound_pairs :
                (∑ j ∈ V, ∑ k ∈ V,
                  if rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F
                  then ∑ y ∈ agreeEvent T.g (enc i) (enc j) ∩ agreeEvent T.g (enc i) (enc k),
                    min ((W.power n).trans (enc i) y) (min ((W.power n).trans (enc j) y) ((W.power n).trans (enc k) y))
                  else 0) ≤
                ∑ m ∈ Finset.Icc 1 n,
                  (∑ j ∈ Nplus, ∑ k ∈ Nplus,
                    if rk j < rk k ∧ hammingDist (enc j) (enc k) = m then (1 : ℝ) else 0) *
                  ((2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
                    T.D ^ ((n : ℝ) - (d : ℝ) - (m : ℝ) / 2) *
                    T.B ^ ((d : ℝ) - (m : ℝ) / 2) *
                    T.L ^ (m : ℝ)) := by
              -- First rewrite double sum over `V` as double sum over `Nplus`
              have hrew : (∑ j ∈ V, ∑ k ∈ V,
                    if rk j < rk k ∧ (i, j) ∈ F ∧ (i, k) ∈ F
                    then ∑ y ∈ agreeEvent T.g (enc i) (enc j) ∩ agreeEvent T.g (enc i) (enc k),
                      min ((W.power n).trans (enc i) y) (min ((W.power n).trans (enc j) y) ((W.power n).trans (enc k) y))
                    else 0) =
                  ∑ j ∈ Nplus, ∑ k ∈ Nplus,
                    if rk j < rk k
                    then ∑ y ∈ agreeEvent T.g (enc i) (enc j) ∩ agreeEvent T.g (enc i) (enc k),
                      min ((W.power n).trans (enc i) y) (min ((W.power n).trans (enc j) y) ((W.power n).trans (enc k) y))
                    else 0 := by
                unfold Nplus
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun j _ => ?_
                by_cases hij : (i, j) ∈ F
                · rw [if_pos hij, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  by_cases hik : (i, k) ∈ F <;> by_cases hjk : rk j < rk k <;> simp [hij, hik, hjk]
                · rw [if_neg hij]
                  exact Finset.sum_eq_zero fun k _ => by simp [hij]
              rw [hrew]
              -- Apply Step 2 to each pair `(j, k)` with `rk j < rk k` and group by `m = hammingDist (enc j) (enc k)`
              have hstep2_sum : ∀ j ∈ Nplus, ∀ k ∈ Nplus,
                  (if rk j < rk k
                   then ∑ y ∈ agreeEvent T.g (enc i) (enc j) ∩ agreeEvent T.g (enc i) (enc k),
                     min ((W.power n).trans (enc i) y) (min ((W.power n).trans (enc j) y) ((W.power n).trans (enc k) y))
                   else 0) ≤
                  ∑ m ∈ Finset.Icc 1 n,
                    (if rk j < rk k ∧ hammingDist (enc j) (enc k) = m then (1 : ℝ) else 0) *
                    ((2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
                      T.D ^ ((n : ℝ) - (d : ℝ) - (m : ℝ) / 2) *
                      T.B ^ ((d : ℝ) - (m : ℝ) / 2) *
                      T.L ^ (m : ℝ)) := by
                intro j hj k hk
                by_cases hlt : rk j < rk k
                · rw [if_pos hlt]
                  have hj_mem := (hA_mem (i, j)).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).1
                  have hk_mem := (hA_mem (i, k)).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).2).1
                  have hdj : hammingDist (enc i) (enc j) = d := (Finset.mem_filter.mp (hN_sub i hi hj_mem.2)).2.1
                  have hdk : hammingDist (enc i) (enc k) = d := (Finset.mem_filter.mp (hN_sub i hi hk_mem.2)).2.1
                  set m := hammingDist (enc j) (enc k)
                  have hm_le : m ≤ n := by
                    unfold m hammingDist
                    calc (Finset.univ.filter fun idx : Fin n => enc j idx ≠ enc k idx).card
                        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
                      _ = n := by simp
                  have hm_pos : 1 ≤ m := by
                    by_contra h0
                    have hm0 : m = 0 := by omega
                    have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hlt
                    -- By the `d = 0` base case of `ih`, `hammingDist (enc j) (enc k) ≠ 0`!
                    have hih0 := ih 0 (by omega) (Nat.zero_le _) {j, k}
                    have hmemk : k ∈ ({j, k} : Finset (Fin M)).filter (fun x => hammingDist (enc j) (enc x) = 0 ∧ j ≠ x) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self k), hm0, hne⟩
                    have hcard_pos : 0 < (({j, k} : Finset (Fin M)).filter (fun x => hammingDist (enc j) (enc x) = 0 ∧ j ≠ x)).card :=
                      Finset.card_pos.mpr ⟨k, hmemk⟩
                    -- Directly: `enc j = enc k` gives `1 ≤ 2 εn < 1`
                    have henc : enc j = enc k := by
                      ext idx; by_contra hidx
                      have : 0 < m := Finset.card_pos.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx⟩⟩
                      omega
                    have hsum1 : (1 : ℝ) ≤ (∑ y : Fin n → β, if dec y ≠ j then (W.power n).trans (enc j) y else 0) +
                        (∑ y : Fin n → β, if dec y ≠ k then (W.power n).trans (enc k) y else 0) := by
                      rw [← Finset.sum_add_distrib, henc, ← (W.power n).sum_one (enc k)]
                      refine Finset.sum_le_sum fun y _ => ?_
                      by_cases hdj' : dec y = j
                      · have hdk' : dec y ≠ k := fun h => hne (hdj'.symm.trans h)
                        rw [if_neg (not_not.mpr hdj'), if_pos hdk', zero_add]
                      · rw [if_pos hdj']
                        have : 0 ≤ (if dec y ≠ k then (W.power n).trans (enc k) y else 0) := by
                          split_ifs <;> [exact (W.power n).nonneg _ _; exact le_rfl]
                        linarith
                    linarith [herr j, herr k, hN0n.1, hε_le]
                  have hm_mem : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩
                  have hsingle : (∑ m' ∈ Finset.Icc 1 n,
                      (if rk j < rk k ∧ hammingDist (enc j) (enc k) = m' then (1 : ℝ) else 0) *
                      ((2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
                        T.D ^ ((n : ℝ) - (d : ℝ) - (m' : ℝ) / 2) *
                        T.B ^ ((d : ℝ) - (m' : ℝ) / 2) *
                        T.L ^ (m' : ℝ))) =
                      (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
                        T.D ^ ((n : ℝ) - (d : ℝ) - (m : ℝ) / 2) *
                        T.B ^ ((d : ℝ) - (m : ℝ) / 2) *
                        T.L ^ (m : ℝ) := by
                    rw [Finset.sum_eq_single m]
                    · simp [hlt, m]
                    · intro m' _ hne; simp [m, Ne.symm hne]
                    · intro hnot; exact absurd hm_mem hnot
                  rw [hsingle]
                  exact step2_restricted_triple_overlap W T (enc i) (enc j) (enc k) hdj hdk rfl
                · rw [if_neg hlt]
                  exact Finset.sum_nonneg fun m _ => by simp [hlt]
              calc (∑ j ∈ Nplus, ∑ k ∈ Nplus,
                      if rk j < rk k
                      then ∑ y ∈ agreeEvent T.g (enc i) (enc j) ∩ agreeEvent T.g (enc i) (enc k),
                        min ((W.power n).trans (enc i) y) (min ((W.power n).trans (enc j) y) ((W.power n).trans (enc k) y))
                      else 0)
                  ≤ ∑ j ∈ Nplus, ∑ k ∈ Nplus, ∑ m ∈ Finset.Icc 1 n,
                      (if rk j < rk k ∧ hammingDist (enc j) (enc k) = m then (1 : ℝ) else 0) *
                      ((2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
                        T.D ^ ((n : ℝ) - (d : ℝ) - (m : ℝ) / 2) *
                        T.B ^ ((d : ℝ) - (m : ℝ) / 2) *
                        T.L ^ (m : ℝ)) :=
                    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hstep2_sum j hj k hk
                _ = ∑ m ∈ Finset.Icc 1 n,
                      (∑ j ∈ Nplus, ∑ k ∈ Nplus,
                        if rk j < rk k ∧ hammingDist (enc j) (enc k) = m then (1 : ℝ) else 0) *
                      ((2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
                        T.D ^ ((n : ℝ) - (d : ℝ) - (m : ℝ) / 2) *
                        T.B ^ ((d : ℝ) - (m : ℝ) / 2) *
                        T.L ^ (m : ℝ)) := by
                    have hswap1 : (∑ j ∈ Nplus, ∑ k ∈ Nplus, ∑ m ∈ Finset.Icc 1 n,
                        (if rk j < rk k ∧ hammingDist (enc j) (enc k) = m then (1 : ℝ) else 0) *
                        ((2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
                          T.D ^ ((n : ℝ) - (d : ℝ) - (m : ℝ) / 2) *
                          T.B ^ ((d : ℝ) - (m : ℝ) / 2) *
                          T.L ^ (m : ℝ))) =
                        ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Nplus, ∑ k ∈ Nplus,
                        (if rk j < rk k ∧ hammingDist (enc j) (enc k) = m then (1 : ℝ) else 0) *
                        ((2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
                          T.D ^ ((n : ℝ) - (d : ℝ) - (m : ℝ) / 2) *
                          T.B ^ ((d : ℝ) - (m : ℝ) / 2) *
                          T.L ^ (m : ℝ)) := by
                      calc _ = ∑ j ∈ Nplus, ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Nplus,
                              (if rk j < rk k ∧ hammingDist (enc j) (enc k) = m then (1 : ℝ) else 0) *
                              ((2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
                                T.D ^ ((n : ℝ) - (d : ℝ) - (m : ℝ) / 2) *
                                T.B ^ ((d : ℝ) - (m : ℝ) / 2) *
                                T.L ^ (m : ℝ)) := Finset.sum_congr rfl fun j _ => Finset.sum_comm
                        _ = _ := Finset.sum_comm
                    rw [hswap1]
                    refine Finset.sum_congr rfl fun m _ => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.sum_mul]
            calc _ ≤ ∑ m ∈ Finset.Icc 1 n,
                    (K : ℝ) * Tau * (bhatt W) ^ (-(min m d : ℝ)) *
                    ((2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
                      T.D ^ ((n : ℝ) - (d : ℝ) - (m : ℝ) / 2) *
                      T.B ^ ((d : ℝ) - (m : ℝ) / 2) *
                      T.L ^ (m : ℝ)) :=
                  hbound_pairs.trans (Finset.sum_le_sum fun m hm =>
                    mul_le_mul_of_nonneg_right (hcount_m m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2)
                      (by have := T.hD_pos; have := T.hB_pos; have := T.hL_pos; positivity))
              _ ≤ ∑ _m ∈ Finset.Icc 1 n,
                    (K : ℝ) * Tau * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
                    (bhatt W) ^ (-(d : ℝ)) * T.D ^ ((n : ℝ) - (3 / 2) * (d : ℝ)) *
                    T.B ^ ((d : ℝ) / 2) * T.L ^ (d : ℝ) := by
                  refine Finset.sum_le_sum fun m hm => ?_
                  have hp := hpeak m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
                  have hfac0 : 0 ≤ (K : ℝ) * Tau * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) := by positivity
                  have h1 := mul_le_mul_of_nonneg_left hp hfac0
                  linarith
              _ = (n : ℝ) * (K : ℝ) * Tau * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
                    (bhatt W) ^ (-(d : ℝ)) * T.D ^ ((n : ℝ) - (3 / 2) * (d : ℝ)) *
                    T.B ^ ((d : ℝ) / 2) * T.L ^ (d : ℝ) := by
                  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
          calc _ ≤ ∑ _i ∈ V, (n : ℝ) * (K : ℝ) * Tau * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
                  (bhatt W) ^ (-(d : ℝ)) * T.D ^ ((n : ℝ) - (3 / 2) * (d : ℝ)) *
                  T.B ^ ((d : ℝ) / 2) * T.L ^ (d : ℝ) := Finset.sum_le_sum hper_i
            _ = tripleBound := by rw [Finset.sum_const, nsmul_eq_mul]; unfold tripleBound; ring
        -- Ratio bound: `tripleBound ≤ (1/2) * ((1/2) |V| K c_n z^d)`
        have hratio_half : tripleBound ≤ (1 / 4 : ℝ) * (V.card : ℝ) * (K : ℝ) * cn * (bhatt W) ^ d := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := le_trans hn₀1 (le_trans hN0_ge hn); omega)
          set w := (d : ℝ) / (n : ℝ)
          have hw0 : 0 ≤ w := div_nonneg (Nat.cast_nonneg d) hn_pos.le
          have hwv : w ≤ v := by
            rw [div_le_iff₀ hn_pos]
            have hfl : (d : ℝ) ≤ (Nat.floor ((n : ℝ) * v) : ℝ) := by exact_mod_cast hd
            have hfl2 : (Nat.floor ((n : ℝ) * v) : ℝ) ≤ (n : ℝ) * v := Nat.floor_le (by positivity)
            linarith
          have hHv := linear_le_Hv (z := bhatt W) (D := T.D) (B := T.B) (L := T.L) hw0 hwv hv0
          -- Rewrite `z^{-2d} D^{n - 3d/2} B^{d/2} L^d = 2^{n * ((1 - 3w/2) log2 D + w (2b + (1/2) log2 B + log2 L))} ≤ 2^{n H(v)}`
          have hexp_bound : (bhatt W) ^ (-(2 * (d : ℝ))) *
              T.D ^ ((n : ℝ) - (3 / 2) * (d : ℝ)) * T.B ^ ((d : ℝ) / 2) * T.L ^ (d : ℝ) ≤
              (2 : ℝ) ^ ((n : ℝ) * Hv (bhatt W) T.D T.B T.L v) := by
            have hlhs_pos : 0 < (bhatt W) ^ (-(2 * (d : ℝ))) *
                T.D ^ ((n : ℝ) - (3 / 2) * (d : ℝ)) * T.B ^ ((d : ℝ) / 2) * T.L ^ (d : ℝ) := by
              have := hW.1; have := T.hD_pos; have := T.hB_pos; have := T.hL_pos; positivity
            rw [← two_rpow_log2 hlhs_pos]
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            rw [log2_mul (by have := hW.1; have := T.hD_pos; have := T.hB_pos; positivity) (ne_of_gt (Real.rpow_pos_of_pos T.hL_pos _)),
                log2_mul (by have := hW.1; have := T.hD_pos; positivity) (ne_of_gt (Real.rpow_pos_of_pos T.hB_pos _)),
                log2_mul (ne_of_gt (Real.rpow_pos_of_pos hW.1 _)) (ne_of_gt (Real.rpow_pos_of_pos T.hD_pos _)),
                log2_rpow hW.1, log2_rpow T.hD_pos, log2_rpow T.hB_pos, log2_rpow T.hL_pos]
            have hd_eq : (d : ℝ) = (n : ℝ) * w := by unfold w; field_simp [ne_of_gt hn_pos]
            rw [hd_eq]
            have hlin_eq : -(2 * ((n : ℝ) * w)) * log2 (bhatt W) +
                ((n : ℝ) - 3 / 2 * ((n : ℝ) * w)) * log2 T.D +
                (n : ℝ) * w / 2 * log2 T.B + (n : ℝ) * w * log2 T.L =
                (n : ℝ) * ((1 - 3 / 2 * w) * log2 T.D + w * (2 * bParam (bhatt W) + 1 / 2 * log2 T.B + log2 T.L)) := by
              unfold bParam; ring
            rw [hlin_eq]
            exact mul_le_mul_of_nonneg_left hHv hn_pos.le
          -- Express `tripleBound` as `((1/2) |V| K c_n z^d) * (2 n Tau / c_n * 2^{2 n^{2/3}} * z^{-2d} D^{n-3d/2} B^{d/2} L^d)`
          have h2nd : (bhatt W) ^ (-(d : ℝ)) = (bhatt W) ^ d * (bhatt W) ^ (-(2 * (d : ℝ))) := by
            rw [← Real.rpow_natCast (bhatt W) d, ← Real.rpow_add hW.1]; congr 1; ring
          have hfactor : tripleBound =
              ((1 / 2 : ℝ) * (V.card : ℝ) * (K : ℝ) * cn * (bhatt W) ^ d) *
              ((2 * (n : ℝ) * Tau * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) / cn) *
                ((bhatt W) ^ (-(2 * (d : ℝ))) * T.D ^ ((n : ℝ) - (3 / 2) * (d : ℝ)) *
                  T.B ^ ((d : ℝ) / 2) * T.L ^ (d : ℝ))) := by
            unfold tripleBound
            rw [h2nd]
            have hc : cn ≠ 0 := ne_of_gt hcn_pos
            calc (V.card : ℝ) * (n : ℝ) * (K : ℝ) * Tau * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
                  ((bhatt W) ^ d * (bhatt W) ^ (-(2 * (d : ℝ)))) * T.D ^ ((n : ℝ) - (3 / 2) * (d : ℝ)) *
                  T.B ^ ((d : ℝ) / 2) * T.L ^ (d : ℝ)
                = ((1 / 2 : ℝ) * (V.card : ℝ) * (K : ℝ) * (bhatt W) ^ d) *
                  ((2 * (n : ℝ) * Tau * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3))) *
                    ((bhatt W) ^ (-(2 * (d : ℝ))) * T.D ^ ((n : ℝ) - (3 / 2) * (d : ℝ)) *
                      T.B ^ ((d : ℝ) / 2) * T.L ^ (d : ℝ))) * (cn / cn) := by rw [div_self hc, mul_one]; ring
              _ = _ := by ring
          rw [hfactor]
          have hratio_le : (2 * (n : ℝ) * Tau * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) / cn) *
              ((bhatt W) ^ (-(2 * (d : ℝ))) * T.D ^ ((n : ℝ) - (3 / 2) * (d : ℝ)) *
                T.B ^ ((d : ℝ) / 2) * T.L ^ (d : ℝ)) ≤ 1 / 2 := by
            have hTcn : 2 * (n : ℝ) * Tau * (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) / cn =
                64 * (n : ℝ) * (2 : ℝ) ^ (4 * (n : ℝ) ^ ((2 : ℝ) / 3)) * εn := by
              have hinv : ((2 : ℝ) ^ (-(n : ℝ) ^ ((2 : ℝ) / 3)))⁻¹ = (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) := by
                rw [Real.rpow_neg (by norm_num), inv_inv]
              have hpow4 : (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) *
                  (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) = (2 : ℝ) ^ (4 * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
                rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 1; ring
              have hcn_inv : cn⁻¹ = 2 * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) := by
                unfold cn; rw [mul_inv, one_div, inv_inv, hinv]
              have hTau_eq : Tau = 16 * εn * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) := by
                unfold Tau; rw [div_eq_mul_inv, hcn_inv]; ring
              rw [div_eq_mul_inv, hcn_inv, hTau_eq]
              calc 2 * (n : ℝ) * (16 * εn * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3))) *
                    (2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) * (2 * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)))
                  = 64 * (n : ℝ) * ((2 : ℝ) ^ (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) *
                    (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3))) * εn := by ring
                _ = 64 * (n : ℝ) * (2 : ℝ) ^ (4 * (n : ℝ) ^ ((2 : ℝ) / 3)) * εn := by rw [hpow4]
            rw [hTcn]
            calc 64 * (n : ℝ) * (2 : ℝ) ^ (4 * (n : ℝ) ^ ((2 : ℝ) / 3)) * εn *
                  ((bhatt W) ^ (-(2 * (d : ℝ))) * T.D ^ ((n : ℝ) - (3 / 2) * (d : ℝ)) *
                    T.B ^ ((d : ℝ) / 2) * T.L ^ (d : ℝ))
                ≤ 64 * (n : ℝ) * (2 : ℝ) ^ (4 * (n : ℝ) ^ ((2 : ℝ) / 3)) * (2 : ℝ) ^ (-(n : ℝ) * E) *
                  (2 : ℝ) ^ ((n : ℝ) * Hv (bhatt W) T.D T.B T.L v) := by
                  have h1 : 0 ≤ 64 * (n : ℝ) * (2 : ℝ) ^ (4 * (n : ℝ) ^ ((2 : ℝ) / 3)) := by positivity
                  have h2 : εn * ((bhatt W) ^ (-(2 * (d : ℝ))) * T.D ^ ((n : ℝ) - (3 / 2) * (d : ℝ)) *
                      T.B ^ ((d : ℝ) / 2) * T.L ^ (d : ℝ)) ≤
                      (2 : ℝ) ^ (-(n : ℝ) * E) * (2 : ℝ) ^ ((n : ℝ) * Hv (bhatt W) T.D T.B T.L v) :=
                    mul_le_mul hε_le hexp_bound (by have := hW.1; have := T.hD_pos; have := T.hB_pos; have := T.hL_pos; positivity)
                      (Real.rpow_pos_of_pos zero_lt_two _).le
                  nlinarith
              _ = 64 * (n : ℝ) * (2 : ℝ) ^ (4 * (n : ℝ) ^ ((2 : ℝ) / 3)) *
                  (2 : ℝ) ^ (-(n : ℝ) * (E - Hv (bhatt W) T.D T.B T.L v)) := by
                  rw [mul_assoc, ← Real.rpow_add zero_lt_two]; congr 2; ring
              _ ≤ 1 / 2 := hN0n.2
          have hpair_pos : 0 ≤ (1 / 2 : ℝ) * (V.card : ℝ) * (K : ℝ) * cn * (bhatt W) ^ d := by
            have := hW.1; positivity
          nlinarith
        -- Final contradiction: `|V| ε_n ≥ ∑_{i ∈ V} ε_i ≥ (1/4) |V| K c_n z^d ≥ (1/4) |V| Tau c_n = 2 |V| ε_n`
        have herr_sum : ∑ i ∈ V, ∑ y : Fin n → β, (if dec y ≠ i then (W.power n).trans (enc i) y else 0) ≤
            (V.card : ℝ) * εn := by
          calc _ ≤ ∑ _i ∈ V, εn := Finset.sum_le_sum fun i _ => herr i
            _ = (V.card : ℝ) * εn := by simp
        have hlb_final : 2 * (V.card : ℝ) * εn ≤ (1 / 4 : ℝ) * (V.card : ℝ) * (K : ℝ) * cn * (bhatt W) ^ d := by
          have h1 : Tau * cn = 8 * εn := by unfold Tau; field_simp [ne_of_gt hcn_pos]
          have h2 : (K : ℝ) * (bhatt W) ^ d ≥ Tau := by
            have hpow : (bhatt W) ^ (d : ℝ) = (bhatt W) ^ d := Real.rpow_natCast _ _
            have := mul_le_mul_of_nonneg_right hK_ge hzd_pos.le
            rw [mul_assoc, mul_comm ((bhatt W) ^ (-(d : ℝ))), hzd_mul, mul_one, hpow] at this
            exact this
          calc 2 * (V.card : ℝ) * εn
              = (1 / 4 : ℝ) * (V.card : ℝ) * (Tau * cn) := by rw [h1]; ring
            _ ≤ (1 / 4 : ℝ) * (V.card : ℝ) * (((K : ℝ) * (bhatt W) ^ d) * cn) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hcn_pos.le) (by positivity)
            _ = (1 / 4 : ℝ) * (V.card : ℝ) * (K : ℝ) * cn * (bhatt W) ^ d := by ring
        have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
        nlinarith [hbonf, hpair_term, htriple_term, hratio_half, herr_sum, hlb_final]
  -- Sum the induction bound over `d ∈ {0, ..., ⌊nv⌋}`
  intro U
  set Dmax := Nat.floor ((n : ℝ) * v)
  have hsum_d :
      (∑ i ∈ U, ∑ j ∈ U, if i.1 < j.1 ∧ (hammingDist (enc i) (enc j) : ℝ) ≤ (n : ℝ) * v
        then (bhatt W) ^ (hammingDist (enc i) (enc j)) else 0) =
      ∑ d ∈ Finset.range (Dmax + 1),
        (bhatt W) ^ d * (∑ i ∈ U, ∑ j ∈ U, if i.1 < j.1 ∧ hammingDist (enc i) (enc j) = d then (1 : ℝ) else 0) := by
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hcond : i.1 < j.1 ∧ (hammingDist (enc i) (enc j) : ℝ) ≤ (n : ℝ) * v
    · rw [if_pos hcond]
      have hd_mem : hammingDist (enc i) (enc j) ∈ Finset.range (Dmax + 1) := by
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.le_floor hcond.2
      rw [Finset.sum_eq_single (hammingDist (enc i) (enc j))]
      · simp [hcond.1]
      · intro d _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hd_mem hnot
    · rw [if_neg hcond]
      symm
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hd
      have hnot : ¬ (i.1 < j.1 ∧ hammingDist (enc i) (enc j) = d) := by
        rintro ⟨hlt, heq⟩
        apply hcond
        refine ⟨hlt, ?_⟩
        rw [heq]
        have h1 : (d : ℝ) ≤ (Dmax : ℝ) := by exact_mod_cast hd
        have h2 : (Dmax : ℝ) ≤ (n : ℝ) * v := Nat.floor_le (by positivity)
        linarith
      rw [if_neg hnot, mul_zero]
  rw [hsum_d]
  have hper_d : ∀ d ∈ Finset.range (Dmax + 1),
      (bhatt W) ^ d * (∑ i ∈ U, ∑ j ∈ U, if i.1 < j.1 ∧ hammingDist (enc i) (enc j) = d then (1 : ℝ) else 0) ≤
      16 * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) * (U.card : ℝ) * εn := by
    intro d hd
    rw [Finset.mem_range, Nat.lt_succ_iff] at hd
    have hih := hind d hd U
    have hdouble : 2 * (∑ i ∈ U, ∑ j ∈ U, if i.1 < j.1 ∧ hammingDist (enc i) (enc j) = d then (1 : ℝ) else 0) =
        ∑ i ∈ U, ((U.filter (fun j => hammingDist (enc i) (enc j) = d ∧ i ≠ j)).card : ℝ) := by
      have h1 : ∀ i ∈ U, ((U.filter (fun j => hammingDist (enc i) (enc j) = d ∧ i ≠ j)).card : ℝ) =
          ∑ j ∈ U, if hammingDist (enc i) (enc j) = d ∧ i ≠ j then (1 : ℝ) else 0 := fun i _ => by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      rw [Finset.sum_congr rfl h1]
      have hswap : (∑ i ∈ U, ∑ j ∈ U, if i.1 < j.1 ∧ hammingDist (enc i) (enc j) = d then (1 : ℝ) else 0) =
          ∑ i ∈ U, ∑ j ∈ U, if j.1 < i.1 ∧ hammingDist (enc i) (enc j) = d then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hsymd : hammingDist (enc j) (enc i) = hammingDist (enc i) (enc j) := by
          unfold hammingDist; congr 1; ext idx; simp [ne_comm]
        rw [hsymd]
      have hadd : (∑ i ∈ U, ∑ j ∈ U, if i.1 < j.1 ∧ hammingDist (enc i) (enc j) = d then (1 : ℝ) else 0) +
          (∑ i ∈ U, ∑ j ∈ U, if j.1 < i.1 ∧ hammingDist (enc i) (enc j) = d then (1 : ℝ) else 0) =
          ∑ i ∈ U, ∑ j ∈ U, if hammingDist (enc i) (enc j) = d ∧ i ≠ j then (1 : ℝ) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
        · have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
          by_cases hdm : hammingDist (enc i) (enc j) = d <;> simp [hlt, not_lt.mpr hlt.le, hne, hdm]
        · have hij : i = j := Fin.ext heq; simp [hij]
        · have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hgt
          by_cases hdm : hammingDist (enc i) (enc j) = d <;> simp [hgt, not_lt.mpr hgt.le, hne, hdm]
      linarith
    have hzd_mul : (bhatt W) ^ d * (bhatt W) ^ (-(d : ℝ)) = 1 := by
      rw [← Real.rpow_natCast (bhatt W) d, ← Real.rpow_add hW.1, add_neg_cancel, Real.rpow_zero]
    have hmul := mul_le_mul_of_nonneg_left (show (∑ i ∈ U, ∑ j ∈ U, if i.1 < j.1 ∧ hammingDist (enc i) (enc j) = d then (1 : ℝ) else 0) ≤
        (U.card : ℝ) * (Tau * (bhatt W) ^ (-(d : ℝ))) by linarith) (pow_nonneg hW.1.le d)
    have hrhs_eq : (bhatt W) ^ d * ((U.card : ℝ) * (Tau * (bhatt W) ^ (-(d : ℝ)))) =
        16 * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) * (U.card : ℝ) * εn := by
      have hT : Tau = 16 * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) * εn := by
        unfold Tau cn
        rw [Real.rpow_neg (by norm_num)]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos zero_lt_two ((n : ℝ) ^ ((2 : ℝ) / 3)))]
        ring
      rw [hT]
      calc (bhatt W) ^ d * ((U.card : ℝ) * (16 * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) * εn * (bhatt W) ^ (-(d : ℝ))))
          = ((bhatt W) ^ d * (bhatt W) ^ (-(d : ℝ))) * (16 * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) * (U.card : ℝ) * εn) := by ring
        _ = 16 * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) * (U.card : ℝ) * εn := by rw [hzd_mul, one_mul]
    linarith
  calc _ ≤ ∑ _d ∈ Finset.range (Dmax + 1), 16 * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) * (U.card : ℝ) * εn :=
        Finset.sum_le_sum hper_d
    _ = 16 * ((Dmax : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ ((2 : ℝ) / 3)) * (U.card : ℝ) * εn := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
