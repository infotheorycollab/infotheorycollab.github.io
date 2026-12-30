import Mathlib

/-!
# The degree-peeling induction (combinatorial core of Theorem 1(a))

Abstract form of the induction over distinct pairwise distances used in the proofs of the
short-pair energy converses.  Hypotheses:

* `hA`: pair lower bound `c e^{-D_{ij}} ≤ A_{ij}` for distinct messages;
* `hDg`: the digraph inequality (Lemma 1) `A ≤ √(|V| ε A) + √(|V| ε (A + J))` for every
  simple loopless digraph `(V, N)`;
* `hJ`: triple bound `J_{ijk} ≤ Θ(r, m)` when `D_{ij} = D_{ik} = r`, `D_{jk} = m`;
* `hGap`: `32 ε / c² ∑_{m ∈ Vals} e^{r + min(m, r)} Θ(r, m) ≤ 1` for all `r ∈ Vals`, `r ≤ vmax`.

Conclusion: for every subset `U` and every `r ∈ Vals` with `r ≤ vmax`, the number of ordered
pairs of distinct elements of `U` at distance `r` is at most `2 |U| H e^r` with `H = 16 ε / c`;
hence `∑_{(i,j), i ≠ j, D_{ij} ≤ vmax} e^{-D_{ij}} ≤ 2 |Vals| |U| H`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

variable {ι : Type*} [DecidableEq ι]

/-- Neighbours of `i` inside `V` at distance exactly `r`. -/
noncomputable def nbr (D : ι → ι → ℝ) (r : ℝ) (V : Finset ι) (i : ι) : Finset ι :=
  V.filter fun j => j ≠ i ∧ D i j = r

/-- Number of ordered pairs of distinct elements of `U` at distance `r`. -/
noncomputable def ordCount (D : ι → ι → ℝ) (r : ℝ) (U : Finset ι) : ℕ :=
  ∑ i ∈ U, (nbr D r U i).card

lemma nbr_subset (D : ι → ι → ℝ) (r : ℝ) (V : Finset ι) (i : ι) : nbr D r V i ⊆ V :=
  filter_subset _ _

lemma not_mem_nbr (D : ι → ι → ℝ) (r : ℝ) (V : Finset ι) (i : ι) : i ∉ nbr D r V i := by
  simp [nbr]

/-- Removing a vertex `v` from `U` lowers the degree sum by twice the degree of `v`. -/
lemma ordCount_erase (D : ι → ι → ℝ) (hD : ∀ i j, D i j = D j i) (r : ℝ) (U : Finset ι)
    {v : ι} (hv : v ∈ U) :
    ordCount D r U = ordCount D r (U.erase v) + 2 * (nbr D r U v).card := by
  unfold ordCount
  rw [← add_sum_erase _ _ hv]
  have hi : ∀ i ∈ U.erase v, (nbr D r U i).card =
      (nbr D r (U.erase v) i).card + if v ∈ nbr D r U i then 1 else 0 := by
    intro i _
    have : nbr D r (U.erase v) i = (nbr D r U i).erase v := by
      unfold nbr; rw [filter_erase]
    rw [this, card_erase_eq_ite]
    split_ifs with h
    · have : 0 < (nbr D r U i).card := card_pos.mpr ⟨v, h⟩
      omega
    · simp
  rw [sum_congr rfl hi, sum_add_distrib]
  have hcount : ∑ i ∈ U.erase v, (if v ∈ nbr D r U i then 1 else 0) = (nbr D r U v).card := by
    rw [← card_filter]
    congr 1
    ext j
    simp only [nbr, mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨hjv, hjU⟩, -, hvj, hD'⟩
      exact ⟨hjU, hjv, by rw [hD]; exact hD'⟩
    · rintro ⟨hjU, hjv, hD'⟩
      exact ⟨⟨hjv, hjU⟩, hv, fun h => hjv h.symm, by rw [hD]; exact hD'⟩
  rw [hcount]; ring

/-- **Peeling lemma**: a graph with more than `2 |U| h` ordered edges contains a nonempty
induced subgraph of minimum degree `> h`. -/
lemma exists_peeled (D : ι → ι → ℝ) (hD : ∀ i j, D i j = D j i) (r h : ℝ) :
    ∀ U : Finset ι, 2 * (U.card : ℝ) * h < ordCount D r U →
      ∃ V ⊆ U, V.Nonempty ∧ ∀ i ∈ V, h < (nbr D r V i).card := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hU
    by_cases hall : ∀ i ∈ U, h < (nbr D r U i).card
    · refine ⟨U, subset_rfl, ?_, hall⟩
      rcases U.eq_empty_or_nonempty with h0 | h0
      · subst h0; simp [ordCount] at hU
      · exact h0
    · push Not at hall
      obtain ⟨v, hv, hvdeg⟩ := hall
      have hsub : U.erase v ⊂ U := erase_ssubset hv
      have hcard : ((U.erase v).card : ℝ) = U.card - 1 := by
        rw [card_erase_of_mem hv]; push_cast [Nat.one_le_iff_ne_zero.mpr
          (card_ne_zero_of_mem hv)]; ring
      have hrec := ordCount_erase D hD r U hv
      have : 2 * ((U.erase v).card : ℝ) * h < ordCount D r (U.erase v) := by
        rw [hcard]
        have h1 : (ordCount D r U : ℝ) = ordCount D r (U.erase v) + 2 * (nbr D r U v).card := by
          exact_mod_cast hrec
        nlinarith
      obtain ⟨V, hVU, hVne, hVdeg⟩ := ih _ hsub this
      exact ⟨V, hVU.trans (erase_subset _ _), hVne, hVdeg⟩

/-- Ordered pairs of distinct elements at distance `m`, summed against a weight, regrouped by
the value of the distance. -/
lemma sum_offDiag_eq_sum_vals (D : ι → ι → ℝ) (Vals : Finset ℝ) (S : Finset ι)
    (hVals : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → D j k ∈ Vals) (f : ℝ → ℝ) :
    ∑ j ∈ S, ∑ k ∈ S.erase j, f (D j k) = ∑ m ∈ Vals, (ordCount D m S : ℝ) * f m := by
  unfold ordCount
  simp only [Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_fiberwise_of_maps_to (g := fun k => D j k) (t := Vals)]
  · refine sum_congr rfl fun m _ => ?_
    rw [sum_congr rfl (fun k hk => by rw [(mem_filter.mp hk).2]), sum_const, nsmul_eq_mul]
    have hset : (S.erase j).filter (fun k => D j k = m) = nbr D m S j := by
      ext k; simp only [mem_filter, mem_erase, nbr]
      constructor
      · rintro ⟨⟨hkj, hkS⟩, hD⟩; exact ⟨hkS, hkj, hD⟩
      · rintro ⟨hkS, hkj, hD⟩; exact ⟨⟨hkj, hkS⟩, hD⟩
    rw [hset]
  · intro k hk
    exact hVals j hj k (mem_of_mem_erase hk) (ne_of_mem_erase hk).symm

/-- **Peeling induction (core of Theorem 1(a))**. -/
theorem peeling_count (D : ι → ι → ℝ) (hD : ∀ i j, D i j = D j i) (Vals : Finset ℝ)
    (hVals : ∀ i j, i ≠ j → D i j ∈ Vals)
    (A : ι → ι → ℝ) (J : ι → ι → ι → ℝ) (c ε : ℝ) (hc : 0 < c) (hε0 : 0 ≤ ε)
    (hA : ∀ i j, i ≠ j → c * Real.exp (-D i j) ≤ A i j)
    (hDg : ∀ (V : Finset ι) (N : ι → Finset ι), (∀ i ∈ V, N i ⊆ V ∧ i ∉ N i) →
      ∑ i ∈ V, ∑ j ∈ N i, A i j ≤ √(V.card * ε * ∑ i ∈ V, ∑ j ∈ N i, A i j) +
        √(V.card * ε * (∑ i ∈ V, ∑ j ∈ N i, A i j +
          ∑ i ∈ V, ∑ j ∈ N i, ∑ k ∈ (N i).erase j, J i j k)))
    (Θ : ℝ → ℝ → ℝ) (hΘ : ∀ r m, 0 ≤ Θ r m)
    (hJ : ∀ i j k, j ≠ k → D i j = D i k → J i j k ≤ Θ (D i j) (D j k))
    (vmax : ℝ)
    (hGap : ∀ r ∈ Vals, r ≤ vmax →
      32 * ε / c ^ 2 * ∑ m ∈ Vals, Real.exp (r + min m r) * Θ r m ≤ 1) :
    ∀ U : Finset ι, ∀ r ∈ Vals, r ≤ vmax →
      (ordCount D r U : ℝ) ≤ 2 * U.card * (16 * ε / c) * Real.exp r := by
  -- single-arc bound
  have harc : ∀ i j, i ≠ j → A i j ≤ 8 * ε := by
    intro i j hij
    have hApos : 0 < A i j := lt_of_lt_of_le (by positivity) (hA i j hij)
    let N : ι → Finset ι := fun k => if k = i then {j} else ∅
    have hN : ∀ k ∈ ({i, j} : Finset ι), N k ⊆ {i, j} ∧ k ∉ N k := by
      intro k _
      simp only [N]
      split_ifs with hk
      · subst hk; simp [hij]
      · simp
    have h := hDg {i, j} N hN
    have hsumA : ∑ k ∈ ({i, j} : Finset ι), ∑ l ∈ N k, A k l = A i j := by
      rw [sum_pair hij]; simp [N, Ne.symm hij]
    have hsumJ : ∑ k ∈ ({i, j} : Finset ι), ∑ l ∈ N k, ∑ m ∈ (N k).erase l, J k l m = 0 := by
      rw [sum_pair hij]; simp [N, Ne.symm hij]
    rw [hsumA, hsumJ, card_pair hij, add_zero] at h
    have hs : √((2 : ℕ) * ε * A i j) ^ 2 = 2 * ε * A i j := by
      rw [Real.sq_sqrt]
      · push_cast; ring
      · by_contra hneg; push Not at hneg
        rw [Real.sqrt_eq_zero'.mpr hneg.le] at h; linarith
    have hεnn : 0 ≤ (2 : ℕ) * ε * A i j := by
      by_contra hneg; push Not at hneg
      rw [Real.sqrt_eq_zero'.mpr hneg.le] at h; linarith
    have h2 : A i j ≤ 2 * √((2 : ℕ) * ε * A i j) := by linarith
    have h3 : A i j ^ 2 ≤ 4 * (2 * ε * A i j) := by
      have := pow_le_pow_left₀ hApos.le h2 2
      rw [mul_pow, hs] at this; linarith
    nlinarith
  -- strong induction on the number of smaller values
  suffices H : ∀ k : ℕ, ∀ r ∈ Vals, (Vals.filter (· < r)).card = k → r ≤ vmax →
      ∀ U : Finset ι, (ordCount D r U : ℝ) ≤ 2 * U.card * (16 * ε / c) * Real.exp r by
    intro U r hr hrv; exact H _ r hr rfl hrv U
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro r hr hk hrv U
  set h : ℝ := 16 * ε / c * Real.exp r with hh
  by_contra hcon
  push Not at hcon
  have hcon' : 2 * (U.card : ℝ) * h < ordCount D r U := by rw [hh]; linarith
  obtain ⟨V, hVU, hVne, hVdeg⟩ := exists_peeled D hD r h U hcon'
  -- `h ≥ 2` from the single-arc bound
  obtain ⟨i₀, hi₀⟩ := hVne
  have hdeg₀ := hVdeg i₀ hi₀
  have hεpos : 0 < ε ∧ 2 ≤ h := by
    have hh0 : 0 ≤ h := by rw [hh]; have := Real.exp_pos r; positivity
    have hne : (nbr D r V i₀).Nonempty :=
      card_pos.mp (by exact_mod_cast (lt_of_le_of_lt hh0 hdeg₀))
    obtain ⟨j₀, hj₀⟩ := hne
    simp only [nbr, mem_filter] at hj₀
    have harc' := harc i₀ j₀ (Ne.symm hj₀.2.1)
    have hAl := hA i₀ j₀ (Ne.symm hj₀.2.1)
    rw [hj₀.2.2] at hAl
    have hcer : 0 < c * Real.exp (-r) := by positivity
    have hε : 0 < ε := by linarith
    refine ⟨hε, ?_⟩
    rw [hh]
    have he : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
    have : c * Real.exp (-r) ≤ 8 * ε := le_trans hAl harc'
    have : c ≤ 8 * ε * Real.exp r := by
      have := mul_le_mul_of_nonneg_right this (Real.exp_pos r).le
      rwa [mul_assoc, he, mul_one] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  obtain ⟨hε, h2⟩ := hεpos
  -- choose exactly `K = ⌈h⌉` out-neighbours
  set K : ℕ := ⌈h⌉₊ with hK
  have hKh : h ≤ K := Nat.le_ceil h
  have hK2 : (K : ℝ) ≤ 2 * h := by
    have := Nat.ceil_lt_add_one (show 0 ≤ h by linarith); linarith
  have hex : ∀ i ∈ V, ∃ t ⊆ nbr D r V i, t.card = K := by
    intro i hi
    apply exists_subset_card_eq
    have := hVdeg i hi
    exact Nat.ceil_le.mpr this.le
  choose! N hNsub hNcard using hex
  have hNV : ∀ i ∈ V, N i ⊆ V ∧ i ∉ N i := fun i hi =>
    ⟨(hNsub i hi).trans (nbr_subset _ _ _ _), fun h' => not_mem_nbr D r V i (hNsub i hi h')⟩
  have hNdist : ∀ i ∈ V, ∀ j ∈ N i, j ≠ i ∧ D i j = r := fun i hi j hj => by
    have := hNsub i hi hj; simp only [nbr, mem_filter] at this; exact this.2
  -- lower bound on `A`
  set Atot := ∑ i ∈ V, ∑ j ∈ N i, A i j with hAtot
  set Jtot := ∑ i ∈ V, ∑ j ∈ N i, ∑ k ∈ (N i).erase j, J i j k with hJtot
  have hAlow : (V.card : ℝ) * K * (c * Real.exp (-r)) ≤ Atot := by
    have : ∀ i ∈ V, (K : ℝ) * (c * Real.exp (-r)) ≤ ∑ j ∈ N i, A i j := by
      intro i hi
      calc (K : ℝ) * (c * Real.exp (-r)) = ∑ _j ∈ N i, c * Real.exp (-r) := by
            rw [sum_const, hNcard i hi, nsmul_eq_mul]
        _ ≤ ∑ j ∈ N i, A i j := sum_le_sum fun j hj => by
            have := hA i j (hNdist i hi j hj).1.symm; rwa [(hNdist i hi j hj).2] at this
    calc (V.card : ℝ) * K * (c * Real.exp (-r)) = ∑ _i ∈ V, (K : ℝ) * (c * Real.exp (-r)) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ Atot := sum_le_sum this
  -- counting pairs inside one out-neighbourhood
  have hcnt : ∀ i ∈ V, ∀ m ∈ Vals,
      (ordCount D m (N i) : ℝ) ≤ 2 * K * (16 * ε / c) * Real.exp (min m r) := by
    intro i hi m hm
    rcases lt_or_ge m r with hmr | hmr
    · -- induction hypothesis
      have hlt : (Vals.filter (· < m)).card < k := by
        rw [← hk]
        apply card_lt_card
        refine ⟨fun x hx => ?_, fun hsub => ?_⟩
        · simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hmr⟩
        · have : m ∈ Vals.filter (· < m) := hsub (by simp [hm, hmr])
          simp at this
      have := ih _ hlt m hm rfl (hmr.le.trans hrv) (N i)
      rw [hNcard i hi, min_eq_left hmr.le] at *
      exact this
    · -- trivial bound `K (K - 1) ≤ K² ≤ 2 K h`
      rw [min_eq_right hmr]
      have hle : ordCount D m (N i) ≤ (N i).card * (N i).card := by
        unfold ordCount
        calc ∑ j ∈ N i, (nbr D m (N i) j).card ≤ ∑ _j ∈ N i, (N i).card :=
              sum_le_sum fun j _ => card_le_card (nbr_subset _ _ _ _)
          _ = (N i).card * (N i).card := by rw [sum_const, smul_eq_mul]
      rw [hNcard i hi] at hle
      have : (ordCount D m (N i) : ℝ) ≤ (K : ℝ) * K := by exact_mod_cast hle
      calc (ordCount D m (N i) : ℝ) ≤ K * K := this
        _ ≤ K * (2 * h) := mul_le_mul_of_nonneg_left hK2 (Nat.cast_nonneg _)
        _ = 2 * K * (16 * ε / c) * Real.exp r := by rw [hh]; ring
  -- upper bound on `J`
  have hJup : Jtot ≤ (V.card : ℝ) * K * (c * Real.exp (-r)) *
      (32 * ε / c ^ 2 * ∑ m ∈ Vals, Real.exp (r + min m r) * Θ r m) := by
    have hper : ∀ i ∈ V, ∑ j ∈ N i, ∑ k ∈ (N i).erase j, J i j k ≤
        ∑ m ∈ Vals, (2 * K * (16 * ε / c) * Real.exp (min m r)) * Θ r m := by
      intro i hi
      calc ∑ j ∈ N i, ∑ k ∈ (N i).erase j, J i j k
          ≤ ∑ j ∈ N i, ∑ k ∈ (N i).erase j, Θ r (D j k) := by
            refine sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
            have hjk : j ≠ k := (ne_of_mem_erase hk).symm
            have hk' := mem_of_mem_erase hk
            have := hJ i j k hjk (by rw [(hNdist i hi j hj).2, (hNdist i hi k hk').2])
            rwa [(hNdist i hi j hj).2] at this
        _ = ∑ m ∈ Vals, (ordCount D m (N i) : ℝ) * Θ r m :=
            sum_offDiag_eq_sum_vals D Vals (N i) (fun j _ k _ hjk => hVals j k hjk) _
        _ ≤ _ := sum_le_sum fun m hm =>
            mul_le_mul_of_nonneg_right (hcnt i hi m hm) (hΘ r m)
    calc Jtot ≤ ∑ _i ∈ V, ∑ m ∈ Vals, (2 * K * (16 * ε / c) * Real.exp (min m r)) * Θ r m :=
          sum_le_sum hper
      _ = (V.card : ℝ) * K * (c * Real.exp (-r)) *
          (32 * ε / c ^ 2 * ∑ m ∈ Vals, Real.exp (r + min m r) * Θ r m) := by
          simp only [sum_const, nsmul_eq_mul, mul_sum]
          refine sum_congr rfl fun m _ => ?_
          have hne := (Real.exp_pos r).ne'
          rw [Real.exp_add, Real.exp_neg]
          field_simp
          ring
  have hJA : Jtot ≤ Atot := by
    refine hJup.trans ?_
    have hpos : 0 ≤ (V.card : ℝ) * K * (c * Real.exp (-r)) := by positivity
    calc _ ≤ (V.card : ℝ) * K * (c * Real.exp (-r)) * 1 :=
          mul_le_mul_of_nonneg_left (hGap r hr hrv) hpos
      _ ≤ Atot := by rw [mul_one]; exact hAlow
  -- contradiction with Lemma 1
  have hDgV := hDg V N hNV
  rw [← hAtot, ← hJtot] at hDgV
  have hVpos : (0 : ℝ) < V.card := by exact_mod_cast card_pos.mpr ⟨i₀, hi₀⟩
  have hAtot16 : 16 * (V.card * ε) ≤ Atot := by
    refine le_trans ?_ hAlow
    have : 16 * ε ≤ K * (c * Real.exp (-r)) := by
      have he : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
      calc 16 * ε = h * (c * Real.exp (-r)) := by
            have hne := (Real.exp_pos r).ne'
            rw [hh, Real.exp_neg]; field_simp
        _ ≤ K * (c * Real.exp (-r)) := mul_le_mul_of_nonneg_right hKh (by positivity)
    nlinarith
  have hApos : 0 < Atot := by nlinarith
  set t := √(V.card * ε * Atot) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = V.card * ε * Atot := Real.sq_sqrt (by positivity)
  have h2t : √(V.card * ε * (Atot + Jtot)) ≤ 3 / 2 * t := by
    rw [Real.sqrt_le_left (by positivity)]
    · rw [mul_pow, htsq]; nlinarith [hJA]
  have hfin : Atot ≤ 5 / 2 * t := by linarith
  have : Atot ^ 2 ≤ 25 / 4 * (V.card * ε * Atot) := by
    have := pow_le_pow_left₀ hApos.le hfin 2
    rw [mul_pow, htsq] at this; linarith
  nlinarith

/-- **Short-pair energy bound** obtained from the peeling induction: the ordered short-pair
energy of every subset `U` is at most `|Vals| · 2 |U| · 16 ε / c`. -/
theorem peeling_short_pair (D : ι → ι → ℝ) (hD : ∀ i j, D i j = D j i) (Vals : Finset ℝ)
    (hVals : ∀ i j, i ≠ j → D i j ∈ Vals)
    (A : ι → ι → ℝ) (J : ι → ι → ι → ℝ) (c ε : ℝ) (hc : 0 < c) (hε0 : 0 ≤ ε)
    (hA : ∀ i j, i ≠ j → c * Real.exp (-D i j) ≤ A i j)
    (hDg : ∀ (V : Finset ι) (N : ι → Finset ι), (∀ i ∈ V, N i ⊆ V ∧ i ∉ N i) →
      ∑ i ∈ V, ∑ j ∈ N i, A i j ≤ √(V.card * ε * ∑ i ∈ V, ∑ j ∈ N i, A i j) +
        √(V.card * ε * (∑ i ∈ V, ∑ j ∈ N i, A i j +
          ∑ i ∈ V, ∑ j ∈ N i, ∑ k ∈ (N i).erase j, J i j k)))
    (Θ : ℝ → ℝ → ℝ) (hΘ : ∀ r m, 0 ≤ Θ r m)
    (hJ : ∀ i j k, j ≠ k → D i j = D i k → J i j k ≤ Θ (D i j) (D j k))
    (vmax : ℝ)
    (hGap : ∀ r ∈ Vals, r ≤ vmax →
      32 * ε / c ^ 2 * ∑ m ∈ Vals, Real.exp (r + min m r) * Θ r m ≤ 1)
    (U : Finset ι) :
    ∑ i ∈ U, ∑ j ∈ U.erase i, (if D i j ≤ vmax then Real.exp (-D i j) else 0) ≤
      Vals.card * (2 * U.card * (16 * ε / c)) := by
  have hcount := peeling_count D hD Vals hVals A J c ε hc hε0 hA hDg Θ hΘ hJ vmax hGap U
  rw [sum_offDiag_eq_sum_vals D Vals U (fun j _ k _ hjk => hVals j k hjk)
    (fun x => if x ≤ vmax then Real.exp (-x) else 0)]
  calc ∑ m ∈ Vals, (ordCount D m U : ℝ) * (if m ≤ vmax then Real.exp (-m) else 0)
      ≤ ∑ _m ∈ Vals, 2 * U.card * (16 * ε / c) := by
        refine sum_le_sum fun m hm => ?_
        split_ifs with hmv
        · have := hcount m hm hmv
          calc (ordCount D m U : ℝ) * Real.exp (-m)
              ≤ 2 * U.card * (16 * ε / c) * Real.exp m * Real.exp (-m) :=
                mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
            _ = 2 * U.card * (16 * ε / c) := by
                rw [mul_assoc, ← Real.exp_add]; simp
        · rw [mul_zero]; positivity
    _ = Vals.card * (2 * U.card * (16 * ε / c)) := by rw [sum_const, nsmul_eq_mul]

end InfoTheory.PaperProofs.CqChannelLowRateReliability
