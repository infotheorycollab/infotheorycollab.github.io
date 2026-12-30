import InfoTheory.Bridge.UniversalCoding
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.FiniteBracketsSubadd
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.MaximizerSymmetry

/-!
# Theorem 6, Part 2: Hypergeometric Boundary-Run Marker Lower Bound

Formalizes Part 2 of Theorem 6 (`thm:finite-brackets`):
1. General boundary-run marker lower bound (eq. (638)):
   `F(p) ≥ (I_P(X^n; Y(p)) - H(Bin(n, p)) + η_r(P, d)) / n` for `n ≥ 2`, `1 ≤ r ≤ ⌊n/2⌋`.
2. Complement symmetry of `P_n^*(p)` and universal `r = 1` bound (eq. (642)):
   `η_1(P_n^*(p), d) = p(1 - p)` and `F(p) ≥ (J_n(p) - H(Bin(n, p)) + p(1 - p)) / n`.
3. Closed-form formula for stationary symmetric first-order Markov blocks (eq. (646)).
-/

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

open scoped BigOperators
open Filter Topology
open InfoTheory InfoTheory.Bridge InfoTheory.Known

/-! ### Truncated boundary runs and hypergeometric conditional entropy -/

/-- Length of the initial constant run of `x : Word n`, truncated at `r` (returns `a ∈ {1, …, r}`
when `n ≥ 1` and `1 ≤ r ≤ n`). -/
def truncInitialRun {n : ℕ} (r : ℕ) (x : Word n) : ℕ :=
  if hn : 0 < n then
    let b := x ⟨0, hn⟩
    ((List.finRange (min r n)).takeWhile (fun i => decide (x ⟨i.1, by omega⟩ = b))).length
  else 0

/-- Length of the terminal constant run of `x : Word n`, truncated at `r`. -/
def truncTerminalRun {n : ℕ} (r : ℕ) (x : Word n) : ℕ :=
  if hn : 0 < n then
    let b := x ⟨n - 1, by omega⟩
    ((List.finRange (min r n)).takeWhile (fun i => decide (x ⟨n - 1 - i.1, by omega⟩ = b))).length
  else 0

/-- Helper: every element of `l.takeWhile p` satisfies `p`. -/
lemma takeWhile_getElem_true {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (i : ℕ) (hi : i < (l.takeWhile p).length), p ((l.takeWhile p)[i]'hi) = true
  | [], _, hi => by simp at hi
  | a :: tl, i, hi => by
    cases ha : p a
    · simp [List.takeWhile_cons, ha] at hi
    · simp only [List.takeWhile_cons, ha, List.length_cons] at hi ⊢
      cases i with
      | zero => exact ha
      | succ k => exact takeWhile_getElem_true p tl k (Nat.lt_of_succ_lt_succ hi)

/-- Helper: `splitByLens (ls.map List.length) ls.flatten = ls`. -/
lemma splitByLens_flatten {α : Type*} :
    ∀ (ls : List (List α)), splitByLens (ls.map List.length) ls.flatten = ls
  | [] => rfl
  | a :: tl => by
    simp only [List.map_cons, List.flatten_cons, splitByLens, List.take_left, List.drop_left]
    rw [splitByLens_flatten tl]

/-- Composition law for `ProbDist.map`: `(P.map f).map g = P.map (g ∘ f)`. -/
lemma probDist_map_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β) (g : β → γ) :
    (P.map f).map g = P.map (g ∘ f) := by
  classical
  apply probDist_ext; intro c
  simp only [ProbDist.map, Function.comp_apply]
  have h1 : ∀ b : β, (if g b = c then ∑ a : α, if f a = b then P.pmf a else 0 else 0) =
      ∑ a : α, if g b = c ∧ f a = b then P.pmf a else 0 := fun b => by
    by_cases hb : g b = c <;> simp [hb]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Conditioning on a function of the right variable cannot decrease conditional entropy,
avoiding `whnf` unfolding of `let`-bound `ProbDist`s. -/
lemma condEntropy_map_right_ge_of_eq {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : ProbDist α) (fL : α → β) (fG : α → γ) (fY : α → δ) (g : γ → δ)
    (hg : ∀ a, g (fG a) = fY a) :
    condEntropy (P.map (fun a => (fL a, fG a))) ≤ condEntropy (P.map (fun a => (fL a, fY a))) := by
  have hm : P.map (fun a => (fL a, fY a)) = (P.map (fun a => (fL a, fG a))).map (fun q => (q.1, g q.2)) := by
    rw [probDist_map_comp]; congr 1; funext a; simp [Function.comp_apply, hg a]
  rw [hm]; exact condEntropy_map_right_ge _ g

/-- Splitting `List.finRange n` into 3 contiguous intervals `[0, a)`, `[a, b)`, `[b, n)`. -/
lemma finRange_split_three (n a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    List.finRange n =
    (List.finRange n).filter (fun i => decide (i.1 < a)) ++
    (List.finRange n).filter (fun i => decide (a ≤ i.1 ∧ i.1 < b)) ++
    (List.finRange n).filter (fun i => decide (b ≤ i.1)) := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.filter_append, List.filter_append, List.filter_append,
        List.filter_singleton, List.filter_singleton, List.filter_singleton]
    by_cases hbn' : b ≤ n
    · have h1 : ¬(n < a) := by omega
      have h2 : ¬(a ≤ n ∧ n < b) := by omega
      have h3 : b ≤ n := hbn'
      simp only [Fin.val_last, h1, h2, h3, decide_false, decide_true,
        Bool.cond_false, Bool.cond_true, List.append_nil, List.filter_map]
      rw [← List.append_assoc, ← List.map_append, ← List.map_append]
      congr 1; exact congr_arg (List.map Fin.castSucc) (ih a b hab hbn')
    · have hbeq : b = n + 1 := by omega
      subst hbeq
      by_cases han : a ≤ n
      · have h1 : ¬(n < a) := by omega
        have h2 : a ≤ n ∧ n < n + 1 := ⟨han, Nat.lt_succ_self n⟩
        have h3 : ¬(n + 1 ≤ n) := by omega
        simp only [Fin.val_last, h1, h2, h3, decide_false, decide_true,
          Bool.cond_false, Bool.cond_true, List.append_nil, List.filter_map]
        have hrem0 : ((List.finRange n).filter (fun i : Fin n => decide (n + 1 ≤ i.1))) = [] := by
          rw [List.filter_eq_nil_iff]; intro i _; simp
        have hrem1 : ((List.finRange n).filter (fun i : Fin n => decide (a ≤ i.1 ∧ i.1 < n + 1))) =
            (List.finRange n).filter (fun i : Fin n => decide (a ≤ i.1 ∧ i.1 < n)) := by
          refine List.filter_congr fun i _ => by simp [i.2]
        have hrem2 : ((List.finRange n).filter (fun i : Fin n => decide (n ≤ i.1))) = [] := by
          rw [List.filter_eq_nil_iff]; intro i _; simp
        have hih := ih a n han le_rfl
        rw [hrem2, List.append_nil] at hih
        have hmap0 : ((List.finRange n).filter (fun i : Fin n => decide (n + 1 ≤ i.1))).map Fin.castSucc = [] := by
          rw [hrem0]; rfl
        have hmap1 : ((List.finRange n).filter (fun i : Fin n => decide (a ≤ i.1 ∧ i.1 < n + 1))).map Fin.castSucc =
            ((List.finRange n).filter (fun i : Fin n => decide (a ≤ i.1 ∧ i.1 < n))).map Fin.castSucc := by
          rw [hrem1]
        change _ = (((List.finRange n).filter (fun i : Fin n => decide (i.1 < a))).map Fin.castSucc ++
            (((List.finRange n).filter (fun i : Fin n => decide (a ≤ i.1 ∧ i.1 < n + 1))).map Fin.castSucc ++ [Fin.last n])) ++
            ((List.finRange n).filter (fun i : Fin n => decide (n + 1 ≤ i.1))).map Fin.castSucc
        rw [hmap0, List.append_nil, ← List.append_assoc, hmap1, ← List.map_append]
        congr 1; exact congr_arg (List.map Fin.castSucc) hih
      · have haeq : a = n + 1 := by omega
        subst haeq
        have h1 : n < n + 1 := Nat.lt_succ_self n
        have h3 : ¬(n + 1 ≤ n) := by omega
        simp only [Fin.val_last, h1, h3, false_and, decide_false, decide_true,
          Bool.cond_false, Bool.cond_true, List.append_nil, List.filter_map]
        have hf0 : (List.finRange n).filter (fun i : Fin n => decide (i.1 < n + 1)) = List.finRange n := by
          rw [List.filter_eq_self]; intro i _; simp
        have hf1 : (List.finRange n).filter (fun i : Fin n => decide (n + 1 ≤ i.1 ∧ i.1 < n + 1)) = [] := by
          rw [List.filter_eq_nil_iff]; intro i _; simp
        have hf2 : (List.finRange n).filter (fun i : Fin n => decide (n + 1 ≤ i.1)) = [] := by
          rw [List.filter_eq_nil_iff]; intro i _; simp
        change (List.finRange n).map Fin.castSucc ++ [Fin.last n] =
          (((List.finRange n).filter (fun i : Fin n => decide (i.1 < n + 1))).map Fin.castSucc ++ [Fin.last n]) ++
          ((List.finRange n).filter (fun i : Fin n => decide (n + 1 ≤ i.1 ∧ i.1 < n + 1))).map Fin.castSucc ++
          ((List.finRange n).filter (fun i : Fin n => decide (n + 1 ≤ i.1))).map Fin.castSucc
        rw [hf0, hf1, hf2]; simp

/-- Extensionality for `DelOut m` via `List.ofFn`. -/
lemma delOut_ext_ofFn {m : ℕ} {a b : DelOut m} (h : List.ofFn a.2 = List.ofFn b.2) : a = b := by
  cases a with | mk ka fa =>
  cases b with | mk kb fb =>
  have hk : ka = kb := Fin.ext (by have := congr_arg List.length h; simpa using this)
  subst hk; congr 1; exact List.ofFn_injective h

lemma truncInitialRun_pos {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : 1 ≤ r) (x : Word n) :
    1 ≤ truncInitialRun r x := by
  unfold truncInitialRun
  rw [dif_pos (by omega : 0 < n)]
  have hmin : 1 ≤ min r n := le_min hr hn
  have hne : (List.finRange (min r n)) ≠ [] := by
    intro h; have := congr_arg List.length h; simp at this; omega
  cases h : List.finRange (min r n) with
  | nil => exact absurd h hne
  | cons hd tl =>
    have hhd : hd.1 = 0 := by
      have h0 := congr_arg (fun l : List (Fin (min r n)) => l[0]?) h
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange] at h0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      exact (congr_arg Fin.val h0).symm
    simp [List.takeWhile_cons, hhd]

lemma truncInitialRun_le {n : ℕ} (r : ℕ) (x : Word n) :
    truncInitialRun r x ≤ min r n := by
  unfold truncInitialRun
  split_ifs
  · exact (List.IsPrefix.length_le (List.takeWhile_prefix _)).trans (by simp)
  · exact Nat.zero_le _

lemma truncTerminalRun_pos {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : 1 ≤ r) (x : Word n) :
    1 ≤ truncTerminalRun r x := by
  unfold truncTerminalRun
  rw [dif_pos (by omega : 0 < n)]
  have hmin : 1 ≤ min r n := le_min hr hn
  have hne : (List.finRange (min r n)) ≠ [] := by
    intro h; have := congr_arg List.length h; simp at this; omega
  cases h : List.finRange (min r n) with
  | nil => exact absurd h hne
  | cons hd tl =>
    have hhd : hd.1 = 0 := by
      have h0 := congr_arg (fun l : List (Fin (min r n)) => l[0]?) h
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange] at h0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      exact (congr_arg Fin.val h0).symm
    simp [List.takeWhile_cons, hhd]

lemma truncTerminalRun_le {n : ℕ} (r : ℕ) (x : Word n) :
    truncTerminalRun r x ≤ min r n := by
  unfold truncTerminalRun
  split_ifs
  · exact (List.IsPrefix.length_le (List.takeWhile_prefix _)).trans (by simp)
  · exact Nat.zero_le _

lemma truncInitialRun_eq_const {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (x : Word n) (i : ℕ)
    (hi : i < truncInitialRun r x) :
    x ⟨i, by have := truncInitialRun_le r x; omega⟩ = x ⟨0, by omega⟩ := by
  unfold truncInitialRun at hi
  rw [dif_pos (by omega : 0 < n)] at hi
  have hlen_le : ((List.finRange (min r n)).takeWhile (fun j => decide (x ⟨j.1, by omega⟩ = x ⟨0, by omega⟩))).length ≤ min r n :=
    (List.IsPrefix.length_le (List.takeWhile_prefix _)).trans (by simp)
  have hi_lt : i < min r n := lt_of_lt_of_le hi hlen_le
  have hprop := takeWhile_getElem_true (fun j : Fin (min r n) => decide (x ⟨j.1, by omega⟩ = x ⟨0, by omega⟩))
    (List.finRange (min r n)) i hi
  have hget : ((List.finRange (min r n)).takeWhile (fun j => decide (x ⟨j.1, by omega⟩ = x ⟨0, by omega⟩)))[i]'hi =
      ⟨i, hi_lt⟩ := by
    have hp := List.IsPrefix.getElem (List.takeWhile_prefix _) hi
    simpa [List.getElem_finRange] using hp
  rw [hget] at hprop
  simpa using hprop

lemma truncTerminalRun_eq_const {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (x : Word n) (i : ℕ)
    (hi : i < truncTerminalRun r x) :
    x ⟨n - 1 - i, by omega⟩ = x ⟨n - 1, by omega⟩ := by
  unfold truncTerminalRun at hi
  rw [dif_pos (by omega : 0 < n)] at hi
  have hlen_le : ((List.finRange (min r n)).takeWhile (fun j => decide (x ⟨n - 1 - j.1, by omega⟩ = x ⟨n - 1, by omega⟩))).length ≤ min r n :=
    (List.IsPrefix.length_le (List.takeWhile_prefix _)).trans (by simp)
  have hi_lt : i < min r n := lt_of_lt_of_le hi hlen_le
  have hprop := takeWhile_getElem_true (fun j : Fin (min r n) => decide (x ⟨n - 1 - j.1, by omega⟩ = x ⟨n - 1, by omega⟩))
    (List.finRange (min r n)) i hi
  have hget : ((List.finRange (min r n)).takeWhile (fun j => decide (x ⟨n - 1 - j.1, by omega⟩ = x ⟨n - 1, by omega⟩)))[i]'hi =
      ⟨i, hi_lt⟩ := by
    have hp := List.IsPrefix.getElem (List.takeWhile_prefix _) hi
    simpa [List.getElem_finRange] using hp
  rw [hget] at hprop
  simpa using hprop

/-- Hypergeometric distribution `Hyp(a + b, a, k)` on `Fin (a + 1)`:
`Pr(U = u) = C(a, u) C(b, k - u) / C(a + b, k)` for `k ≤ a + b`. -/
noncomputable def hypDist (a b k : ℕ) (hk : k ≤ a + b) : ProbDist (Fin (a + 1)) where
  pmf u :=
    if u.1 ≤ k then
      ((Nat.choose a u.1 * Nat.choose b (k - u.1) : ℕ) : ℝ) / (Nat.choose (a + b) k : ℝ)
    else 0
  nonneg u := by split_ifs <;> positivity
  sum_one := by
    have hpos : (0 : ℝ) < Nat.choose (a + b) k := Nat.cast_pos.mpr (Nat.choose_pos hk)
    have hsum_nat : ∑ u : Fin (a + 1), (if u.1 ≤ k then Nat.choose a u.1 * Nat.choose b (k - u.1) else 0) =
        Nat.choose (a + b) k := by
      rw [Nat.add_choose_eq]
      -- ∑ u : Fin (a + 1) = ∑ (i, j) ∈ antidiagonal k with i ≤ a
      have h1 : ∑ u : Fin (a + 1), (if u.1 ≤ k then Nat.choose a u.1 * Nat.choose b (k - u.1) else 0) =
          ∑ i ∈ Finset.range (k + 1), Nat.choose a i * Nat.choose b (k - i) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ k then Nat.choose a i * Nat.choose b (k - i) else 0)]
        by_cases hak : a ≤ k
        · have hsub : Finset.range (a + 1) ⊆ Finset.range (k + 1) :=
            Finset.range_mono (Nat.add_le_add_right hak 1)
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun i hi => by
              rw [Finset.mem_range] at hi; rw [if_pos (by omega)]
          · intro i _ hi
            rw [Finset.mem_range] at hi
            rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
        · have hsub : Finset.range (k + 1) ⊆ Finset.range (a + 1) :=
            Finset.range_mono (by omega)
          symm
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun i hi => by
              rw [Finset.mem_range] at hi; rw [if_pos (by omega)]
          · intro i _ hi
            rw [Finset.mem_range] at hi; rw [if_neg (by omega)]
      rw [h1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose a i * Nat.choose b j)]
    have h1 : (∑ u : Fin (a + 1),
        if u.1 ≤ k then ((Nat.choose a u.1 * Nat.choose b (k - u.1) : ℕ) : ℝ) / (Nat.choose (a + b) k : ℝ) else 0) =
        (∑ u : Fin (a + 1), ((if u.1 ≤ k then Nat.choose a u.1 * Nat.choose b (k - u.1) else 0 : ℕ) : ℝ)) /
          (Nat.choose (a + b) k : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    rw [h1]
    have hcast : (∑ u : Fin (a + 1), ((if u.1 ≤ k then Nat.choose a u.1 * Nat.choose b (k - u.1) else 0 : ℕ) : ℝ)) =
        (Nat.choose (a + b) k : ℝ) := by exact_mod_cast hsum_nat
    rw [hcast, div_self hpos.ne']

/-- Conditional entropy `H(U | U + V)` where `U ~ Bin(a, p)` and `V ~ Bin(b, p)` are independent,
written in its explicit hypergeometric form `∑_{k=0}^{a+b} C(a+b, k) p^k (1-p)^{a+b-k} H(Hyp(a+b, a, k))`. -/
noncomputable def hypCondEntropy (a b : ℕ) (p : ℝ) : ℝ :=
  ∑ k : Fin (a + b + 1),
    (Nat.choose (a + b) k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (a + b - k.1) *
      shannonEntropy (hypDist a b k.1 (Nat.lt_succ_iff.mp k.2))

/-- Equivalence between `hypCondEntropy a b p` and `condEntropy` of `(U, U + V)` for
independent `U ~ Bin(a, p)` and `V ~ Bin(b, p)`. -/
lemma condEntropy_binom_sum_eq_hypCondEntropy (a b : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let UV := prodDist (binomDist a p hp0 hp1) (binomDist b p hp0 hp1)
    condEntropy (UV.map (fun uv => (uv.1, (⟨uv.1.1 + uv.2.1, by have := uv.1.2; have := uv.2.2; omega⟩ : Fin (a + b + 1))))) =
      hypCondEntropy a b p := by
  classical
  intro UV
  let f : Fin (a + 1) × Fin (b + 1) → Fin (a + 1) × Fin (a + b + 1) :=
    fun uv => (uv.1, ⟨uv.1.1 + uv.2.1, by have := uv.1.2; have := uv.2.2; omega⟩)
  have hpmf : ∀ (u : Fin (a + 1)) (k : Fin (a + b + 1)),
      (UV.map f).pmf (u, k) =
      (binomDist (a + b) p hp0 hp1).pmf k * (hypDist a b k.1 (Nat.lt_succ_iff.mp k.2)).pmf u := fun u k => by
    simp only [ProbDist.map, UV, prodDist, f, hypDist]
    have hck : (0 : ℝ) < Nat.choose (a + b) k.1 := Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2))
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
    · by_cases huk : u.1 ≤ k.1
      · by_cases hkb : k.1 - u.1 ≤ b
        · let v₀ : Fin (b + 1) := ⟨k.1 - u.1, Nat.lt_succ_of_le hkb⟩
          rw [Finset.sum_eq_single v₀]
          · have heq : (u, (⟨u.1 + v₀.1, by have := u.2; have := v₀.2; omega⟩ : Fin (a + b + 1))) = (u, k) := by
              congr 1; apply Fin.ext; dsimp [v₀]; omega
            rw [if_pos heq, if_pos huk, binomDist_pmf, binomDist_pmf, binomDist_pmf]
            have hexp1 : u.1 + (k.1 - u.1) = k.1 := by omega
            have hexp2 : (a - u.1) + (b - (k.1 - u.1)) = a + b - k.1 := by have := u.2; omega
            dsimp [v₀]
            have hpow1 : p ^ u.1 * p ^ (k.1 - u.1) = p ^ k.1 := by rw [← pow_add, hexp1]
            have hpow2 : (1 - p) ^ (a - u.1) * (1 - p) ^ (b - (k.1 - u.1)) = (1 - p) ^ (a + b - k.1) := by
              rw [← pow_add, hexp2]
            rw [mul_div_assoc', eq_div_iff hck.ne']
            calc (Nat.choose a u.1 : ℝ) * p ^ u.1 * (1 - p) ^ (a - u.1) *
                  ((Nat.choose b (k.1 - u.1) : ℝ) * p ^ (k.1 - u.1) * (1 - p) ^ (b - (k.1 - u.1))) * (Nat.choose (a + b) k.1 : ℝ)
                = (Nat.choose (a + b) k.1 : ℝ) * (Nat.choose a u.1 : ℝ) * (Nat.choose b (k.1 - u.1) : ℝ) *
                    (p ^ u.1 * p ^ (k.1 - u.1)) * ((1 - p) ^ (a - u.1) * (1 - p) ^ (b - (k.1 - u.1))) := by ring
              _ = (Nat.choose (a + b) k.1 : ℝ) * (Nat.choose a u.1 : ℝ) * (Nat.choose b (k.1 - u.1) : ℝ) *
                    p ^ k.1 * (1 - p) ^ (a + b - k.1) := by rw [hpow1, hpow2]
              _ = _ := by push_cast; ring
          · intro v _ hv
            have hne : (u, (⟨u.1 + v.1, by have := u.2; have := v.2; omega⟩ : Fin (a + b + 1))) ≠ (u, k) := by
              intro h; apply hv; apply Fin.ext
              have := congr_arg Fin.val (Prod.mk.inj h).2; dsimp [v₀] at this ⊢; omega
            rw [if_neg hne]
          · intro h; exact absurd (Finset.mem_univ v₀) h
        · have h0 : Nat.choose b (k.1 - u.1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [if_pos huk, h0, mul_zero, Nat.cast_zero, zero_div, mul_zero]
          apply Finset.sum_eq_zero; intro v _
          have hne : (u, (⟨u.1 + v.1, by have := u.2; have := v.2; omega⟩ : Fin (a + b + 1))) ≠ (u, k) := by
            intro h; have := congr_arg Fin.val (Prod.mk.inj h).2; dsimp at this; have := v.2; omega
          rw [if_neg hne]
      · rw [if_neg huk, mul_zero]
        apply Finset.sum_eq_zero; intro v _
        have hne : (u, (⟨u.1 + v.1, by have := u.2; have := v.2; omega⟩ : Fin (a + b + 1))) ≠ (u, k) := by
          intro h; have := congr_arg Fin.val (Prod.mk.inj h).2; dsimp at this; omega
        rw [if_neg hne]
    · intro u' _ hu'; apply Finset.sum_eq_zero; intro v _
      have hne : (u', (⟨u'.1 + v.1, by have := u'.2; have := v.2; omega⟩ : Fin (a + b + 1))) ≠ (u, k) :=
        fun h => hu' (Prod.mk.inj h).1
      rw [if_neg hne]
    · intro h; exact absurd (Finset.mem_univ u) h
  have hsnd : ∀ k : Fin (a + b + 1), (UV.map f).snd.pmf k = (binomDist (a + b) p hp0 hp1).pmf k := fun k => by
    simp only [ProbDist.snd]
    simp_rw [hpmf _ k, ← Finset.mul_sum, (hypDist a b k.1 _).sum_one, mul_one]
  have hfac : ∀ (u : Fin (a + 1)) (k : Fin (a + b + 1)),
      (UV.map f).pmf (u, k) = (UV.map f).snd.pmf k * (hypDist a b k.1 (Nat.lt_succ_iff.mp k.2)).pmf u := fun u k => by
    rw [hsnd k]; exact hpmf u k
  rw [condEntropy_eq_sum_cond _ (fun k => hypDist a b k.1 (Nat.lt_succ_iff.mp k.2)) hfac]
  unfold hypCondEntropy
  exact Finset.sum_congr rfl fun k _ => by rw [hsnd k, binomDist_pmf]

/-- Boundary-run hypergeometric gain `η_r(P, 1 - p)` (eq. (634)). -/
noncomputable def eta_r {n : ℕ} (hn : 1 ≤ n) (P : ProbDist (Word n)) (p : ℝ) (r : ℕ) : ℝ :=
  ∑ x : Word n, ∑ x' : Word n,
    P.pmf x * P.pmf x' *
      if x ⟨n - 1, by omega⟩ = x' ⟨0, by omega⟩ then
        hypCondEntropy (truncTerminalRun r x) (truncInitialRun r x') p
      else 0

/-- Evaluation of `hypCondEntropy 1 1 p = 2 p (1 - p)`. -/
lemma hypCondEntropy_one_one {p : ℝ} :
    hypCondEntropy 1 1 p = 2 * p * (1 - p) := by
  unfold hypCondEntropy
  rw [Fin.sum_univ_three]
  -- k = 0 and k = 2 have degenerate Hyp(2, 1, k) with entropy 0; k = 1 has Hyp(2, 1, 1) = Unif{0, 1} with entropy 1!
  have hH0 : shannonEntropy (hypDist 1 1 0 (by omega)) = 0 := by
    unfold shannonEntropy hypDist
    rw [Fin.sum_univ_two]
    simp [negPLogP, log2]
  have hH2 : shannonEntropy (hypDist 1 1 2 (by omega)) = 0 := by
    unfold shannonEntropy hypDist
    rw [Fin.sum_univ_two]
    simp [negPLogP, log2]
  have hH1 : shannonEntropy (hypDist 1 1 1 (by omega)) = 1 := by
    unfold shannonEntropy hypDist
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_le, le_refl, ↓reduceIte,
      Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      mul_one, Nat.cast_one, show Nat.choose 2 1 = 2 by rfl, Nat.cast_ofNat]
    unfold negPLogP log2
    rw [if_neg (by norm_num)]
    have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hlog]; field_simp [(Real.log_pos one_lt_two).ne']; ring
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hH0, hH1, hH2, mul_zero, zero_add, add_zero,
    mul_one, show Nat.choose 2 1 = 2 by rfl, Nat.cast_ofNat, pow_one]
  ring

/-! ### Part 2a: General boundary-run marker lower bound (eq. (638)) -/

/-- Helper: flattening `m` blocks of length `n` into a word of length `m * n`. -/
def flattenBlocks {m n : ℕ} (X : Fin m → Word n) : Word (m * n) :=
  fun t =>
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact (Nat.not_lt_zero t.1 (by simpa using t.2)).elim
      · exact hpos
    X ⟨t.1 / n, Nat.div_lt_of_lt_mul (by have := t.2; nlinarith)⟩ ⟨t.1 % n, Nat.mod_lt t.1 hn⟩

set_option maxHeartbeats 800000 in
/-- **Theorem 6, Part 2a (`thm:finite-brackets`, Hypergeometric Boundary-Run Marker Lower Bound):**
For every `n ≥ 2`, `1 ≤ r ≤ n / 2`, `p ∈ (0, 1)`, and every input distribution `P` on `{0, 1}^n`,
`F(p) ≥ (I_P(X^n; Y(p)) - H(Bin(n, p)) + η_r(P, 1 - p)) / n`. -/
theorem thm_finite_brackets_marker_sharpened {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hr2 : r ≤ n / 2)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (P : ProbDist (Word n)) :
    (deletionChannelMI (1 - p) n P - shannonEntropy (binomDist n p hp0.le hp1.le) +
      eta_r (by omega) P p r) / (n : ℝ) ≤ F p := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  -- For every m ≥ 1, prove m * I_P - m * H(Bin(n,p)) + (m - 1) * η_r(P) ≤ (m * n) * F(p) + log2 (m * n + 1)
  have hfinite : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) * deletionChannelMI (1 - p) n P -
      (m : ℝ) * shannonEntropy (binomDist n p hp0.le hp1.le) +
      ((m - 1 : ℕ) : ℝ) * eta_r (by omega) P p r ≤
      ((m * n : ℕ) : ℝ) * F p + log2 ((m * n : ℕ) + 1 : ℝ) := by
    intro m hm
    -- Joint distribution of (X : Fin m → Word n, D : Fin m → (Fin n → Bool)) ~ P^⊗m ⊗ (Bern(p)^n)^⊗m
    let QXD : ProbDist ((Fin m → Word n) × (Fin m → Fin n → Bool)) :=
      prodDist (InfoTheory.Bridge.iidDist P m) (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m)
    -- Observables:
    -- Yflat = applyMaskOut (flattenBlocks X) (flattenBlocks D) : DelOut (m * n)
    -- Yblocks j = applyMaskOut (X j) (D j) : DelOut n
    -- L j = (Yblocks j).1 : Fin (n + 1)
    let obsYflat : (Fin m → Word n) × (Fin m → Fin n → Bool) → DelOut (m * n) :=
      fun xd => applyMaskOut (flattenBlocks xd.1) (flattenBlocks xd.2)
    let obsYblocks : (Fin m → Word n) × (Fin m → Fin n → Bool) → (Fin m → DelOut n) :=
      fun xd j => applyMaskOut (xd.1 j) (xd.2 j)
    let obsL : (Fin m → Word n) × (Fin m → Fin n → Bool) → (Fin m → Fin (n + 1)) :=
      fun xd j => (obsYblocks xd j).1
    -- Step 1: I(X; Yflat) ≤ J_{m*n}(p) ≤ (m * n) * F(p) + log2 (m * n + 1)
    have hI_le_J : mutualInfo (QXD.map (fun xd => (xd.1, obsYflat xd))) ≤
        ((m * n : ℕ) : ℝ) * F p + log2 ((m * n : ℕ) + 1 : ℝ) := by
      have hflat_inj : Function.Injective (flattenBlocks (m := m) (n := n)) := by
        intro X₁ X₂ h
        funext j i
        have ht : j.1 * n + i.1 < m * n := by
          calc j.1 * n + i.1 < j.1 * n + n := Nat.add_lt_add_left i.2 _
            _ = (j.1 + 1) * n := by ring
            _ ≤ m * n := Nat.mul_le_mul_right n j.2
        have hval := congr_fun h ⟨j.1 * n + i.1, ht⟩
        have hdiv : (j.1 * n + i.1) / n = j.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt i.2, zero_add]
        have hmod : (j.1 * n + i.1) % n = i.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
        simpa [flattenBlocks, hdiv, hmod] using hval
      have hmap_eq : (QXD.map (fun xd => (xd.1, obsYflat xd))).map (fun xy => (flattenBlocks xy.1, xy.2)) =
          (deletionDMC p hp0.le hp1.le (m * n)).joint ((InfoTheory.Bridge.iidDist P m).map flattenBlocks) := by
        classical
        apply probDist_ext; intro ⟨x, y⟩
        simp only [DMC.joint, deletionDMC]
        rw [deletionProb_eq_sum_maskWeight p]
        by_cases hex : ∃ X : Fin m → Word n, flattenBlocks X = x
        · obtain ⟨X, rfl⟩ := hex
          have hP : ((InfoTheory.Bridge.iidDist P m).map flattenBlocks).pmf (flattenBlocks X) = (InfoTheory.Bridge.iidDist P m).pmf X := by
            simp only [ProbDist.map]
            rw [Finset.sum_eq_single X]
            · simp
            · intro X' _ hX'; simp [hflat_inj.ne hX']
            · intro h; exact absurd (Finset.mem_univ X) h
          rw [hP]
          simp only [ProbDist.map, QXD, prodDist, obsYflat]
          -- Equivalence flattenBlocks on masks: (Fin m → Fin n → Bool) ≃ (Fin (m * n) → Bool)
          let eD : (Fin m → Fin n → Bool) ≃ (Fin (m * n) → Bool) :=
            { toFun := flattenBlocks
              invFun := fun D j i => D ⟨j.1 * n + i.1, by
                calc j.1 * n + i.1 < j.1 * n + n := Nat.add_lt_add_left i.2 _
                  _ = (j.1 + 1) * n := by ring
                  _ ≤ m * n := Nat.mul_le_mul_right n j.2⟩
              left_inv := fun D => by
                funext j i
                have hdiv : (j.1 * n + i.1) / n = j.1 := by
                  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt i.2, zero_add]
                have hmod : (j.1 * n + i.1) % n = i.1 := by
                  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
                simp [flattenBlocks, hdiv, hmod]
              right_inv := fun D => by
                funext t
                have hq : t.1 / n * n + t.1 % n = t.1 := by
                  rw [mul_comm]; exact Nat.div_add_mod t.1 n
                simp only [flattenBlocks]; congr 1; exact Fin.ext hq }
          have hw_eq : ∀ D : Fin m → Fin n → Bool,
              (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf D = maskWeight p (eD D) := fun D => by
            dsimp only [InfoTheory.Bridge.iidDist, maskDist, maskWeight]
            -- Product over Fin (m * n) equals double product over Fin m × Fin n
            let eIdx : Fin m × Fin n ≃ Fin (m * n) :=
              { toFun := fun ji => ⟨ji.1.1 * n + ji.2.1, by
                  calc ji.1.1 * n + ji.2.1 < ji.1.1 * n + n := Nat.add_lt_add_left ji.2.2 _
                    _ = (ji.1.1 + 1) * n := by ring
                    _ ≤ m * n := Nat.mul_le_mul_right n ji.1.2⟩
                invFun := fun t => (⟨t.1 / n, Nat.div_lt_of_lt_mul (by have := t.2; nlinarith)⟩,
                  ⟨t.1 % n, Nat.mod_lt t.1 (by omega)⟩)
                left_inv := fun ⟨j, i⟩ => by
                  have hn0 : 0 < n := by omega
                  ext
                  · simp [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt i.2]
                  · simp [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
                right_inv := fun t => by
                  apply Fin.ext; dsimp; rw [mul_comm]; exact Nat.div_add_mod t.1 n }
            rw [← Fintype.prod_prod_type', ← Equiv.prod_comp eIdx]
            refine Finset.prod_congr rfl fun ⟨j, i⟩ _ => ?_
            have : eD D (eIdx (j, i)) = D j i := by
              have hdiv : (j.1 * n + i.1) / n = j.1 := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt i.2, zero_add]
              have hmod : (j.1 * n + i.1) % n = i.1 := by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
              simp [eD, eIdx, flattenBlocks, hdiv, hmod]
            rw [this]
          -- Collapse the double sum on LHS and compare via eD
          calc _ = ∑ xd : (Fin m → Word n) × (Fin m → Fin n → Bool),
                if (flattenBlocks xd.1, applyMaskOut (flattenBlocks xd.1) (flattenBlocks xd.2)) = (flattenBlocks X, y) then
                  (InfoTheory.Bridge.iidDist P m).pmf xd.1 * (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf xd.2 else 0 := by
                trans (∑ xy, ∑ xd : (Fin m → Word n) × (Fin m → Fin n → Bool), if (flattenBlocks xy.1, xy.2) = (flattenBlocks X, y) ∧
                    (xd.1, applyMaskOut (flattenBlocks xd.1) (flattenBlocks xd.2)) = xy then
                    (InfoTheory.Bridge.iidDist P m).pmf xd.1 * (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf xd.2 else 0)
                · refine Finset.sum_congr rfl fun xy _ => by
                    by_cases h : (flattenBlocks xy.1, xy.2) = (flattenBlocks X, y) <;> simp [h]
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun xd _ => ?_
                  rw [Finset.sum_eq_single (xd.1, applyMaskOut (flattenBlocks xd.1) (flattenBlocks xd.2))]
                  · simp
                  · intro xy _ hxy; simp [Ne.symm hxy]
                  · intro h; exact absurd (Finset.mem_univ _) h
            _ = (InfoTheory.Bridge.iidDist P m).pmf X * ∑ D : Fin m → Fin n → Bool,
                if applyMaskOut (flattenBlocks X) (eD D) = y then maskWeight p (eD D) else 0 := by
                rw [Fintype.sum_prod_type, Finset.sum_eq_single X]
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun D _ => by
                    rw [hw_eq D]; simp only [Prod.mk.injEq, true_and]
                    change (if applyMaskOut (flattenBlocks X) (eD D) = y then (InfoTheory.Bridge.iidDist P m).pmf X * maskWeight p (eD D) else 0) = _
                    split_ifs <;> ring
                · intro X' _ hX'; apply Finset.sum_eq_zero; intro D _
                  simp [Prod.mk.injEq, hflat_inj.ne hX']
                · intro h; exact absurd (Finset.mem_univ X) h
            _ = _ := by
                congr 1
                rw [Equiv.sum_comp eD (fun D => if applyMaskOut (flattenBlocks X) D = y then maskWeight p D else 0)]
                refine Finset.sum_congr rfl fun D _ => by
                  by_cases h : applyMaskOut (flattenBlocks X) D = y
                  · rw [if_pos h, if_pos ((applyMaskOut_eq_iff _ _ _).mp h)]
                  · rw [if_neg h, if_neg (fun h' => h ((applyMaskOut_eq_iff _ _ _).mpr h'))]
        · push_neg at hex
          have hP0 : ((InfoTheory.Bridge.iidDist P m).map flattenBlocks).pmf x = 0 := by
            simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro X _; simp [hex X]
          rw [hP0, zero_mul]
          simp only [ProbDist.map, QXD, prodDist, obsYflat]
          apply Finset.sum_eq_zero; intro xy _
          have hne : (flattenBlocks xy.1, xy.2) ≠ (x, y) := fun h => hex xy.1 (Prod.mk.inj h).1
          simp [hne]
      have hmi_eq : mutualInfo (QXD.map (fun xd => (xd.1, obsYflat xd))) =
          deletionChannelMI (1 - p) (m * n) ((InfoTheory.Bridge.iidDist P m).map flattenBlocks) := by
        rw [← deletionDMC_mutualInfo_eq p hp0.le hp1.le (m * n),
          ← mutualInfo_map_injective_marker _ flattenBlocks id hflat_inj Function.injective_id]
        exact congr_arg mutualInfo hmap_eq
      rw [hmi_eq]
      exact (deletionChannelMI_le_J hp0.le hp1.le (m * n) _).trans (J_le_mul_F_add_log2 hp0.le hp1.le (m * n))
    -- Step 2: Chain rule I(X; Yflat) = m * I_P(X^n; Y(p)) - H(L | Yflat) + H(L | X, Yflat)
    -- Step 3: H(L | Yflat) ≤ H(L) = m * H(Bin(n, p))
    -- Step 4: H(L | X, Yflat) ≥ (m - 1) * η_r(P, 1 - p) via side information G on disjoint matching-cut unions!
    -- Combine via:
    --   I(X; Yblocks) = m * I_P(X^n; Y(p))
    --   I(X; Yblocks) = I(X; Yflat, L) = I(X; Yflat) + H(L | Yflat) - H(L | X, Yflat)
    --   hence I(X; Yflat) = m * I_P - H(L | Yflat) + H(L | X, Yflat)
    -- First prove: (Yflat, L) determines Yblocks bijectively (on the support of QXD)!
    have hconcat_Y : ∀ (X : Fin m → Word n) (D : Fin m → Fin n → Bool),
        List.ofFn (obsYflat (X, D)).2 = ((List.finRange m).map (fun j => List.ofFn (obsYblocks (X, D) j).2)).flatten := by
      intro X D
      simp only [obsYflat, obsYblocks, ofFn_applyMaskOut]
      -- Prove applyMask (flattenBlocks X) (flattenBlocks D) = flatten of block applyMasks
      unfold applyMask
      have hfr : List.finRange (m * n) =
          ((List.finRange m).flatMap fun j => (List.finRange n).map fun i =>
            (⟨j.1 * n + i.1, by
              calc j.1 * n + i.1 < j.1 * n + n := Nat.add_lt_add_left i.2 _
                _ = (j.1 + 1) * n := by ring
                _ ≤ m * n := Nat.mul_le_mul_right n j.2⟩ : Fin (m * n))) := by
        have hfr_ind : ∀ m' : ℕ, List.finRange (m' * n) =
            (List.finRange m').flatMap (fun j => (List.finRange n).map fun i =>
              (⟨j.1 * n + i.1, by
                calc j.1 * n + i.1 < j.1 * n + n := Nat.add_lt_add_left i.2 _
                  _ = (j.1 + 1) * n := by ring
                  _ ≤ m' * n := Nat.mul_le_mul_right n j.2⟩ : Fin (m' * n))) := by
          intro m'; induction m' with
          | zero => simp
          | succ m' ih =>
            rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton]
            have hcast : (m' + 1) * n = m' * n + n := by ring
            have hlenL : ((List.finRange m').map Fin.castSucc |>.flatMap (fun j => (List.finRange n).map fun i =>
                (⟨j.1 * n + i.1, by
                  calc j.1 * n + i.1 < j.1 * n + n := Nat.add_lt_add_left i.2 _
                    _ = (j.1 + 1) * n := by ring
                    _ ≤ (m' + 1) * n := Nat.mul_le_mul_right n j.2⟩ : Fin ((m' + 1) * n)))).length = m' * n := by
              simp [List.length_flatMap, List.map_map, Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul]
            apply List.ext_getElem
            · simp only [List.length_finRange, List.length_append, hlenL, List.length_map]; ring
            · intro k hk1 hk2
              simp only [List.getElem_finRange]
              have hk_lt : k < m' * n + n := by simp at hk1; omega
              by_cases hlt : k < m' * n
              · rw [List.getElem_append_left (by omega)]
                have hmap_eq : ((List.finRange m').map Fin.castSucc).flatMap (fun j => (List.finRange n).map fun i =>
                    (⟨j.1 * n + i.1, by
                      calc j.1 * n + i.1 < j.1 * n + n := Nat.add_lt_add_left i.2 _
                        _ = (j.1 + 1) * n := by ring
                        _ ≤ (m' + 1) * n := Nat.mul_le_mul_right n j.2⟩ : Fin ((m' + 1) * n))) =
                    (List.finRange (m' * n)).map (fun t : Fin (m' * n) => (⟨t.1, by have := t.2; nlinarith⟩ : Fin ((m' + 1) * n))) := by
                  rw [ih, List.flatMap_map, List.map_flatMap]
                  refine List.flatMap_congr fun j _ => ?_
                  rw [List.map_map]; rfl
                simp only [hmap_eq, List.getElem_map, List.getElem_finRange]
                exact Fin.ext rfl
              · rw [List.getElem_append_right (by omega)]
                simp only [hlenL, List.getElem_map, List.getElem_finRange, Fin.val_last]
                exact Fin.ext (by dsimp; omega)
        exact hfr_ind m
      rw [hfr, List.filter_flatMap, List.map_flatMap]
      rw [← List.flatMap_def]
      refine List.flatMap_congr fun j _ => ?_
      rw [List.filter_map, List.map_map]
      have hdiv : ∀ i : Fin n, (j.1 * n + i.1) / n = j.1 := fun i => by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt i.2, zero_add]
      have hmod : ∀ i : Fin n, (j.1 * n + i.1) % n = i.1 := fun i => by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
      have hlt_mn : ∀ i : Fin n, j.1 * n + i.1 < m * n := fun i => by
        calc j.1 * n + i.1 < j.1 * n + n := Nat.add_lt_add_left i.2 _
          _ = (j.1 + 1) * n := by ring
          _ ≤ m * n := Nat.mul_le_mul_right n j.2
      have hf1 : (fun i : Fin n => flattenBlocks D ⟨j.1 * n + i.1, hlt_mn i⟩) = D j := by
        funext i; dsimp only [flattenBlocks]
        have h1 : (⟨(j.1 * n + i.1) / n, (Nat.div_lt_iff_lt_mul (by omega)).mpr (hlt_mn i)⟩ : Fin m) = j := Fin.ext (hdiv i)
        have h2 : (⟨(j.1 * n + i.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := Fin.ext (hmod i)
        rw [h1, h2]
      have hf2 : (fun i : Fin n => flattenBlocks X ⟨j.1 * n + i.1, hlt_mn i⟩) = X j := by
        funext i; dsimp only [flattenBlocks]
        have h1 : (⟨(j.1 * n + i.1) / n, (Nat.div_lt_iff_lt_mul (by omega)).mpr (hlt_mn i)⟩ : Fin m) = j := Fin.ext (hdiv i)
        have h2 : (⟨(j.1 * n + i.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i := Fin.ext (hmod i)
        rw [h1, h2]
      change ((List.finRange n).filter (fun i => flattenBlocks D ⟨j.1 * n + i.1, hlt_mn i⟩)).map
          (fun i => flattenBlocks X ⟨j.1 * n + i.1, hlt_mn i⟩) = _
      rw [show (fun i : Fin n => flattenBlocks X ⟨j.1 * n + i.1, hlt_mn i⟩) = X j from hf2]
      congr 1
      exact List.filter_congr fun i _ => by rw [congr_fun hf1 i]
    -- Reconstruct obsYblocks from (obsYflat, obsL) using splitByLens!
    let recBlocks : DelOut (m * n) × (Fin m → Fin (n + 1)) → (Fin m → DelOut n) := fun ⟨y, L⟩ j =>
      let chunks := splitByLens ((List.finRange m).map (fun t => (L t).1)) (List.ofFn y.2)
      let cj := chunks.getD j.1 []
      if h : cj.length ≤ n then ⟨⟨cj.length, Nat.lt_succ_of_le h⟩, fun i => cj.get i⟩
      else ⟨⟨0, Nat.zero_lt_succ n⟩, Fin.elim0⟩
    have hrec_eq : ∀ xd : (Fin m → Word n) × (Fin m → Fin n → Bool),
        recBlocks (obsYflat xd, obsL xd) = obsYblocks xd := fun ⟨X, D⟩ => by
      funext j
      dsimp only [recBlocks]
      have hsplit : splitByLens ((List.finRange m).map (fun t => (obsL (X, D) t).1)) (List.ofFn (obsYflat (X, D)).2) =
          (List.finRange m).map (fun t => List.ofFn (obsYblocks (X, D) t).2) := by
        rw [hconcat_Y X D]
        have hlen_eq : (List.finRange m).map (fun t => (obsL (X, D) t).1) =
            ((List.finRange m).map (fun t => List.ofFn (obsYblocks (X, D) t).2)).map List.length := by
          rw [List.map_map]; refine List.map_congr_left fun t _ => by simp [obsL]
        rw [hlen_eq, splitByLens_flatten]
      rw [hsplit]
      have hget : (((List.finRange m).map (fun t => List.ofFn (obsYblocks (X, D) t).2)).getD j.1 []) =
          List.ofFn (obsYblocks (X, D) j).2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [j.2]), Option.getD_some,
          List.getElem_map, List.getElem_finRange]
        rfl
      rw [hget]
      have hle : (List.ofFn (obsYblocks (X, D) j).2).length ≤ n := by
        simp; exact Nat.lt_succ_iff.mp (obsYblocks (X, D) j).1.2
      rw [dif_pos hle]
      apply delOut_ext_ofFn; simp
    -- Step 2a: I(X; Yblocks) = m * I_P(X^n; Y(p))
    have hI_blocks : mutualInfo (QXD.map (fun xd => (xd.1, obsYblocks xd))) =
        (m : ℝ) * deletionChannelMI (1 - p) n P := by
      -- QXD.map (X, Yblocks) = (piDMC (fun _ => deletionDMC p n)).joint (InfoTheory.Bridge.iidDist P m)
      let Wpi := piDMC (fun _ : Fin m => deletionDMC p hp0.le hp1.le n)
      have hdist : QXD.map (fun xd => (xd.1, obsYblocks xd)) = Wpi.joint (InfoTheory.Bridge.iidDist P m) := by
        apply probDist_ext; intro ⟨X, Y⟩
        simp only [ProbDist.map, DMC.joint, Wpi, piDMC, deletionDMC, QXD, prodDist, obsYblocks]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single X]
        · simp only [Prod.mk.injEq, true_and]
          have hpull : ∀ D : Fin m → Fin n → Bool,
              (if (fun j => applyMaskOut (X j) (D j)) = Y then
                (InfoTheory.Bridge.iidDist P m).pmf X * (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf D else 0) =
              (InfoTheory.Bridge.iidDist P m).pmf X *
                (if (fun j => applyMaskOut (X j) (D j)) = Y then (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf D else 0) :=
            fun D => by split_ifs <;> ring
          simp_rw [hpull, ← Finset.mul_sum]
          congr 1
          simp_rw [deletionProb_eq_sum_maskWeight p]
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun D _ => ?_
          by_cases hD : (fun j => applyMaskOut (X j) (D j)) = Y
          · rw [if_pos hD]
            have hall : ∀ j : Fin m, applyMask (X j) (D j) = List.ofFn (Y j).2 := fun j =>
              (applyMaskOut_eq_iff _ _ _).mp (congr_fun hD j)
            simp only [hall, ↓reduceIte]; rfl
          · rw [if_neg hD]
            have hex : ∃ j : Fin m, applyMask (X j) (D j) ≠ List.ofFn (Y j).2 := by
              by_contra hall; push_neg at hall
              exact hD (funext fun j => (applyMaskOut_eq_iff _ _ _).mpr (hall j))
            obtain ⟨j₀, hj₀⟩ := hex
            symm; exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)
        · intro X' _ hX'; apply Finset.sum_eq_zero; intro D _; simp [Prod.mk.injEq, hX']
        · intro h; exact absurd (Finset.mem_univ X) h
      rw [hdist]
      -- Mutual information of m independent copies of (P, W) is m * W.mutualInfo P!
      rw [← deletionDMC_mutualInfo_eq p hp0.le hp1.le n P]
      change Wpi.mutualInfo (InfoTheory.Bridge.iidDist P m) = _
      -- Compute directly via H(Y) - ∑_X P(X) H(Y | X)
      rw [mutualInfo_eq_entropy_output_sub, mutualInfo_eq_entropy_output_sub]
      have hsnd_eq : (Wpi.joint (InfoTheory.Bridge.iidDist P m)).snd = InfoTheory.Bridge.iidDist ((deletionDMC p hp0.le hp1.le n).joint P).snd m := by
        apply probDist_ext; intro Y
        simp only [ProbDist.snd, DMC.joint, Wpi, piDMC, InfoTheory.Bridge.iidDist]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun X _ => by rw [Finset.prod_mul_distrib]
      rw [hsnd_eq, InfoTheory.Bridge.shannonEntropy_iidDist]
      -- Second term: ∑_X (InfoTheory.Bridge.iidDist P m).pmf X * H(Wpi(·|X)) = m * ∑_x P(x) H(W(·|x))
      have hcond_eq : ∑ X : Fin m → Word n, (InfoTheory.Bridge.iidDist P m).pmf X *
            ∑ Y : Fin m → DelOut n, negPLogP (Wpi.trans X Y) =
          (m : ℝ) * ∑ x : Word n, P.pmf x * ∑ y : DelOut n, negPLogP ((deletionDMC p hp0.le hp1.le n).trans x y) := by
        have hrow_H : ∀ X : Fin m → Word n,
            ∑ Y : Fin m → DelOut n, negPLogP (Wpi.trans X Y) =
            ∑ j : Fin m, ∑ y : DelOut n, negPLogP ((deletionDMC p hp0.le hp1.le n).trans (X j) y) := fun X => by
          -- Entropy of product distribution ∏_j dmcRow W (X j) equals ∑_j H(dmcRow W (X j))
          let R : ∀ j : Fin m, ProbDist (DelOut n) := fun j => dmcRow (deletionDMC p hp0.le hp1.le n) (X j)
          have hgen : ∀ (k : ℕ) (Rk : Fin k → ProbDist (DelOut n)),
              ∑ Y : Fin k → DelOut n, negPLogP (∏ j : Fin k, (Rk j).pmf (Y j)) =
              ∑ j : Fin k, ∑ y : DelOut n, negPLogP ((Rk j).pmf y) := by
            intro k
            induction k with
            | zero => intro _; simp [negPLogP, log2]
            | succ k ih =>
              intro Rk
              let e : (Fin (k + 1) → DelOut n) ≃ DelOut n × (Fin k → DelOut n) :=
                { toFun := fun Y => (Y 0, Y ∘ Fin.succ)
                  invFun := fun p => Fin.cons p.1 p.2
                  left_inv := fun Y => by funext i; refine Fin.cases rfl (fun _ => rfl) i
                  right_inv := fun ⟨_, _⟩ => rfl }
              rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
              have hprod : ∀ (y0 : DelOut n) (Y' : Fin k → DelOut n),
                  ∏ j : Fin (k + 1), (Rk j).pmf (e.symm (y0, Y') j) =
                  (Rk 0).pmf y0 * ∏ j : Fin k, (Rk j.succ).pmf (Y' j) := fun y0 Y' => by
                rw [Fin.prod_univ_succ]; rfl
              simp_rw [hprod]
              have hsplit : ∀ y0 : DelOut n,
                  ∑ Y' : Fin k → DelOut n, negPLogP ((Rk 0).pmf y0 * ∏ j : Fin k, (Rk j.succ).pmf (Y' j)) =
                  negPLogP ((Rk 0).pmf y0) + (Rk 0).pmf y0 * ∑ Y' : Fin k → DelOut n, negPLogP (∏ j : Fin k, (Rk j.succ).pmf (Y' j)) := fun y0 => by
                have ht : ∀ Y' : Fin k → DelOut n, negPLogP ((Rk 0).pmf y0 * ∏ j : Fin k, (Rk j.succ).pmf (Y' j)) =
                    (∏ j : Fin k, (Rk j.succ).pmf (Y' j)) * negPLogP ((Rk 0).pmf y0) +
                    (Rk 0).pmf y0 * negPLogP (∏ j : Fin k, (Rk j.succ).pmf (Y' j)) := fun Y' =>
                  negPLogP_mul_eq ((Rk 0).nonneg y0) (Finset.prod_nonneg fun j _ => (Rk j.succ).nonneg _)
                simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
                have hsum1 : ∑ Y' : Fin k → DelOut n, ∏ j : Fin k, (Rk j.succ).pmf (Y' j) = 1 := by
                  rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun j _ => (Rk j.succ).sum_one
                rw [hsum1, one_mul]
              simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, (Rk 0).sum_one, one_mul, ih (fun j => Rk j.succ)]
              rw [Fin.sum_univ_succ]
          exact hgen m R
        simp_rw [hrow_H, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hcoord : ∀ j : Fin m,
            ∑ X : Fin m → Word n, (InfoTheory.Bridge.iidDist P m).pmf X *
              ∑ y : DelOut n, negPLogP ((deletionDMC p hp0.le hp1.le n).trans (X j) y) =
            ∑ x : Word n, P.pmf x * ∑ y : DelOut n, negPLogP ((deletionDMC p hp0.le hp1.le n).trans x y) := fun j => by
          let f : Word n → ℝ := fun x => ∑ y : DelOut n, negPLogP ((deletionDMC p hp0.le hp1.le n).trans x y)
          have h1 : ∀ X : Fin m → Word n, (InfoTheory.Bridge.iidDist P m).pmf X * f (X j) =
              ∏ t : Fin m, if t = j then P.pmf (X t) * f (X t) else P.pmf (X t) := fun X => by
            dsimp only [InfoTheory.Bridge.iidDist]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [↓reduceIte, mul_comm (P.pmf (X j) * f (X j))]
            have hrest : ∏ t ∈ Finset.univ.erase j, (if t = j then P.pmf (X t) * f (X t) else P.pmf (X t)) =
                ∏ t ∈ Finset.univ.erase j, P.pmf (X t) :=
              Finset.prod_congr rfl fun t ht => if_neg (Finset.ne_of_mem_erase ht)
            rw [hrest]; ring
          change ∑ X : Fin m → Word n, (InfoTheory.Bridge.iidDist P m).pmf X * f (X j) = _
          simp_rw [h1]
          rw [← Fintype.prod_sum (fun t x => if t = j then P.pmf x * f x else P.pmf x)]
          rw [Finset.prod_eq_single j]
          · simp [f]
          · intro t _ ht; simp [ht, P.sum_one]
          · intro h; exact absurd (Finset.mem_univ j) h
        simp_rw [← Finset.mul_sum]
        rw [Finset.sum_congr rfl fun j _ => hcoord j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hcond_eq]; ring
    -- Step 2b: Chain rule I(X; Yflat) = I(X; Yblocks) - H(L | Yflat) + H(L | X, Yflat)
    have hchain_marker :
        mutualInfo (QXD.map (fun xd => (xd.1, obsYflat xd))) =
        mutualInfo (QXD.map (fun xd => (xd.1, obsYblocks xd))) -
        condEntropy (QXD.map (fun xd => (obsL xd, obsYflat xd))) +
        condEntropy (QXD.map (fun xd => (obsL xd, (xd.1, obsYflat xd)))) := by
      -- Since Yblocks = recBlocks (Yflat, L) and (Yflat, L) is a function of Yblocks,
      -- I(X; Yblocks) = I(X; (Yflat, L)) = I(X; Yflat) + H(L | Yflat) - H(L | X, Yflat)!
      have hbi : mutualInfo (QXD.map (fun xd => (xd.1, obsYblocks xd))) =
          mutualInfo (QXD.map (fun xd => (xd.1, (obsYflat xd, obsL xd)))) := by
        have h1 : QXD.map (fun xd => (xd.1, obsYblocks xd)) =
            (QXD.map (fun xd => (xd.1, (obsYflat xd, obsL xd)))).map (fun q => (q.1, recBlocks q.2)) := by
          rw [probDist_map_comp]; congr 1; funext xd; simp [Function.comp_apply, hrec_eq xd]
        let fwd : (Fin m → DelOut n) → DelOut (m * n) × (Fin m → Fin (n + 1)) := fun Yb =>
          let l := ((List.finRange m).map (fun j => List.ofFn (Yb j).2)).flatten
          (if h : l.length ≤ m * n then ⟨⟨l.length, Nat.lt_succ_of_le h⟩, fun i => l.get i⟩
           else ⟨⟨0, Nat.zero_lt_succ (m * n)⟩, Fin.elim0⟩,
           fun j => (Yb j).1)
        have hfwd_eq : ∀ xd : (Fin m → Word n) × (Fin m → Fin n → Bool),
            fwd (obsYblocks xd) = (obsYflat xd, obsL xd) := fun ⟨X, D⟩ => by
          dsimp only [fwd]
          refine Prod.ext ?_ rfl
          have hlen : (((List.finRange m).map (fun j => List.ofFn (obsYblocks (X, D) j).2)).flatten).length ≤ m * n := by
            rw [← hconcat_Y X D, List.length_ofFn]; exact Nat.lt_succ_iff.mp (obsYflat (X, D)).1.2
          rw [dif_pos hlen]
          apply delOut_ext_ofFn; simp only [List.ofFn_get]; exact (hconcat_Y X D).symm
        have h2 : QXD.map (fun xd => (xd.1, (obsYflat xd, obsL xd))) =
            (QXD.map (fun xd => (xd.1, obsYblocks xd))).map (fun q => (q.1, fwd q.2)) := by
          rw [probDist_map_comp]; congr 1; funext xd; simp [Function.comp_apply, hfwd_eq xd]
        apply le_antisymm
        · rw [h1]; exact mutualInfo_map_right_le _ recBlocks
        · rw [h2]; exact mutualInfo_map_right_le _ fwd
      rw [hbi]
      unfold mutualInfo condEntropy
      have hfst : (QXD.map (fun xd => (xd.1, (obsYflat xd, obsL xd)))).fst =
          (QXD.map (fun xd => (xd.1, obsYflat xd))).fst := by
        apply probDist_ext; intro X
        simp only [ProbDist.fst, ProbDist.map]
        rw [Finset.sum_comm]
        trans (∑ xd, if xd.1 = X then QXD.pmf xd else 0)
        · refine Finset.sum_congr rfl fun xd _ => ?_
          rw [Finset.sum_eq_single (obsYflat xd, obsL xd)]
          · simp
          · intro q _ hq; simp [Prod.mk.injEq, Ne.symm hq]
          · intro h; exact absurd (Finset.mem_univ _) h
        · symm; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun xd _ => ?_
          rw [Finset.sum_eq_single (obsYflat xd)]
          · simp
          · intro q _ hq; simp [Prod.mk.injEq, Ne.symm hq]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hsnd1 : (QXD.map (fun xd => (obsL xd, obsYflat xd))).snd =
          (QXD.map (fun xd => (xd.1, obsYflat xd))).snd := by
        apply probDist_ext; intro y
        simp only [ProbDist.snd, ProbDist.map]
        rw [Finset.sum_comm]
        trans (∑ xd, if obsYflat xd = y then QXD.pmf xd else 0)
        · refine Finset.sum_congr rfl fun xd _ => ?_
          rw [Finset.sum_eq_single (obsL xd)]
          · simp
          · intro l _ hl; simp [Prod.mk.injEq, Ne.symm hl]
          · intro h; exact absurd (Finset.mem_univ _) h
        · symm; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun xd _ => ?_
          rw [Finset.sum_eq_single xd.1]
          · simp
          · intro X _ hX; simp [Prod.mk.injEq, Ne.symm hX]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hsnd2 : (QXD.map (fun xd => (obsL xd, (xd.1, obsYflat xd)))).snd =
          QXD.map (fun xd => (xd.1, obsYflat xd)) := by
        apply probDist_ext; intro ⟨X, y⟩
        simp only [ProbDist.snd, ProbDist.map]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xd _ => ?_
        rw [Finset.sum_eq_single (obsL xd)]
        · simp
        · intro l _ hl; simp [Prod.mk.injEq, Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hH_YL : shannonEntropy (QXD.map (fun xd => (xd.1, (obsYflat xd, obsL xd)))).snd =
          shannonEntropy (QXD.map (fun xd => (obsL xd, obsYflat xd))) := by
        have hm : (QXD.map (fun xd => (xd.1, (obsYflat xd, obsL xd)))).snd =
            (QXD.map (fun xd => (obsL xd, obsYflat xd))).map Prod.swap := by
          apply probDist_ext; intro ⟨y, l⟩
          simp only [ProbDist.snd, ProbDist.map]
          rw [Finset.sum_comm]
          trans (∑ xd, if (obsYflat xd, obsL xd) = (y, l) then QXD.pmf xd else 0)
          · refine Finset.sum_congr rfl fun xd _ => ?_
            rw [Finset.sum_eq_single xd.1]
            · simp
            · intro X _ hX; simp [Prod.mk.injEq, Ne.symm hX]
            · intro h; exact absurd (Finset.mem_univ _) h
          · symm
            rw [Finset.sum_eq_single (l, y)]
            · simp only [Prod.swap_prod_mk, ↓reduceIte]
              refine Finset.sum_congr rfl fun xd _ => by
                by_cases h1 : obsYflat xd = y <;> by_cases h2 : obsL xd = l
                · rw [if_pos (Prod.ext h2 h1), if_pos (Prod.ext h1 h2)]
                · rw [if_neg (fun h => h2 (Prod.mk.inj h).1), if_neg (fun h => h2 (Prod.mk.inj h).2)]
                · rw [if_neg (fun h => h1 (Prod.mk.inj h).2), if_neg (fun h => h1 (Prod.mk.inj h).1)]
                · rw [if_neg (fun h => h1 (Prod.mk.inj h).2), if_neg (fun h => h1 (Prod.mk.inj h).1)]
            · intro q _ hq
              have : q.swap ≠ (y, l) := fun h => hq (by cases q; simp at h; exact Prod.ext h.2 h.1)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [hm]; exact shannonEntropy_map_injective _ Prod.swap Prod.swap_injective
      have hH_XYL : shannonEntropy (QXD.map (fun xd => (xd.1, (obsYflat xd, obsL xd)))) =
          shannonEntropy (QXD.map (fun xd => (obsL xd, (xd.1, obsYflat xd)))) := by
        let rot : (Fin m → Word n) × (DelOut (m * n) × (Fin m → Fin (n + 1))) →
            (Fin m → Fin (n + 1)) × ((Fin m → Word n) × DelOut (m * n)) :=
          fun q => (q.2.2, (q.1, q.2.1))
        have hrot_inj : Function.Injective rot := by
          intro ⟨x1, y1, l1⟩ ⟨x2, y2, l2⟩ h
          simp only [rot, Prod.mk.injEq] at h
          exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1)
        have hm : QXD.map (fun xd => (obsL xd, (xd.1, obsYflat xd))) =
            (QXD.map (fun xd => (xd.1, (obsYflat xd, obsL xd)))).map rot := by
          rw [probDist_map_comp]; rfl
        rw [hm, shannonEntropy_map_injective _ rot hrot_inj]
      rw [hfst, hsnd1, hsnd2, hH_YL, hH_XYL]; ring
    -- Step 3: H(L | Yflat) ≤ H(L) = m * H(Bin(n, p))
    have hH_L_ub : condEntropy (QXD.map (fun xd => (obsL xd, obsYflat xd))) ≤
        (m : ℝ) * shannonEntropy (binomDist n p hp0.le hp1.le) := by
      have h1 : condEntropy (QXD.map (fun xd => (obsL xd, obsYflat xd))) ≤
          shannonEntropy (QXD.map (fun xd => (obsL xd, obsYflat xd))).fst := by
        have hmi := mutualInfo_nonneg (QXD.map (fun xd => (obsL xd, obsYflat xd)))
        unfold mutualInfo at hmi; unfold condEntropy; linarith
      have hfst_L : (QXD.map (fun xd => (obsL xd, obsYflat xd))).fst =
          InfoTheory.Bridge.iidDist (binomDist n p hp0.le hp1.le) m := by
        apply probDist_ext; intro L
        simp only [ProbDist.fst, ProbDist.map, QXD, prodDist, InfoTheory.Bridge.iidDist]
        rw [Finset.sum_comm]
        have hcollapse : ∀ xd : (Fin m → Word n) × (Fin m → Fin n → Bool),
            ∑ y : DelOut (m * n), (if (obsL xd, obsYflat xd) = (L, y) then
              (∏ j, P.pmf (xd.1 j)) * ∏ j, (maskDist p hp0.le hp1.le n).pmf (xd.2 j) else 0) =
            if obsL xd = L then (∏ j, P.pmf (xd.1 j)) * ∏ j, (maskDist p hp0.le hp1.le n).pmf (xd.2 j) else 0 := fun xd => by
          rw [Finset.sum_eq_single (obsYflat xd)]
          · simp [Prod.mk.injEq]
          · intro y _ hy; simp [Prod.mk.injEq, Ne.symm hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hcollapse, Fintype.sum_prod_type]
        have hL_indep : ∀ X : Fin m → Word n,
            (∑ D : Fin m → Fin n → Bool, if obsL (X, D) = L then
              (∏ j, P.pmf (X j)) * ∏ j, (maskDist p hp0.le hp1.le n).pmf (D j) else 0) =
            (∏ j, P.pmf (X j)) * ∏ j : Fin m, (binomDist n p hp0.le hp1.le).pmf (L j) := fun X => by
          have hterm : ∀ D : Fin m → Fin n → Bool,
              (if obsL (X, D) = L then (∏ j, P.pmf (X j)) * ∏ j, (maskDist p hp0.le hp1.le n).pmf (D j) else 0) =
              (∏ j, P.pmf (X j)) * ∏ j : Fin m,
                if (Finset.univ.filter (fun i : Fin n => D j i = true)).card = (L j).1 then
                  maskWeight p (D j) else 0 := fun D => by
            by_cases hD : obsL (X, D) = L
            · rw [if_pos hD]
              congr 1; refine Finset.prod_congr rfl fun j _ => ?_
              have hj : (Finset.univ.filter (fun i : Fin n => D j i = true)).card = (L j).1 := by
                have := congr_arg Fin.val (congr_fun hD j)
                simpa [obsL, obsYblocks, applyMaskOut, length_applyMask] using this
              rw [if_pos hj]; rfl
            · rw [if_neg hD]
              have hex : ∃ j : Fin m, (Finset.univ.filter (fun i : Fin n => D j i = true)).card ≠ (L j).1 := by
                by_contra hall; push_neg at hall
                exact hD (funext fun j => Fin.ext (by
                  simpa [obsL, obsYblocks, applyMaskOut, length_applyMask] using hall j))
              obtain ⟨j₀, hj₀⟩ := hex
              have hzero : (∏ j : Fin m,
                  if (Finset.univ.filter (fun i : Fin n => D j i = true)).card = (L j).1 then
                    maskWeight p (D j) else 0) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)
              rw [hzero, mul_zero]
          simp_rw [hterm, ← Finset.mul_sum]
          congr 1
          rw [← Fintype.prod_sum (fun j (d : Fin n → Bool) =>
            if (Finset.univ.filter (fun i : Fin n => d i = true)).card = (L j).1 then maskWeight p d else 0)]
          refine Finset.prod_congr rfl fun j _ => ?_
          -- ∑ D_j : Fin n → Bool, if weight(D_j) = L j then maskWeight p D_j else 0 = binomDist.pmf (L j)
          rw [← Finset.sum_filter]
          have hconst : ∀ d ∈ Finset.univ.filter (fun d : Fin n → Bool =>
              (Finset.univ.filter (fun i : Fin n => d i = true)).card = (L j).1),
              maskWeight p d = p ^ (L j).1 * (1 - p) ^ (n - (L j).1) := fun d hd => by
            rw [maskWeight_eq_pow, (Finset.mem_filter.mp hd).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun d : Fin n → Bool =>
              (Finset.univ.filter (fun i : Fin n => d i = true)).card = (L j).1)).card = Nat.choose n (L j).1 := by
            let e : (Fin n → Bool) ≃ Finset (Fin n) :=
              { toFun := fun d => Finset.univ.filter (fun i => d i = true)
                invFun := fun S i => decide (i ∈ S)
                left_inv := fun d => by funext i; cases h : d i <;> simp [h]
                right_inv := fun S => by ext i; simp }
            have h1 : (Finset.univ.filter (fun d : Fin n → Bool =>
                (Finset.univ.filter (fun i : Fin n => d i = true)).card = (L j).1)).card =
                (Finset.powersetCard (L j).1 (Finset.univ : Finset (Fin n))).card :=
              Finset.card_bij (fun d _ => e d)
                (fun d hd => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hd).2⟩)
                (fun _ _ _ _ h => e.injective h)
                (fun S hS => ⟨e.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (congr_arg Finset.card (e.apply_symm_apply S)).trans (Finset.mem_powersetCard.mp hS).2⟩,
                  e.apply_symm_apply S⟩)
            rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          rw [hcard, binomDist_pmf n p hp0.le hp1.le (L j)]; ring
        simp_rw [hL_indep, ← Finset.sum_mul]
        have hsumP : ∑ X : Fin m → Word n, ∏ j : Fin m, P.pmf (X j) = 1 := (InfoTheory.Bridge.iidDist P m).sum_one
        rw [hsumP, one_mul]
      rw [hfst_L, InfoTheory.Bridge.shannonEntropy_iidDist] at h1
      exact h1
    -- Step 4: H(L | X, Yflat) ≥ (m - 1) * η_r(P, 1 - p) via side information G on disjoint matching-cut unions!
    have hH_L_lb : ((m - 1 : ℕ) : ℝ) * eta_r (by omega) P p r ≤
        condEntropy (QXD.map (fun xd => (obsL xd, (xd.1, obsYflat xd)))) := by
      -- For each block j and position i, is (j, i) inside the left or right half of a matching cut?
      -- Cut c ∈ Fin (m - 1) connects block c (terminal a_c positions) and block c + 1 (initial b_c positions).
      -- Since r ≤ n / 2, for any block j, initial [0, b_{j-1}) and terminal [n - a_j, n) are disjoint!
      let matchCut (X : Fin m → Word n) (c : Fin (m - 1)) : Bool :=
        decide (X ⟨c.1, by omega⟩ ⟨n - 1, by omega⟩ = X ⟨c.1 + 1, by omega⟩ ⟨0, by omega⟩)
      let leftLen (X : Fin m → Word n) (c : Fin (m - 1)) : ℕ :=
        if matchCut X c then truncTerminalRun r (X ⟨c.1, by omega⟩) else 0
      let rightLen (X : Fin m → Word n) (c : Fin (m - 1)) : ℕ :=
        if matchCut X c then truncInitialRun r (X ⟨c.1 + 1, by omega⟩) else 0
      let inUnion (X : Fin m → Word n) (j : Fin m) (i : Fin n) : Bool :=
        (if h1 : 0 < j.1 then decide (i.1 < rightLen X ⟨j.1 - 1, by omega⟩) else false) ||
        (if h2 : j.1 + 1 < m then decide (n - leftLen X ⟨j.1, by omega⟩ ≤ i.1) else false)
      -- Side information G(X, D) = (outside flags D_out, cut totals K : Fin (m - 1) → Fin (2 * r + 1))
      let obsDout (xd : (Fin m → Word n) × (Fin m → Fin n → Bool)) : Fin m → Fin n → Bool :=
        fun j i => if inUnion xd.1 j i then false else xd.2 j i
      let obsU (xd : (Fin m → Word n) × (Fin m → Fin n → Bool)) (c : Fin (m - 1)) : Fin (r + 1) :=
        ⟨(Finset.univ.filter (fun i : Fin n => n - leftLen xd.1 c ≤ i.1 ∧ xd.2 ⟨c.1, by omega⟩ i = true)).card, by
          have hle : leftLen xd.1 c ≤ r := by
            dsimp [leftLen]; split_ifs
            · exact (truncTerminalRun_le r _).trans (min_le_left _ _)
            · exact Nat.zero_le _
          have hcard : (Finset.univ.filter (fun i : Fin n => n - leftLen xd.1 c ≤ i.1 ∧ xd.2 ⟨c.1, by omega⟩ i = true)).card ≤
              (Finset.univ.filter (fun i : Fin n => n - leftLen xd.1 c ≤ i.1)).card :=
            Finset.card_le_card (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1)
          have hcnt : (Finset.univ.filter (fun i : Fin n => n - leftLen xd.1 c ≤ i.1)).card = leftLen xd.1 c := by
            have hle_n : leftLen xd.1 c ≤ n := by
              dsimp [leftLen]; split_ifs
              · exact (truncTerminalRun_le r _).trans (min_le_right _ _)
              · exact Nat.zero_le _
            refine Finset.card_bij (fun (i : Fin n) hi =>
              (⟨i.1 - (n - leftLen xd.1 c), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩ : Fin (leftLen xd.1 c)))
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb h => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                have hv := congr_arg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
              (fun k _ => ⟨⟨n - leftLen xd.1 c + k.1, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                Fin.ext (by dsimp; omega)⟩) |>.trans (by simp)
          omega⟩
      let obsV (xd : (Fin m → Word n) × (Fin m → Fin n → Bool)) (c : Fin (m - 1)) : Fin (r + 1) :=
        ⟨(Finset.univ.filter (fun i : Fin n => i.1 < rightLen xd.1 c ∧ xd.2 ⟨c.1 + 1, by omega⟩ i = true)).card, by
          have hle : rightLen xd.1 c ≤ r := by
            dsimp [rightLen]; split_ifs
            · exact (truncInitialRun_le r _).trans (min_le_left _ _)
            · exact Nat.zero_le _
          have hcard : (Finset.univ.filter (fun i : Fin n => i.1 < rightLen xd.1 c ∧ xd.2 ⟨c.1 + 1, by omega⟩ i = true)).card ≤
              (Finset.univ.filter (fun i : Fin n => i.1 < rightLen xd.1 c)).card :=
            Finset.card_le_card (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1)
          have hcnt : (Finset.univ.filter (fun i : Fin n => i.1 < rightLen xd.1 c)).card = rightLen xd.1 c := by
            have hle_n : rightLen xd.1 c ≤ n := by
              dsimp [rightLen]; split_ifs
              · exact (truncInitialRun_le r _).trans (min_le_right _ _)
              · exact Nat.zero_le _
            refine Finset.card_bij (fun (i : Fin n) hi =>
              (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (rightLen xd.1 c)))
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
              (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩) |>.trans (by simp)
          omega⟩
      let obsK (xd : (Fin m → Word n) × (Fin m → Fin n → Bool)) (c : Fin (m - 1)) : Fin (2 * r + 1) :=
        ⟨(obsU xd c).1 + (obsV xd c).1, by have := (obsU xd c).2; have := (obsV xd c).2; omega⟩
      let obsG (xd : (Fin m → Word n) × (Fin m → Fin n → Bool)) := (obsDout xd, obsK xd)
      -- (X, G) determines Yflat completely!
      have hY_of_XG : ∃ fY : (Fin m → Word n) × ((Fin m → Fin n → Bool) × (Fin (m - 1) → Fin (2 * r + 1))) → DelOut (m * n),
          ∀ xd, fY (xd.1, obsG xd) = obsYflat xd := by
        -- Construct Yflat from (X, Dout, K): replace each union's bits by K_c copies of the shared bit!
        let fY : (Fin m → Word n) × ((Fin m → Fin n → Bool) × (Fin (m - 1) → Fin (2 * r + 1))) → DelOut (m * n) :=
          fun ⟨X, Dout, K⟩ =>
            -- For each block j, outside bits in order + (if j < m-1) K_j copies of X j (n-1)
            let l : List Bool := ((List.finRange m).flatMap fun j =>
              ((List.finRange n).filter (fun i => Dout j i)).map (X j) ++
              if h : j.1 + 1 < m then List.replicate (K ⟨j.1, by omega⟩).1 (X j ⟨n - 1, by omega⟩) else [])
            if hlen : l.length ≤ m * n then ⟨⟨l.length, Nat.lt_succ_of_le hlen⟩, fun i => l.get i⟩
            else ⟨⟨0, Nat.zero_lt_succ (m * n)⟩, Fin.elim0⟩
        refine ⟨fY, fun ⟨X, D⟩ => ?_⟩
        -- Show List.ofFn (fY (X, obsG (X, D))).2 = List.ofFn (obsYflat (X, D)).2
        have hlist : ((List.finRange m).flatMap fun j =>
              ((List.finRange n).filter (fun i => obsDout (X, D) j i)).map (X j) ++
              if h : j.1 + 1 < m then List.replicate (obsK (X, D) ⟨j.1, by omega⟩).1 (X j ⟨n - 1, by omega⟩) else []) =
            List.ofFn (obsYflat (X, D)).2 := by
          rw [hconcat_Y X D, ← List.flatMap_def]
          -- Each block j's applyMask splits into 3 disjoint contiguous pieces:
          --   head (i < rightLen (j-1)), middle (not inUnion), tail (n - leftLen j ≤ i)
          -- Moving each block j's head (for j ≥ 1) to the end of block j - 1 gives K_{j-1} copies of the shared bit!
          have hblock_split : ∀ j : Fin m,
              List.ofFn (obsYblocks (X, D) j).2 =
              (if h1 : 0 < j.1 then List.replicate (obsV (X, D) ⟨j.1 - 1, by omega⟩).1 (X ⟨j.1 - 1, by omega⟩ ⟨n - 1, by omega⟩) else []) ++
              ((List.finRange n).filter (fun i => obsDout (X, D) j i)).map (X j) ++
              (if h2 : j.1 + 1 < m then List.replicate (obsU (X, D) ⟨j.1, by omega⟩).1 (X j ⟨n - 1, by omega⟩) else []) := fun j => by
            -- Split List.finRange n into 3 contiguous slices [0, R_j), [R_j, n - L_j), [n - L_j, n) where R_j + L_j ≤ 2r ≤ n!
            let Rj : ℕ := if h1 : 0 < j.1 then rightLen X ⟨j.1 - 1, by omega⟩ else 0
            let Lj : ℕ := if h2 : j.1 + 1 < m then leftLen X ⟨j.1, by omega⟩ else 0
            have hRj_le : Rj ≤ r := by
              dsimp [Rj]; split_ifs
              · dsimp [rightLen]; split_ifs; exact (truncInitialRun_le r _).trans (min_le_left _ _); exact Nat.zero_le _
              · exact Nat.zero_le _
            have hLj_le : Lj ≤ r := by
              dsimp [Lj]; split_ifs
              · dsimp [leftLen]; split_ifs; exact (truncTerminalRun_le r _).trans (min_le_left _ _); exact Nat.zero_le _
              · exact Nat.zero_le _
            have hRL : Rj + Lj ≤ n := by omega
            have hsplit_fr : List.finRange n =
                (List.finRange n).filter (fun i => decide (i.1 < Rj)) ++
                (List.finRange n).filter (fun i => decide (Rj ≤ i.1 ∧ i.1 < n - Lj)) ++
                (List.finRange n).filter (fun i => decide (n - Lj ≤ i.1)) :=
              finRange_split_three n Rj (n - Lj) (by omega) (Nat.sub_le n Lj)
            simp only [obsYblocks, ofFn_applyMaskOut, applyMask]
            conv_lhs => rw [hsplit_fr, List.filter_append, List.filter_append, List.map_append, List.map_append]
            congr 1
            · congr 1
              · -- First piece = replicate (obsV (j-1)) (X (j-1) (n-1))
                by_cases h1 : 0 < j.1
                · rw [dif_pos h1]
                  have hRj_eq : Rj = rightLen X ⟨j.1 - 1, by omega⟩ := dif_pos h1
                  have hfilt_len : (((List.finRange n).filter (fun i => decide (i.1 < Rj))).filter (fun i => D j i)).length =
                      (obsV (X, D) ⟨j.1 - 1, by omega⟩).1 := by
                    dsimp only [obsV]
                    rw [List.filter_filter]
                    have hnd := (List.nodup_finRange n).filter (fun i => D j i && decide (i.1 < Rj))
                    rw [← List.toFinset_card_of_nodup hnd]
                    congr 1; ext i
                    have hj_eq : (⟨(j.1 - 1) + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
                    simp [List.mem_toFinset, List.mem_filter, hRj_eq, hj_eq, and_comm]
                  apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hfilt_len])
                  intro k hk1 hk2
                  simp only [List.getElem_map, List.getElem_replicate]
                  set idx := (((List.finRange n).filter (fun i => decide (i.1 < Rj))).filter (fun i => D j i))[k]'(by simpa using hk1)
                  have hmem : idx ∈ ((List.finRange n).filter (fun i => decide (i.1 < Rj))).filter (fun i => D j i) := List.getElem_mem _
                  have hlt : idx.1 < rightLen X ⟨j.1 - 1, by omega⟩ := by
                    have := (List.mem_filter.mp (List.mem_filter.mp hmem).1).2
                    simpa [hRj_eq] using this
                  have hmc : matchCut X ⟨j.1 - 1, by omega⟩ = true := by
                    by_contra hmc; simp [rightLen, Bool.eq_false_iff.mpr hmc] at hlt
                  have hlt' : idx.1 < truncInitialRun r (X j) := by
                    have hj_eq : (⟨(j.1 - 1) + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
                    simpa [rightLen, hmc, hj_eq] using hlt
                  have hconst := truncInitialRun_eq_const (by omega) r (X j) idx.1 hlt'
                  have hmatch : X ⟨j.1 - 1, by omega⟩ ⟨n - 1, by omega⟩ = X j ⟨0, by omega⟩ := by
                    have hj_eq : (⟨(j.1 - 1) + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
                    simpa [matchCut, hj_eq] using hmc
                  rw [hmatch]; exact hconst
                · rw [dif_neg h1]
                  have hRj0 : Rj = 0 := dif_neg h1
                  simp [hRj0]
              · -- Middle piece = obsDout
                rw [List.filter_filter]
                congr 1; refine List.filter_congr fun i _ => ?_
                have hin_eq : inUnion X j i = (decide (i.1 < Rj) || decide (n - Lj ≤ i.1)) := by
                  dsimp only [inUnion, Rj, Lj]
                  by_cases h1 : 0 < j.1 <;> by_cases h2 : j.1 + 1 < m <;>
                    simp [h1, h2, Nat.not_lt_zero, not_le.mpr i.2]
                dsimp only [obsDout]; rw [hin_eq]
                cases hDi : D j i <;> by_cases ha : i.1 < Rj <;> by_cases hb : n - Lj ≤ i.1 <;>
                  simp [ha, hb, show Rj ≤ i.1 ↔ ¬(i.1 < Rj) by omega, show i.1 < n - Lj ↔ ¬(n - Lj ≤ i.1) by omega]
            · -- Last piece = replicate (obsU j) (X j (n-1))
              by_cases h2 : j.1 + 1 < m
              · rw [dif_pos h2]
                have hLj_eq : Lj = leftLen X ⟨j.1, by omega⟩ := dif_pos h2
                have hfilt_len : (((List.finRange n).filter (fun i => decide (n - Lj ≤ i.1))).filter (fun i => D j i)).length =
                    (obsU (X, D) ⟨j.1, by omega⟩).1 := by
                  dsimp only [obsU]
                  rw [List.filter_filter]
                  have hnd := (List.nodup_finRange n).filter (fun i => D j i && decide (n - Lj ≤ i.1))
                  rw [← List.toFinset_card_of_nodup hnd]
                  congr 1; ext i
                  simp [List.mem_toFinset, List.mem_filter, hLj_eq, and_comm]
                apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hfilt_len])
                intro k hk1 hk2
                simp only [List.getElem_map, List.getElem_replicate]
                set idx := (((List.finRange n).filter (fun i => decide (n - Lj ≤ i.1))).filter (fun i => D j i))[k]'(by simpa using hk1)
                have hmem : idx ∈ ((List.finRange n).filter (fun i => decide (n - Lj ≤ i.1))).filter (fun i => D j i) := List.getElem_mem _
                have hge : n - leftLen X ⟨j.1, by omega⟩ ≤ idx.1 := by
                  have := (List.mem_filter.mp (List.mem_filter.mp hmem).1).2
                  simpa [hLj_eq] using this
                have hmc : matchCut X ⟨j.1, by omega⟩ = true := by
                  by_contra hmc
                  have h0 : leftLen X ⟨j.1, by omega⟩ = 0 := by simp [leftLen, Bool.eq_false_iff.mpr hmc]
                  rw [h0, Nat.sub_zero] at hge; exact absurd hge (not_le.mpr idx.2)
                have hlt' : n - 1 - idx.1 < truncTerminalRun r (X j) := by
                  have hlen_le : truncTerminalRun r (X j) ≤ n := (truncTerminalRun_le r _).trans (min_le_right _ _)
                  have hle_eq : leftLen X ⟨j.1, by omega⟩ = truncTerminalRun r (X j) := by simp [leftLen, hmc]
                  rw [hle_eq] at hge; omega
                have hconst := truncTerminalRun_eq_const (by omega) r (X j) (n - 1 - idx.1) hlt'
                have hidx_eq : (⟨n - 1 - (n - 1 - idx.1), by omega⟩ : Fin n) = idx := Fin.ext (by dsimp; omega)
                rwa [hidx_eq] at hconst
              · rw [dif_neg h2]
                have hLj0 : Lj = 0 := dif_neg h2
                have hemp : (List.finRange n).filter (fun i : Fin n => decide (n - 0 ≤ i.1)) = [] := by
                  rw [List.filter_eq_nil_iff]; intro i _; simp
                simp [hLj0, hemp]
          -- Now reassociate the flatMap by shifting each V_{j-1} to the end of block j - 1!
          -- Define general list reassociation lemma:
          have hreassoc : ∀ (k : ℕ) (hk : k ≤ m) (A B C : Fin m → List Bool),
              (∀ j : Fin m, j.1 = 0 → A j = []) →
              (∀ j : Fin m, j.1 + 1 = m → C j = []) →
              ((List.finRange k).flatMap fun j =>
                B ⟨j.1, by omega⟩ ++ (C ⟨j.1, by omega⟩ ++ if h : j.1 + 1 < k then A ⟨j.1 + 1, by omega⟩ else [])) =
              ((List.finRange k).flatMap fun j =>
                A ⟨j.1, by omega⟩ ++ B ⟨j.1, by omega⟩ ++ C ⟨j.1, by omega⟩) := by
            intro k
            induction k with
            | zero => intro _ _ _ _ _ _; simp
            | succ k ih =>
              intro hk A B C hA0 hCm
              rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton,
                List.flatMap_append, List.flatMap_singleton]
              cases k with
              | zero =>
                simp [hA0 ⟨0, by omega⟩ rfl]
              | succ k' =>
                -- Pull out the last A term from the prefix flatMap
                have hih := ih (by omega) A B C hA0 hCm
                have hpref :
                    ((List.finRange (k' + 1)).map Fin.castSucc).flatMap (fun j =>
                      B ⟨j.1, by omega⟩ ++ (C ⟨j.1, by omega⟩ ++ if h : j.1 + 1 < k' + 2 then A ⟨j.1 + 1, by omega⟩ else [])) =
                    ((List.finRange (k' + 1)).flatMap (fun j =>
                      B ⟨j.1, by omega⟩ ++ (C ⟨j.1, by omega⟩ ++ if h : j.1 + 1 < k' + 1 then A ⟨j.1 + 1, by omega⟩ else []))) ++
                    A ⟨k' + 1, by omega⟩ := by
                  conv_lhs => rw [List.flatMap_map, List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton]
                  conv_rhs => rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton]
                  simp only [Function.comp_def, Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
                    show k' + 1 < k' + 2 by omega, List.append_nil, List.append_assoc]
                  congr 1
                  rw [List.flatMap_map, List.flatMap_map]
                  refine List.flatMap_congr fun j _ => ?_
                  have hj : j.1 + 1 < k' + 1 := by have := j.2; omega
                  have hj2 : j.1 + 1 < k' + 2 := by omega
                  simp [hj, hj2]
                rw [hpref, hih]
                have hr : ((List.finRange (k' + 1)).map Fin.castSucc).flatMap (fun j =>
                    A ⟨j.1, by omega⟩ ++ B ⟨j.1, by omega⟩ ++ C ⟨j.1, by omega⟩) =
                    (List.finRange (k' + 1)).flatMap (fun j =>
                    A ⟨j.1, by omega⟩ ++ B ⟨j.1, by omega⟩ ++ C ⟨j.1, by omega⟩) := by
                  rw [List.flatMap_map]; rfl
                rw [hr]
                simp [List.append_assoc]
          have hA0 : ∀ j : Fin m, j.1 = 0 →
              (if h1 : 0 < j.1 then List.replicate (obsV (X, D) ⟨j.1 - 1, by omega⟩).1 (X ⟨j.1 - 1, by omega⟩ ⟨n - 1, by omega⟩) else []) = [] :=
            fun j hj => by rw [dif_neg (by omega)]
          have hCm : ∀ j : Fin m, j.1 + 1 = m →
              (if h2 : j.1 + 1 < m then List.replicate (obsU (X, D) ⟨j.1, by omega⟩).1 (X j ⟨n - 1, by omega⟩) else []) = [] :=
            fun j hj => by rw [dif_neg (by omega)]
          have hra := hreassoc m le_rfl
            (fun j => if h1 : 0 < j.1 then List.replicate (obsV (X, D) ⟨j.1 - 1, by omega⟩).1 (X ⟨j.1 - 1, by omega⟩ ⟨n - 1, by omega⟩) else [])
            (fun j => ((List.finRange n).filter (fun i => obsDout (X, D) j i)).map (X j))
            (fun j => if h2 : j.1 + 1 < m then List.replicate (obsU (X, D) ⟨j.1, by omega⟩).1 (X j ⟨n - 1, by omega⟩) else [])
            hA0 hCm
          have hra' :
              ((List.finRange m).flatMap fun j =>
                ((List.finRange n).filter (fun i => obsDout (X, D) j i)).map (X j) ++
                ((if h2 : j.1 + 1 < m then List.replicate (obsU (X, D) ⟨j.1, by omega⟩).1 (X j ⟨n - 1, by omega⟩) else []) ++
                 (if h : j.1 + 1 < m then
                   if h1 : 0 < j.1 + 1 then List.replicate (obsV (X, D) ⟨j.1, by omega⟩).1 (X j ⟨n - 1, by omega⟩) else []
                  else []))) =
              ((List.finRange m).flatMap fun j => List.ofFn (obsYblocks (X, D) j).2) := by
            calc _ = ((List.finRange m).flatMap fun j =>
                    ((List.finRange n).filter (fun i => obsDout (X, D) ⟨j.1, j.2⟩ i)).map (X ⟨j.1, j.2⟩) ++
                    ((if h2 : (⟨j.1, j.2⟩ : Fin m).1 + 1 < m then List.replicate (obsU (X, D) ⟨(⟨j.1, j.2⟩ : Fin m).1, by omega⟩).1 (X ⟨j.1, j.2⟩ ⟨n - 1, by omega⟩) else []) ++
                     (if h : j.1 + 1 < m then
                       if h1 : 0 < (⟨j.1 + 1, h⟩ : Fin m).1 then List.replicate (obsV (X, D) ⟨(⟨j.1 + 1, h⟩ : Fin m).1 - 1, by omega⟩).1 (X ⟨(⟨j.1 + 1, h⟩ : Fin m).1 - 1, by omega⟩ ⟨n - 1, by omega⟩) else []
                      else []))) := by
                  refine List.flatMap_congr fun j _ => rfl
              _ = _ := hra.trans (List.flatMap_congr fun j _ => (hblock_split j).symm)
          rw [← hra']
          refine List.flatMap_congr fun j _ => ?_
          congr 1
          by_cases hj : j.1 + 1 < m
          · simp only [hj, ↓reduceDIte, show 0 < j.1 + 1 by omega]
            rw [← List.replicate_add]
          · simp [hj]
        have hlen_le : (((List.finRange m).flatMap fun j =>
              ((List.finRange n).filter (fun i => obsDout (X, D) j i)).map (X j) ++
              if h : j.1 + 1 < m then List.replicate (obsK (X, D) ⟨j.1, by omega⟩).1 (X j ⟨n - 1, by omega⟩) else [])).length ≤ m * n := by
          rw [hlist, List.length_ofFn]; exact Nat.lt_succ_iff.mp (obsYflat (X, D)).1.2
        dsimp only [fY]
        rw [dif_pos hlen_le]
        apply delOut_ext_ofFn; simp only [List.ofFn_get]; exact hlist
      obtain ⟨fY, hfY⟩ := hY_of_XG
      -- Step 4a: H(L | X, Yflat) ≥ H(L | X, G) because (X, G) determines (X, Yflat)!
      have hH_L_ge_G : condEntropy (QXD.map (fun xd => (obsL xd, (xd.1, obsG xd)))) ≤
          condEntropy (QXD.map (fun xd => (obsL xd, (xd.1, obsYflat xd)))) :=
        condEntropy_map_right_ge_of_eq QXD obsL (fun xd => (xd.1, obsG xd))
          (fun xd => (xd.1, obsYflat xd)) (fun xg => (xg.1, fY xg)) (fun xd => by simp [hfY xd])
      -- Step 4b: Given (X, G), L and U = (obsU c)_{c : Fin (m - 1)} determine each other bijectively!
      -- Specifically:
      --   (obsL xd j).1 = outsideCount j + (if j > 0 then K_{j-1} - U_{j-1} else 0) + (if j + 1 < m then U_j else 0),
      --   so U_j = (∑_{t ≤ j} (obsL xd t).1) - (∑_{t ≤ j} outsideCount t) - (∑_{t < j} K_t)!
      have hH_L_eq_U : condEntropy (QXD.map (fun xd => (obsL xd, (xd.1, obsG xd)))) =
          condEntropy (QXD.map (fun xd => (obsU xd, (xd.1, obsG xd)))) := by
        let outCnt (Dout : Fin m → Fin n → Bool) (j : Fin m) : ℕ :=
          (Finset.univ.filter (fun i : Fin n => Dout j i = true)).card
        have hL_from_U : ∀ xd (j : Fin m),
            (obsL xd j).1 = outCnt (obsDout xd) j +
              (if h1 : 0 < j.1 then (obsK xd ⟨j.1 - 1, by omega⟩).1 - (obsU xd ⟨j.1 - 1, by omega⟩).1 else 0) +
              (if h2 : j.1 + 1 < m then (obsU xd ⟨j.1, by omega⟩).1 else 0) := fun ⟨X, D⟩ j => by
          -- Partition surviving bits of block j into [0, Rj), [Rj, n - Lj), [n - Lj, n)
          let Rj : ℕ := if h1 : 0 < j.1 then rightLen X ⟨j.1 - 1, by omega⟩ else 0
          let Lj : ℕ := if h2 : j.1 + 1 < m then leftLen X ⟨j.1, by omega⟩ else 0
          have hRj_le : Rj ≤ r := by
            dsimp [Rj]; split_ifs
            · dsimp [rightLen]; split_ifs; exact (truncInitialRun_le r _).trans (min_le_left _ _); exact Nat.zero_le _
            · exact Nat.zero_le _
          have hLj_le : Lj ≤ r := by
            dsimp [Lj]; split_ifs
            · dsimp [leftLen]; split_ifs; exact (truncTerminalRun_le r _).trans (min_le_left _ _); exact Nat.zero_le _
            · exact Nat.zero_le _
          have hRL : Rj + Lj ≤ n := by omega
          have hL_card : (obsL (X, D) j).1 = (Finset.univ.filter (fun i : Fin n => D j i = true)).card := by
            simp [obsL, obsYblocks, applyMaskOut, length_applyMask]
          rw [hL_card]
          have hS_part :
              (Finset.univ.filter (fun i : Fin n => D j i = true)).card =
              (Finset.univ.filter (fun i : Fin n => Rj ≤ i.1 ∧ i.1 < n - Lj ∧ D j i = true)).card +
              (Finset.univ.filter (fun i : Fin n => i.1 < Rj ∧ D j i = true)).card +
              (Finset.univ.filter (fun i : Fin n => n - Lj ≤ i.1 ∧ D j i = true)).card := by
            have hu1 : Finset.univ.filter (fun i : Fin n => D j i = true) =
                (Finset.univ.filter (fun i : Fin n => Rj ≤ i.1 ∧ i.1 < n - Lj ∧ D j i = true) ∪
                 Finset.univ.filter (fun i : Fin n => i.1 < Rj ∧ D j i = true)) ∪
                Finset.univ.filter (fun i : Fin n => n - Lj ≤ i.1 ∧ D j i = true) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              constructor
              · intro h
                by_cases h1 : i.1 < Rj
                · exact Or.inl (Or.inr ⟨h1, h⟩)
                · by_cases h2 : n - Lj ≤ i.1
                  · exact Or.inr ⟨h2, h⟩
                  · exact Or.inl (Or.inl ⟨by omega, by omega, h⟩)
              · rintro ((⟨_, _, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
            have hd1 : Disjoint
                (Finset.univ.filter (fun i : Fin n => Rj ≤ i.1 ∧ i.1 < n - Lj ∧ D j i = true))
                (Finset.univ.filter (fun i : Fin n => i.1 < Rj ∧ D j i = true)) := by
              rw [Finset.disjoint_left]; intro i h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
            have hd2 : Disjoint
                (Finset.univ.filter (fun i : Fin n => Rj ≤ i.1 ∧ i.1 < n - Lj ∧ D j i = true) ∪
                 Finset.univ.filter (fun i : Fin n => i.1 < Rj ∧ D j i = true))
                (Finset.univ.filter (fun i : Fin n => n - Lj ≤ i.1 ∧ D j i = true)) := by
              rw [Finset.disjoint_left]; intro i h1 h2
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              rcases h1 with h1 | h1 <;> omega
            rw [hu1, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
          rw [hS_part]
          have hmid : (Finset.univ.filter (fun i : Fin n => Rj ≤ i.1 ∧ i.1 < n - Lj ∧ D j i = true)).card =
              outCnt (obsDout (X, D)) j := by
            congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, obsDout, inUnion, Rj, Lj]
            by_cases h1 : 0 < j.1 <;> by_cases h2 : j.1 + 1 < m <;>
              simp only [h1, h2, ↓reduceDIte, Bool.or_false, Bool.false_or] <;>
              cases hDi : D j i <;> simp [hDi] <;> omega
          have hleft : (Finset.univ.filter (fun i : Fin n => i.1 < Rj ∧ D j i = true)).card =
              if h1 : 0 < j.1 then (obsK (X, D) ⟨j.1 - 1, by omega⟩).1 - (obsU (X, D) ⟨j.1 - 1, by omega⟩).1 else 0 := by
            by_cases h1 : 0 < j.1
            · rw [dif_pos h1]
              have hK_sub : (obsK (X, D) ⟨j.1 - 1, by omega⟩).1 - (obsU (X, D) ⟨j.1 - 1, by omega⟩).1 =
                  (obsV (X, D) ⟨j.1 - 1, by omega⟩).1 := by dsimp [obsK]; omega
              rw [hK_sub]
              have hj_eq : (⟨(j.1 - 1) + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
              simp [Rj, h1, obsV, hj_eq]
            · rw [dif_neg h1]; simp [Rj, h1]
          have hright : (Finset.univ.filter (fun i : Fin n => n - Lj ≤ i.1 ∧ D j i = true)).card =
              if h2 : j.1 + 1 < m then (obsU (X, D) ⟨j.1, by omega⟩).1 else 0 := by
            by_cases h2 : j.1 + 1 < m
            · rw [dif_pos h2]; simp [Lj, h2, obsU]
            · rw [dif_neg h2]; simp only [Lj, h2, ↓reduceDIte, Nat.sub_zero]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; intro hc; exact absurd hc.1 (not_le.mpr i.2)
          rw [hmid, hleft, hright]
        -- Therefore (L, (X, G)) and (U, (X, G)) are related by a bijection on the support!
        -- Express H(L, X, G) = H(U, X, G) via injective map on (L, X, G) ↔ (U, X, G)
        have hUL_inj : ∀ xd₁ xd₂ : (Fin m → Word n) × (Fin m → Fin n → Bool),
            (obsL xd₁, (xd₁.1, obsG xd₁)) = (obsL xd₂, (xd₂.1, obsG xd₂)) ↔
            (obsU xd₁, (xd₁.1, obsG xd₁)) = (obsU xd₂, (xd₂.1, obsG xd₂)) := by
          intro xd₁ xd₂
          constructor
          · intro h
            have hL : obsL xd₁ = obsL xd₂ := (Prod.mk.inj h).1
            have hXG : (xd₁.1, obsG xd₁) = (xd₂.1, obsG xd₂) := (Prod.mk.inj h).2
            have hDout : obsDout xd₁ = obsDout xd₂ := (Prod.mk.inj (Prod.mk.inj hXG).2).1
            have hK : obsK xd₁ = obsK xd₂ := (Prod.mk.inj (Prod.mk.inj hXG).2).2
            refine Prod.ext (funext fun c => Fin.ext ?_) hXG
            -- Induct on c.1 : ℕ using hL_from_U!
            suffices hind : ∀ k : ℕ, (hk : k < m - 1) → (obsU xd₁ ⟨k, hk⟩).1 = (obsU xd₂ ⟨k, hk⟩).1 by
              exact hind c.1 c.2
            intro k
            induction k with
            | zero =>
              intro hk
              have h1 := hL_from_U xd₁ ⟨0, by omega⟩
              have h2 := hL_from_U xd₂ ⟨0, by omega⟩
              have hL0 : (obsL xd₁ ⟨0, by omega⟩).1 = (obsL xd₂ ⟨0, by omega⟩).1 := congr_arg Fin.val (congr_fun hL ⟨0, by omega⟩)
              simp only [lt_self_iff_false, ↓reduceDIte, show 0 + 1 < m by omega, add_zero] at h1 h2
              rw [hDout] at h1; omega
            | succ k' ih =>
              intro hk
              have h1 := hL_from_U xd₁ ⟨k' + 1, by omega⟩
              have h2 := hL_from_U xd₂ ⟨k' + 1, by omega⟩
              have hL' : (obsL xd₁ ⟨k' + 1, by omega⟩).1 = (obsL xd₂ ⟨k' + 1, by omega⟩).1 :=
                congr_arg Fin.val (congr_fun hL ⟨k' + 1, by omega⟩)
              have hprev := ih (by omega)
              have hKprev : (obsK xd₁ ⟨k', by omega⟩).1 = (obsK xd₂ ⟨k', by omega⟩).1 :=
                congr_arg Fin.val (congr_fun hK ⟨k', by omega⟩)
              simp only [show 0 < k' + 1 by omega, show (k' + 1) + 1 < m by omega, ↓reduceDIte, Nat.add_sub_cancel] at h1 h2
              rw [hDout, hKprev, hprev] at h1; omega
          · intro h
            have hU : obsU xd₁ = obsU xd₂ := (Prod.mk.inj h).1
            have hXG : (xd₁.1, obsG xd₁) = (xd₂.1, obsG xd₂) := (Prod.mk.inj h).2
            have hDout : obsDout xd₁ = obsDout xd₂ := (Prod.mk.inj (Prod.mk.inj hXG).2).1
            have hK : obsK xd₁ = obsK xd₂ := (Prod.mk.inj (Prod.mk.inj hXG).2).2
            refine Prod.ext (funext fun j => Fin.ext ?_) hXG
            rw [hL_from_U xd₁ j, hL_from_U xd₂ j, hDout, hK, hU]
        -- Since both have the same snd marginal (X, G) and their joint distributions have identical entropy (by hUL_inj),
        -- their conditional entropies are equal!
        unfold condEntropy
        have hsnd_eq : (QXD.map (fun xd => (obsL xd, (xd.1, obsG xd)))).snd =
            (QXD.map (fun xd => (obsU xd, (xd.1, obsG xd)))).snd := by
          apply probDist_ext; intro xg
          simp only [ProbDist.snd, ProbDist.map]
          rw [Finset.sum_comm]
          trans (∑ xd, if (xd.1, obsG xd) = xg then QXD.pmf xd else 0)
          · refine Finset.sum_congr rfl fun xd _ => ?_
            rw [Finset.sum_eq_single (obsL xd)]
            · simp
            · intro l _ hl; simp [Prod.mk.injEq, Ne.symm hl]
            · intro h; exact absurd (Finset.mem_univ _) h
          · symm; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun xd _ => ?_
            rw [Finset.sum_eq_single (obsU xd)]
            · simp
            · intro u _ hu; simp [Prod.mk.injEq, Ne.symm hu]
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsnd_eq]
        congr 1
        -- Prove shannonEntropy (QXD.map f₁) = shannonEntropy (QXD.map f₂) whenever ∀ x y, f₁ x = f₁ y ↔ f₂ x = f₂ y!
        let f₁ := fun xd : (Fin m → Word n) × (Fin m → Fin n → Bool) => (obsL xd, (xd.1, obsG xd))
        let f₂ := fun xd : (Fin m → Word n) × (Fin m → Fin n → Bool) => (obsU xd, (xd.1, obsG xd))
        -- Define map φ : range f₁ → range f₂ sending f₁ xd ↦ f₂ xd (and default outside range)
        let φ : _ → _ := fun a =>
          if h : ∃ xd, f₁ xd = a then f₂ (Classical.choose h) else (fun _ => 0, (fun _ _ => false, (fun _ _ => false, fun _ => 0)))
        let ψ : _ → _ := fun b =>
          if h : ∃ xd, f₂ xd = b then f₁ (Classical.choose h) else (fun _ => 0, (fun _ _ => false, (fun _ _ => false, fun _ => 0)))
        have hφ : ∀ xd, φ (f₁ xd) = f₂ xd := fun xd => by
          have hex : ∃ xd', f₁ xd' = f₁ xd := ⟨xd, rfl⟩
          dsimp only [φ]; rw [dif_pos hex]
          exact (hUL_inj (Classical.choose hex) xd).mp (Classical.choose_spec hex)
        have hψ : ∀ xd, ψ (f₂ xd) = f₁ xd := fun xd => by
          have hex : ∃ xd', f₂ xd' = f₂ xd := ⟨xd, rfl⟩
          dsimp only [ψ]; rw [dif_pos hex]
          exact (hUL_inj (Classical.choose hex) xd).mpr (Classical.choose_spec hex)
        have hm1 : QXD.map f₂ = (QXD.map f₁).map φ := by
          rw [probDist_map_comp]; congr 1; funext xd; exact (hφ xd).symm
        have hm2 : QXD.map f₁ = (QXD.map f₂).map ψ := by
          rw [probDist_map_comp]; congr 1; funext xd; exact (hψ xd).symm
        apply le_antisymm
        · rw [hm2]; exact shannonEntropy_map_le _ ψ
        · rw [hm1]; exact shannonEntropy_map_le _ φ
      -- Step 4c: Conditional on (X, G), U_0, ..., U_{m-2} are independent with U_c ~ Hyp(a_c + b_c, a_c, K_c)!
      -- Hence H(U | X, G) = ∑_{c : Fin (m - 1)} H(U_c | X, G) = (m - 1) * η_r(P, 1 - p)!
      have hH_U_eq : condEntropy (QXD.map (fun xd => (obsU xd, (xd.1, obsG xd)))) =
          ((m - 1 : ℕ) : ℝ) * eta_r (by omega) P p r := by
        -- For fixed X, let P_D := iidDist (maskDist p) m.
        -- Under P_D, the coordinates of D are independent Bern(p); since the unions are pairwise disjoint
        -- and disjoint from the outside set, the pairs (U_c, V_c) are independent across c and independent of Dout,
        -- with U_c ~ Bin(leftLen X c, p) and V_c ~ Bin(rightLen X c, p) independent!
        -- For each X, define the conditional law of (U, K) given (X, Dout) as the product over c of
        -- (U_c, U_c + V_c) where U_c ~ Bin(leftLen X c, p), V_c ~ Bin(rightLen X c, p).
        let cutDist (X : Fin m → Word n) (c : Fin (m - 1)) (k : Fin (2 * r + 1)) : ProbDist (Fin (r + 1)) :=
          if h : k.1 ≤ leftLen X c + rightLen X c then
            (hypDist (leftLen X c) (rightLen X c) k.1 h).map (fun u => ⟨u.1, by
              have hu := u.2
              have hl : leftLen X c ≤ r := by
                dsimp [leftLen]; split_ifs
                · exact (truncTerminalRun_le r _).trans (min_le_left _ _)
                · exact Nat.zero_le _
              omega⟩)
          else pointDist 0
        -- Product distribution over c : Fin (m - 1)
        let condU (xg : (Fin m → Word n) × ((Fin m → Fin n → Bool) × (Fin (m - 1) → Fin (2 * r + 1)))) :
            ProbDist (Fin (m - 1) → Fin (r + 1)) :=
          { pmf := fun u => ∏ c : Fin (m - 1), (cutDist xg.1 c (xg.2.2 c)).pmf (u c)
            nonneg := fun u => Finset.prod_nonneg fun c _ => (cutDist _ _ _).nonneg _
            sum_one := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun c _ => (cutDist _ _ _).sum_one }
        -- Factor joint pmf of (U, (X, Dout, K)) as snd.pmf (X, Dout, K) * (condU (X, Dout, K)).pmf U!
        have hfac_U : ∀ (u : Fin (m - 1) → Fin (r + 1))
            (xg : (Fin m → Word n) × ((Fin m → Fin n → Bool) × (Fin (m - 1) → Fin (2 * r + 1)))),
            (QXD.map (fun xd => (obsU xd, (xd.1, obsG xd)))).pmf (u, xg) =
            (QXD.map (fun xd => (obsU xd, (xd.1, obsG xd)))).snd.pmf xg * (condU xg).pmf u := by
          intro u ⟨X, Dout, K⟩
          -- For fixed X, partition Fin m × Fin n into:
          --   outside = {(j, i) | !inUnion X j i},
          --   L_c = {(c, i) | n - leftLen X c ≤ i}  (size leftLen X c),
          --   R_c = {(c+1, i) | i < rightLen X c}   (size rightLen X c).
          -- These sets are pairwise disjoint!
          -- So ∑_{D : obsDout = Dout, obsU = u, obsK = K} P_D(D)
          -- = P_out(Dout) * ∏_c [C(a_c, u_c) p^{u_c} (1-p)^{a_c - u_c} * C(b_c, K_c - u_c) p^{K_c - u_c} (1-p)^{b_c - (K_c - u_c)}]
          -- = (P_out(Dout) * ∏_c [C(a_c + b_c, K_c) p^{K_c} (1-p)^{a_c+b_c-K_c}]) * ∏_c (cutDist X c (K c)).pmf (u c)!
          -- Prove this cleanly by computing the unnormalized sum over D directly!
          have hjoint_eq : ∀ u' : Fin (m - 1) → Fin (r + 1),
              (QXD.map (fun xd => (obsU xd, (xd.1, obsG xd)))).pmf (u', (X, (Dout, K))) =
              (InfoTheory.Bridge.iidDist P m).pmf X *
                (if ∀ j i, inUnion X j i = true → Dout j i = false then
                  ∏ j : Fin m, ∏ i ∈ Finset.univ.filter (fun i : Fin n => inUnion X j i = false),
                    (if Dout j i then p else 1 - p)
                else 0) *
                (∏ c : Fin (m - 1), (binomDist (leftLen X c + rightLen X c) p hp0.le hp1.le).pmf
                  ⟨min (K c).1 (leftLen X c + rightLen X c), Nat.lt_succ_of_le (min_le_right _ _)⟩ *
                  (if (K c).1 ≤ leftLen X c + rightLen X c then 1 else 0)) *
                (condU (X, (Dout, K))).pmf u' := by
            intro u'
            simp only [ProbDist.map, QXD, prodDist, obsG]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single X]
            · simp only [Prod.mk.injEq, true_and, ← Finset.mul_sum]
              rw [mul_assoc, mul_assoc]
              congr 1
              -- Now purely a statement about iidDist (maskDist p) m on D : Fin m → Fin n → Bool!
              by_cases hDout_valid : ∀ j i, inUnion X j i = true → Dout j i = false
              · rw [if_pos hDout_valid]
                -- Factor maskWeight over disjoint coordinate sets: outside, L_c, R_c!
                have hweight_factor : ∀ D : Fin m → Fin n → Bool,
                    (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf D =
                    (∏ j : Fin m, ∏ i ∈ Finset.univ.filter (fun i : Fin n => inUnion X j i = false),
                      if D j i then p else 1 - p) *
                    (∏ c : Fin (m - 1),
                      (∏ i ∈ Finset.univ.filter (fun i : Fin n => n - leftLen X c ≤ i.1), if D ⟨c.1, by omega⟩ i then p else 1 - p) *
                      (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < rightLen X c), if D ⟨c.1 + 1, by omega⟩ i then p else 1 - p)) := fun D => by
                  dsimp only [InfoTheory.Bridge.iidDist, maskDist, maskWeight]
                  -- In each block j, Fin n partitions into outside, [0, R_j), [n - L_j, n)
                  have hblk : ∀ j : Fin m,
                      (∏ i : Fin n, if D j i then p else 1 - p) =
                      (∏ i ∈ Finset.univ.filter (fun i : Fin n => inUnion X j i = false), if D j i then p else 1 - p) *
                      (if h1 : 0 < j.1 then ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < rightLen X ⟨j.1 - 1, by omega⟩), if D j i then p else 1 - p else 1) *
                      (if h2 : j.1 + 1 < m then ∏ i ∈ Finset.univ.filter (fun i : Fin n => n - leftLen X ⟨j.1, by omega⟩ ≤ i.1), if D j i then p else 1 - p else 1) := fun j => by
                    let Rj := if h1 : 0 < j.1 then rightLen X ⟨j.1 - 1, by omega⟩ else 0
                    let Lj := if h2 : j.1 + 1 < m then leftLen X ⟨j.1, by omega⟩ else 0
                    have hRL : Rj + Lj ≤ n := by
                      have h1 : Rj ≤ r := by dsimp [Rj]; split_ifs; dsimp [rightLen]; split_ifs; exact (truncInitialRun_le r _).trans (min_le_left _ _); exact Nat.zero_le _; exact Nat.zero_le _
                      have h2 : Lj ≤ r := by dsimp [Lj]; split_ifs; dsimp [leftLen]; split_ifs; exact (truncTerminalRun_le r _).trans (min_le_left _ _); exact Nat.zero_le _; exact Nat.zero_le _
                      omega
                    have hu : (Finset.univ : Finset (Fin n)) =
                        (Finset.univ.filter (fun i : Fin n => inUnion X j i = false) ∪
                         Finset.univ.filter (fun i : Fin n => i.1 < Rj)) ∪
                        Finset.univ.filter (fun i : Fin n => n - Lj ≤ i.1) := by
                      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, inUnion, Rj, Lj]
                      by_cases h1 : 0 < j.1 <;> by_cases h2 : j.1 + 1 < m <;> simp [h1, h2] <;> omega
                    have hd1 : Disjoint (Finset.univ.filter (fun i : Fin n => inUnion X j i = false))
                        (Finset.univ.filter (fun i : Fin n => i.1 < Rj)) := by
                      rw [Finset.disjoint_left]; intro i ha hb
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, inUnion, Rj] at ha hb
                      by_cases h1 : 0 < j.1 <;> by_cases h2 : j.1 + 1 < m <;> simp [h1, h2] at ha hb <;> omega
                    have hd2 : Disjoint (Finset.univ.filter (fun i : Fin n => inUnion X j i = false) ∪
                        Finset.univ.filter (fun i : Fin n => i.1 < Rj))
                        (Finset.univ.filter (fun i : Fin n => n - Lj ≤ i.1)) := by
                      rw [Finset.disjoint_left]; intro i ha hb
                      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, inUnion, Rj, Lj] at ha hb
                      rcases ha with ha | ha
                      · by_cases h1 : 0 < j.1 <;> by_cases h2 : j.1 + 1 < m <;> simp [h1, h2] at ha hb <;> omega
                      · omega
                    conv_lhs => rw [hu, Finset.prod_union hd2, Finset.prod_union hd1]
                    congr 1
                    · congr 1
                      by_cases h1 : 0 < j.1
                      · simp [Rj, h1]
                      · simp only [Rj, h1, ↓reduceDIte, Nat.not_lt_zero, Finset.filter_false, Finset.prod_empty]
                    · by_cases h2 : j.1 + 1 < m
                      · simp [Lj, h2]
                      · simp only [Lj, h2, ↓reduceDIte, Nat.sub_zero]
                        have hemp : Finset.univ.filter (fun i : Fin n => n ≤ i.1) = ∅ := by
                          rw [Finset.filter_eq_empty_iff]; intro i _; exact not_le.mpr i.2
                        rw [hemp, Finset.prod_empty]
                  simp_rw [hblk, Finset.prod_mul_distrib]
                  rw [mul_assoc]; congr 1
                  -- Shift product of R_j (for j > 0) and L_j (for j + 1 < m) to Fin (m - 1)
                  have hprod_R : (∏ j : Fin m, if h1 : 0 < j.1 then
                        ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < rightLen X ⟨j.1 - 1, by omega⟩), if D j i then p else 1 - p
                      else 1) =
                      ∏ c : Fin (m - 1), ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < rightLen X c), if D ⟨c.1 + 1, by omega⟩ i then p else 1 - p := by
                    cases m with
                    | zero => omega
                    | succ m' =>
                      rw [Fin.prod_univ_succ]
                      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, one_mul, Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel]
                      rfl
                  have hprod_L : (∏ j : Fin m, if h2 : j.1 + 1 < m then
                        ∏ i ∈ Finset.univ.filter (fun i : Fin n => n - leftLen X ⟨j.1, by omega⟩ ≤ i.1), if D j i then p else 1 - p
                      else 1) =
                      ∏ c : Fin (m - 1), ∏ i ∈ Finset.univ.filter (fun i : Fin n => n - leftLen X c ≤ i.1), if D ⟨c.1, by omega⟩ i then p else 1 - p := by
                    cases m with
                    | zero => omega
                    | succ m' =>
                      rw [Fin.prod_univ_castSucc]
                      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_one, Fin.val_castSucc, Nat.add_lt_add_iff_right, Fin.is_lt]
                      rfl
                  rw [hprod_R, hprod_L, mul_comm, ← Finset.prod_mul_distrib]
                -- Now sum over D: fixing obsDout = Dout fixes all outside coordinates of D,
                -- while inside each cut c, the bits on L_c (size a_c) and R_c (size b_c) are free!
                -- Bijection between {D | obsDout (X, D) = Dout} and ∏ c, (Fin (leftLen X c) → Bool) × (Fin (rightLen X c) → Bool)!
                let S_out := Finset.univ.filter (fun D : Fin m → Fin n → Bool => obsDout (X, D) = Dout)
                have hsum_filt' : (∑ D : Fin m → Fin n → Bool,
                      if obsU (X, D) = u' ∧ obsDout (X, D) = Dout ∧ obsK (X, D) = K then
                        (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf D else 0) =
                    ∑ D ∈ S_out, if obsU (X, D) = u' ∧ obsK (X, D) = K then
                      (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf D else 0 := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun D _ => by
                    by_cases h1 : obsDout (X, D) = Dout <;> by_cases h2 : obsU (X, D) = u' ∧ obsK (X, D) = K
                    · rw [if_pos ⟨h2.1, h1, h2.2⟩, if_pos h1, if_pos h2]
                    · rw [if_neg (fun h => h2 ⟨h.1, h.2.2⟩), if_pos h1, if_neg h2]
                    · rw [if_neg (fun h => h1 h.2.1), if_neg h1]
                    · rw [if_neg (fun h => h1 h.2.1), if_neg h1]
                have hfactorP : (∑ D : Fin m → Fin n → Bool,
                      if obsU (X, D) = u' ∧ obsDout (X, D) = Dout ∧ obsK (X, D) = K then
                        (InfoTheory.Bridge.iidDist P m).pmf X * (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf D else 0) =
                    (InfoTheory.Bridge.iidDist P m).pmf X * ∑ D : Fin m → Fin n → Bool,
                      if obsU (X, D) = u' ∧ obsDout (X, D) = Dout ∧ obsK (X, D) = K then
                        (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf D else 0 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun D _ => by split_ifs <;> ring
                rw [hfactorP, hsum_filt']
                congr 1
                -- Equivalence eCut : {D // D ∈ S_out} ≃ ∀ c : Fin (m - 1), (Fin (leftLen X c) → Bool) × (Fin (rightLen X c) → Bool)
                let eCut : { D : Fin m → Fin n → Bool // obsDout (X, D) = Dout } ≃
                    (∀ c : Fin (m - 1), (Fin (leftLen X c) → Bool) × (Fin (rightLen X c) → Bool)) :=
                  { toFun := fun ⟨D, _⟩ c =>
                      (fun i => D ⟨c.1, by omega⟩ ⟨n - leftLen X c + i.1, by
                        have : leftLen X c ≤ n := by dsimp [leftLen]; split_ifs; exact (truncTerminalRun_le r _).trans (min_le_right _ _); exact Nat.zero_le _
                        omega⟩,
                       fun i => D ⟨c.1 + 1, by omega⟩ ⟨i.1, by
                        have : rightLen X c ≤ n := by dsimp [rightLen]; split_ifs; exact (truncInitialRun_le r _).trans (min_le_right _ _); exact Nat.zero_le _
                        omega⟩)
                    invFun := fun f =>
                      ⟨fun j i =>
                        if h1 : 0 < j.1 ∧ i.1 < (if h' : 0 < j.1 then rightLen X ⟨j.1 - 1, by omega⟩ else 0) then
                          (f ⟨j.1 - 1, by omega⟩).2 ⟨i.1, by simpa [h1.1] using h1.2⟩
                        else if h2 : j.1 + 1 < m ∧ n - (if h' : j.1 + 1 < m then leftLen X ⟨j.1, by omega⟩ else 0) ≤ i.1 then
                          (f ⟨j.1, by omega⟩).1 ⟨i.1 - (n - leftLen X ⟨j.1, by omega⟩), by
                            have hle : leftLen X ⟨j.1, by omega⟩ ≤ n := by
                              dsimp [leftLen]; split_ifs; exact (truncTerminalRun_le r _).trans (min_le_right _ _); exact Nat.zero_le _
                            have hge : n - leftLen X ⟨j.1, by omega⟩ ≤ i.1 := by simpa [h2.1] using h2.2
                            omega⟩
                        else Dout j i,
                       by
                        funext j i; dsimp only [obsDout]
                        by_cases hu : inUnion X j i = true
                        · rw [if_pos hu, hDout_valid j i hu]
                        · rw [if_neg hu]
                          have hnot1 : ¬(0 < j.1 ∧ i.1 < (if h' : 0 < j.1 then rightLen X ⟨j.1 - 1, by omega⟩ else 0)) := by
                            rintro ⟨h1, h2⟩; apply hu; simp [inUnion, h1] at *; left; simpa [h1] using h2
                          have hnot2 : ¬(j.1 + 1 < m ∧ n - (if h' : j.1 + 1 < m then leftLen X ⟨j.1, by omega⟩ else 0) ≤ i.1) := by
                            rintro ⟨h1, h2⟩; apply hu; simp [inUnion, h1] at *; right; simpa [h1] using h2
                          rw [dif_neg hnot1, dif_neg hnot2]⟩
                    left_inv := fun ⟨D, hD⟩ => by
                      apply Subtype.ext; funext j i; dsimp only
                      by_cases h1 : 0 < j.1 ∧ i.1 < (if h' : 0 < j.1 then rightLen X ⟨j.1 - 1, by omega⟩ else 0)
                      · rw [dif_pos h1]; dsimp
                        have hj : (⟨(j.1 - 1) + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
                        simp [hj]
                      · rw [dif_neg h1]
                        by_cases h2 : j.1 + 1 < m ∧ n - (if h' : j.1 + 1 < m then leftLen X ⟨j.1, by omega⟩ else 0) ≤ i.1
                        · rw [dif_pos h2]; dsimp
                          have hge : n - leftLen X ⟨j.1, by omega⟩ ≤ i.1 := by simpa [h2.1] using h2.2
                          congr 1; exact Fin.ext (by dsimp; omega)
                        · rw [dif_neg h2]
                          have hnotu : inUnion X j i = false := by
                            by_contra hu
                            have hut : inUnion X j i = true := Bool.eq_true_of_not_eq_false hu
                            simp only [inUnion, Bool.or_eq_true] at hut
                            rcases hut with ht | ht
                            · split_ifs at ht with hj1
                              exact h1 ⟨hj1, by simpa [hj1] using ht⟩
                            · split_ifs at ht with hj2
                              exact h2 ⟨hj2, by simpa [hj2] using ht⟩
                          have := congr_fun (congr_fun hD j) i
                          simpa [obsDout, hnotu] using this.symm
                    right_inv := fun f => by
                      funext c; ext i
                      · dsimp
                        have hnot1 : ¬(0 < c.1 ∧ n - leftLen X c + i.1 < (if h' : 0 < c.1 then rightLen X ⟨c.1 - 1, by omega⟩ else 0)) := by
                          rintro ⟨hc1, hlt⟩
                          have hle1 : rightLen X ⟨c.1 - 1, by omega⟩ ≤ r := by
                            dsimp [rightLen]; split_ifs; exact (truncInitialRun_le r _).trans (min_le_left _ _); exact Nat.zero_le _
                          have hle2 : leftLen X c ≤ r := by
                            dsimp [leftLen]; split_ifs; exact (truncTerminalRun_le r _).trans (min_le_left _ _); exact Nat.zero_le _
                          simp only [hc1, ↓reduceDIte] at hlt; omega
                        have h2 : c.1 + 1 < m ∧ (n - if c.1 + 1 < m then leftLen X c else 0) ≤ n - leftLen X c + i.1 := by
                          refine ⟨by omega, ?_⟩; simp [show c.1 + 1 < m by omega]
                        rw [dif_neg hnot1, dif_pos h2]
                        have hsub : n - leftLen X c + i.1 - (n - leftLen X c) = i.1 := by omega
                        have hidx : (⟨n - leftLen X c + i.1 - (n - leftLen X c), by omega⟩ : Fin (leftLen X c)) = i := Fin.ext hsub
                        exact congr_arg (f c).1 hidx
                      · dsimp only
                        have hle_r : rightLen X c ≤ n := by
                          dsimp [rightLen]; split_ifs
                          · exact (truncInitialRun_le r _).trans (min_le_right _ _)
                          · exact Nat.zero_le _
                        have h1 : 0 < (⟨c.1 + 1, by omega⟩ : Fin m).1 ∧
                            (⟨i.1, by omega⟩ : Fin n).1 <
                            (if h' : 0 < (⟨c.1 + 1, by omega⟩ : Fin m).1 then rightLen X ⟨(⟨c.1 + 1, by omega⟩ : Fin m).1 - 1, by omega⟩ else 0) :=
                          ⟨by dsimp; omega, by simpa [show 0 < c.1 + 1 by omega] using i.2⟩
                        rw [dif_pos h1]; rfl }
                -- Rewrite sum over S_out as sum over ∀ c, (Fin a_c → Bool) × (Fin b_c → Bool) via eCut!
                rw [← Finset.sum_coe_sort S_out]
                have hsum_sub : (∑ D : { D // D ∈ S_out },
                      if obsU (X, D.1) = u' ∧ obsK (X, D.1) = K then (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf D.1 else 0) =
                    ∑ D : { D // obsDout (X, D) = Dout },
                      if obsU (X, D.1) = u' ∧ obsK (X, D.1) = K then (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf D.1 else 0 := by
                  refine Finset.sum_bij (fun D _ => ⟨D.1, (Finset.mem_filter.mp D.2).2⟩) (fun _ _ => Finset.mem_univ _)
                    (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
                    (fun D _ => ⟨⟨D.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.2⟩⟩, Finset.mem_univ _, rfl⟩)
                    (fun _ _ => rfl)
                rw [hsum_sub, ← Equiv.sum_comp eCut.symm]
                -- Factor out the outside product (constant on S_out!) and apply Fintype.prod_sum!
                have hterm_f : ∀ f : ∀ c : Fin (m - 1), (Fin (leftLen X c) → Bool) × (Fin (rightLen X c) → Bool),
                    (if obsU (X, (eCut.symm f).1) = u' ∧ obsK (X, (eCut.symm f).1) = K then
                      (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf (eCut.symm f).1 else 0) =
                    (∏ j : Fin m, ∏ i ∈ Finset.univ.filter (fun i : Fin n => inUnion X j i = false),
                      if Dout j i then p else 1 - p) *
                    ∏ c : Fin (m - 1),
                      if (Finset.univ.filter (fun i : Fin (leftLen X c) => (f c).1 i = true)).card = (u' c).1 ∧
                         (Finset.univ.filter (fun i : Fin (leftLen X c) => (f c).1 i = true)).card +
                         (Finset.univ.filter (fun i : Fin (rightLen X c) => (f c).2 i = true)).card = (K c).1 then
                        maskWeight p (f c).1 * maskWeight p (f c).2
                      else 0 := fun f => by
                  set D := (eCut.symm f).1
                  have hDout_eq : obsDout (X, D) = Dout := (eCut.symm f).2
                  have he : eCut (eCut.symm f) = f := eCut.apply_symm_apply f
                  have hU_c : ∀ c : Fin (m - 1), (obsU (X, D) c).1 =
                      (Finset.univ.filter (fun i : Fin (leftLen X c) => (f c).1 i = true)).card := fun c => by
                    dsimp only [obsU]
                    have hfc := congr_arg Prod.fst (congr_fun he c)
                    have hle : leftLen X c ≤ n := by dsimp [leftLen]; split_ifs; exact (truncTerminalRun_le r _).trans (min_le_right _ _); exact Nat.zero_le _
                    refine Finset.card_bij (fun (i : Fin n) hi =>
                      (⟨i.1 - (n - leftLen X c), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩ : Fin (leftLen X c)))
                      (fun i hi => by
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                        have hval : D ⟨c.1, by omega⟩ ⟨n - leftLen X c + (i.1 - (n - leftLen X c)), by omega⟩ =
                            (f c).1 ⟨i.1 - (n - leftLen X c), by omega⟩ := congr_fun hfc ⟨i.1 - (n - leftLen X c), by omega⟩
                        rw [← hval]
                        have heq : (⟨n - leftLen X c + (i.1 - (n - leftLen X c)), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
                        rw [heq]; exact hi.2)
                      (fun a ha b hb h => by
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                        have hv := congr_arg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
                      (fun k hk => by
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                        refine ⟨⟨n - leftLen X c + k.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                        refine ⟨by omega, ?_⟩
                        have hval : D ⟨c.1, by omega⟩ ⟨n - leftLen X c + k.1, by omega⟩ = (f c).1 k := congr_fun hfc k
                        rw [hval]; exact hk)
                  have hV_c : ∀ c : Fin (m - 1), (obsV (X, D) c).1 =
                      (Finset.univ.filter (fun i : Fin (rightLen X c) => (f c).2 i = true)).card := fun c => by
                    dsimp only [obsV]
                    have hfc := congr_arg Prod.snd (congr_fun he c)
                    have hle : rightLen X c ≤ n := by dsimp [rightLen]; split_ifs; exact (truncInitialRun_le r _).trans (min_le_right _ _); exact Nat.zero_le _
                    refine Finset.card_bij (fun (i : Fin n) hi =>
                      (⟨i.1, (Finset.mem_filter.mp hi).2.1⟩ : Fin (rightLen X c)))
                      (fun i hi => by
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                        have hval : D ⟨c.1 + 1, by omega⟩ ⟨i.1, by omega⟩ = (f c).2 ⟨i.1, hi.1⟩ := congr_fun hfc ⟨i.1, hi.1⟩
                        rw [← hval]; exact hi.2)
                      (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
                      (fun k hk => by
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                        refine ⟨⟨k.1, by omega⟩, ?_, Fin.ext rfl⟩
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                        refine ⟨k.2, ?_⟩
                        have hval : D ⟨c.1 + 1, by omega⟩ ⟨k.1, by omega⟩ = (f c).2 k := congr_fun hfc k
                        rw [hval]; exact hk)
                  have hcond_iff : (obsU (X, D) = u' ∧ obsK (X, D) = K) ↔
                      ∀ c : Fin (m - 1),
                        (Finset.univ.filter (fun i : Fin (leftLen X c) => (f c).1 i = true)).card = (u' c).1 ∧
                        (Finset.univ.filter (fun i : Fin (leftLen X c) => (f c).1 i = true)).card +
                        (Finset.univ.filter (fun i : Fin (rightLen X c) => (f c).2 i = true)).card = (K c).1 := by
                    constructor
                    · rintro ⟨hU, hK⟩ c
                      have h1 := congr_arg Fin.val (congr_fun hU c)
                      have h2 := congr_arg Fin.val (congr_fun hK c)
                      dsimp [obsK] at h2
                      rw [hU_c c] at h1 h2; rw [hV_c c] at h2; exact ⟨h1, h2⟩
                    · intro h
                      refine ⟨funext fun c => Fin.ext (by rw [hU_c c]; exact (h c).1),
                              funext fun c => Fin.ext (by dsimp [obsK]; rw [hU_c c, hV_c c]; exact (h c).2)⟩
                  by_cases hc : obsU (X, D) = u' ∧ obsK (X, D) = K
                  · rw [if_pos hc, hweight_factor D]
                    congr 1
                    · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i hi => ?_
                      have hni : inUnion X j i = false := (Finset.mem_filter.mp hi).2
                      have hDi : D j i = Dout j i := by
                        have := congr_fun (congr_fun hDout_eq j) i; simpa [obsDout, hni] using this
                      rw [hDi]
                    · refine Finset.prod_congr rfl fun c _ => ?_
                      rw [if_pos (hcond_iff.mp hc c)]
                      have hfc1 := congr_arg Prod.fst (congr_fun he c)
                      have hfc2 := congr_arg Prod.snd (congr_fun he c)
                      have hle1 : leftLen X c ≤ n := by dsimp [leftLen]; split_ifs; exact (truncTerminalRun_le r _).trans (min_le_right _ _); exact Nat.zero_le _
                      have hle2 : rightLen X c ≤ n := by dsimp [rightLen]; split_ifs; exact (truncInitialRun_le r _).trans (min_le_right _ _); exact Nat.zero_le _
                      congr 1
                      · unfold maskWeight
                        refine Finset.prod_bij (fun (i : Fin n) hi =>
                          (⟨i.1 - (n - leftLen X c), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩ : Fin (leftLen X c)))
                          (fun _ _ => Finset.mem_univ _)
                          (fun a ha b hb h => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; have hv := congr_arg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
                          (fun k _ => ⟨⟨n - leftLen X c + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
                          (fun i hi => by
                            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                            have hval : D ⟨c.1, by omega⟩ ⟨n - leftLen X c + (i.1 - (n - leftLen X c)), by omega⟩ =
                                (f c).1 ⟨i.1 - (n - leftLen X c), by omega⟩ := congr_fun hfc1 ⟨i.1 - (n - leftLen X c), by omega⟩
                            have heq : (⟨n - leftLen X c + (i.1 - (n - leftLen X c)), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
                            have hbi : (f c).1 ⟨i.1 - (n - leftLen X c), by omega⟩ = D ⟨c.1, by omega⟩ i := by
                              rw [← hval, heq]
                            rw [hbi])
                      · unfold maskWeight
                        refine Finset.prod_bij (fun (i : Fin n) hi =>
                          (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (rightLen X c)))
                          (fun _ _ => Finset.mem_univ _)
                          (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
                          (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩)
                          (fun i hi => by
                            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                            have hval : D ⟨c.1 + 1, by omega⟩ ⟨i.1, by omega⟩ = (f c).2 ⟨i.1, hi⟩ := congr_fun hfc2 ⟨i.1, hi⟩
                            have hbi : (f c).2 ⟨i.1, hi⟩ = D ⟨c.1 + 1, by omega⟩ i := by
                              rw [← hval]
                            rw [hbi])
                  · rw [if_neg hc]
                    have hex : ∃ c : Fin (m - 1), ¬((Finset.univ.filter (fun i : Fin (leftLen X c) => (f c).1 i = true)).card = (u' c).1 ∧
                        (Finset.univ.filter (fun i : Fin (leftLen X c) => (f c).1 i = true)).card +
                        (Finset.univ.filter (fun i : Fin (rightLen X c) => (f c).2 i = true)).card = (K c).1) := by
                      by_contra hall; push_neg at hall; exact hc (hcond_iff.mpr hall)
                    obtain ⟨c₀, hc₀⟩ := hex
                    rw [Finset.prod_eq_zero (Finset.mem_univ c₀) (if_neg hc₀), mul_zero]
                simp_rw [hterm_f, ← Finset.mul_sum]
                congr 1
                rw [← Fintype.prod_sum (fun c (ab : (Fin (leftLen X c) → Bool) × (Fin (rightLen X c) → Bool)) =>
                  if (Finset.univ.filter (fun i : Fin (leftLen X c) => ab.1 i = true)).card = (u' c).1 ∧
                     (Finset.univ.filter (fun i : Fin (leftLen X c) => ab.1 i = true)).card +
                     (Finset.univ.filter (fun i : Fin (rightLen X c) => ab.2 i = true)).card = (K c).1 then
                    maskWeight p ab.1 * maskWeight p ab.2
                  else 0), ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun c _ => ?_
                -- Evaluate single-cut sum over (da : Fin a → Bool) × (db : Fin b → Bool)!
                rw [Fintype.sum_prod_type]
                by_cases hKc : (K c).1 ≤ leftLen X c + rightLen X c
                · rw [if_pos hKc, mul_one]
                  have hmin : min (K c).1 (leftLen X c + rightLen X c) = (K c).1 := min_eq_left hKc
                  by_cases hu_le : (u' c).1 ≤ leftLen X c ∧ (u' c).1 ≤ (K c).1 ∧ (K c).1 - (u' c).1 ≤ rightLen X c
                  · -- Nonzero case: product of binomial weights!
                    have hsum_da : ∑ da : Fin (leftLen X c) → Bool, ∑ db : Fin (rightLen X c) → Bool,
                        (if (Finset.univ.filter (fun i => da i = true)).card = (u' c).1 ∧
                            (Finset.univ.filter (fun i => da i = true)).card +
                            (Finset.univ.filter (fun i => db i = true)).card = (K c).1 then
                          maskWeight p da * maskWeight p db else 0) =
                        ((Nat.choose (leftLen X c) (u' c).1 : ℝ) * p ^ (u' c).1 * (1 - p) ^ (leftLen X c - (u' c).1)) *
                        ((Nat.choose (rightLen X c) ((K c).1 - (u' c).1) : ℝ) * p ^ ((K c).1 - (u' c).1) *
                          (1 - p) ^ (rightLen X c - ((K c).1 - (u' c).1))) := by
                      have hsep : ∀ (da : Fin (leftLen X c) → Bool) (db : Fin (rightLen X c) → Bool),
                          (if (Finset.univ.filter (fun i => da i = true)).card = (u' c).1 ∧
                              (Finset.univ.filter (fun i => da i = true)).card +
                              (Finset.univ.filter (fun i => db i = true)).card = (K c).1 then
                            maskWeight p da * maskWeight p db else 0) =
                          (if (Finset.univ.filter (fun i => da i = true)).card = (u' c).1 then maskWeight p da else 0) *
                          (if (Finset.univ.filter (fun i => db i = true)).card = (K c).1 - (u' c).1 then maskWeight p db else 0) := fun da db => by
                        by_cases h1 : (Finset.univ.filter (fun i => da i = true)).card = (u' c).1 <;>
                        by_cases h2 : (Finset.univ.filter (fun i => db i = true)).card = (K c).1 - (u' c).1 <;>
                        simp [h1, h2] <;> omega
                      simp_rw [hsep, ← Finset.mul_sum, ← Finset.sum_mul]
                      have hbin_sum : ∀ (N k : ℕ),
                          (∑ d : Fin N → Bool, if (Finset.univ.filter (fun i : Fin N => d i = true)).card = k then maskWeight p d else 0) =
                          (Nat.choose N k : ℝ) * p ^ k * (1 - p) ^ (N - k) := fun N k => by
                        rw [← Finset.sum_filter]
                        have hconst : ∀ d ∈ Finset.univ.filter (fun d : Fin N → Bool =>
                            (Finset.univ.filter (fun i : Fin N => d i = true)).card = k),
                            maskWeight p d = p ^ k * (1 - p) ^ (N - k) := fun d hd => by
                          rw [maskWeight_eq_pow, (Finset.mem_filter.mp hd).2]
                        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
                        have hcard : (Finset.univ.filter (fun d : Fin N → Bool =>
                            (Finset.univ.filter (fun i : Fin N => d i = true)).card = k)).card = Nat.choose N k := by
                          let e : (Fin N → Bool) ≃ Finset (Fin N) :=
                            { toFun := fun d => Finset.univ.filter (fun i => d i = true)
                              invFun := fun S i => decide (i ∈ S)
                              left_inv := fun d => by funext i; cases h : d i <;> simp [h]
                              right_inv := fun S => by ext i; simp }
                          have h1 : (Finset.univ.filter (fun d : Fin N → Bool =>
                              (Finset.univ.filter (fun i : Fin N => d i = true)).card = k)).card =
                              (Finset.powersetCard k (Finset.univ : Finset (Fin N))).card :=
                            Finset.card_bij (fun d _ => e d)
                              (fun d hd => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hd).2⟩)
                              (fun _ _ _ _ h => e.injective h)
                              (fun S hS => ⟨e.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                                (congr_arg Finset.card (e.apply_symm_apply S)).trans (Finset.mem_powersetCard.mp hS).2⟩,
                                e.apply_symm_apply S⟩)
                          rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
                        rw [hcard]; ring
                      rw [hbin_sum, hbin_sum]
                    rw [hsum_da]
                    dsimp only [cutDist]
                    rw [dif_pos hKc]
                    rw [binomDist_pmf]
                    simp only [ProbDist.map, hmin]
                    rw [Finset.sum_eq_single (⟨(u' c).1, Nat.lt_succ_of_le hu_le.1⟩ : Fin (leftLen X c + 1))]
                    · simp only [Fin.eta, ↓reduceIte, hypDist, hu_le.2.1]
                      have hck : (0 : ℝ) < Nat.choose (leftLen X c + rightLen X c) (K c).1 :=
                        Nat.cast_pos.mpr (Nat.choose_pos hKc)
                      have hexp1 : (u' c).1 + ((K c).1 - (u' c).1) = (K c).1 := by omega
                      have hexp2 : (leftLen X c - (u' c).1) + (rightLen X c - ((K c).1 - (u' c).1)) =
                          leftLen X c + rightLen X c - (K c).1 := by omega
                      have hpow : p ^ (u' c).1 * p ^ ((K c).1 - (u' c).1) = p ^ (K c).1 := by
                        rw [← pow_add, hexp1]
                      have hqpow : (1 - p) ^ (leftLen X c - (u' c).1) * (1 - p) ^ (rightLen X c - ((K c).1 - (u' c).1)) =
                          (1 - p) ^ (leftLen X c + rightLen X c - (K c).1) := by
                        rw [← pow_add, hexp2]
                      push_cast; field_simp [hck.ne']
                      rw [← hpow, ← hqpow]; ring
                    · intro u0 _ hu0
                      apply if_neg; intro h
                      exact hu0 (Fin.ext (congr_arg (Fin.val : Fin (r + 1) → ℕ) h))
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · -- Zero case: impossible u' c
                    have hL0 : ∑ da : Fin (leftLen X c) → Bool, ∑ db : Fin (rightLen X c) → Bool,
                        (if (Finset.univ.filter (fun i => da i = true)).card = (u' c).1 ∧
                            (Finset.univ.filter (fun i => da i = true)).card +
                            (Finset.univ.filter (fun i => db i = true)).card = (K c).1 then
                          maskWeight p da * maskWeight p db else 0) = 0 := by
                      apply Finset.sum_eq_zero; intro da _; apply Finset.sum_eq_zero; intro db _
                      have ha : (Finset.univ.filter (fun i : Fin (leftLen X c) => da i = true)).card ≤ leftLen X c :=
                        (Finset.card_le_univ _).trans (by simp)
                      have hb : (Finset.univ.filter (fun i : Fin (rightLen X c) => db i = true)).card ≤ rightLen X c :=
                        (Finset.card_le_univ _).trans (by simp)
                      have hnot : ¬((Finset.univ.filter (fun i => da i = true)).card = (u' c).1 ∧
                          (Finset.univ.filter (fun i => da i = true)).card +
                          (Finset.univ.filter (fun i => db i = true)).card = (K c).1) := by omega
                      rw [if_neg hnot]
                    have hR0 : (cutDist X c (K c)).pmf (u' c) = 0 := by
                      dsimp only [cutDist]; rw [dif_pos hKc]; simp only [ProbDist.map]
                      apply Finset.sum_eq_zero; intro u0 _
                      by_cases h0 : u0.1 = (u' c).1
                      · have hhyp : (hypDist (leftLen X c) (rightLen X c) (K c).1 hKc).pmf u0 = 0 := by
                          simp only [hypDist]
                          by_cases huk : u0.1 ≤ (K c).1
                          · rw [if_pos huk]
                            have hgt : rightLen X c < (K c).1 - u0.1 := by have := u0.2; omega
                            rw [Nat.choose_eq_zero_of_lt hgt]; simp
                          · rw [if_neg huk]
                        rw [hhyp, ite_self]
                      · apply if_neg; intro h; exact h0 (congr_arg (Fin.val : Fin (r + 1) → ℕ) h)
                    rw [hL0, hR0, mul_zero]
                · -- K c > leftLen X c + rightLen X c: both sides are 0!
                  rw [if_neg hKc, mul_zero, zero_mul]
                  apply Finset.sum_eq_zero; intro da _; apply Finset.sum_eq_zero; intro db _
                  have ha : (Finset.univ.filter (fun i : Fin (leftLen X c) => da i = true)).card ≤ leftLen X c :=
                    (Finset.card_le_univ _).trans (by simp)
                  have hb : (Finset.univ.filter (fun i : Fin (rightLen X c) => db i = true)).card ≤ rightLen X c :=
                    (Finset.card_le_univ _).trans (by simp)
                  have hnot : ¬((Finset.univ.filter (fun i => da i = true)).card = (u' c).1 ∧
                      (Finset.univ.filter (fun i => da i = true)).card +
                      (Finset.univ.filter (fun i => db i = true)).card = (K c).1) := by omega
                  rw [if_neg hnot]
              · rw [if_neg hDout_valid]
                simp only [mul_zero, zero_mul]
                apply Finset.sum_eq_zero; intro D _
                have hne : obsDout (X, D) ≠ Dout := by
                  intro h; apply hDout_valid; intro j i hu
                  have := congr_fun (congr_fun h j) i; simpa [obsDout, hu] using this.symm
                simp [hne]
            · intro X' _ hX'; apply Finset.sum_eq_zero; intro D _; simp [Prod.mk.injEq, hX']
            · intro h; exact absurd (Finset.mem_univ X) h
          have hsnd_eq : (QXD.map (fun xd => (obsU xd, (xd.1, obsG xd)))).snd.pmf (X, (Dout, K)) =
              (InfoTheory.Bridge.iidDist P m).pmf X *
                (if ∀ j i, inUnion X j i = true → Dout j i = false then
                  ∏ j : Fin m, ∏ i ∈ Finset.univ.filter (fun i : Fin n => inUnion X j i = false),
                    (if Dout j i then p else 1 - p)
                else 0) *
                (∏ c : Fin (m - 1), (binomDist (leftLen X c + rightLen X c) p hp0.le hp1.le).pmf
                  ⟨min (K c).1 (leftLen X c + rightLen X c), Nat.lt_succ_of_le (min_le_right _ _)⟩ *
                  (if (K c).1 ≤ leftLen X c + rightLen X c then 1 else 0)) := by
            simp only [ProbDist.snd]
            simp_rw [hjoint_eq]
            rw [← Finset.mul_sum, (condU (X, (Dout, K))).sum_one, mul_one]
          rw [hjoint_eq u, hsnd_eq]
        -- Apply condEntropy_eq_sum_cond!
        rw [condEntropy_eq_sum_cond _ condU hfac_U]
        -- Entropy of product distribution condU (X, Dout, K) = ∑ c, H(cutDist X c (K c))!
        have hH_prod : ∀ xg, shannonEntropy (condU xg) =
            ∑ c : Fin (m - 1), shannonEntropy (cutDist xg.1 c (xg.2.2 c)) := fun xg => by
          have hgen : ∀ (k : ℕ) (Rk : Fin k → ProbDist (Fin (r + 1))),
              shannonEntropy (ProbDist.mk (fun u : Fin k → Fin (r + 1) => ∏ c : Fin k, (Rk c).pmf (u c))
                (fun u => Finset.prod_nonneg fun c _ => (Rk c).nonneg _)
                (by rw [← Fintype.prod_sum (fun c v => (Rk c).pmf v)]; exact Finset.prod_eq_one fun c _ => (Rk c).sum_one)) =
              ∑ c : Fin k, shannonEntropy (Rk c) := by
            intro k
            induction k with
            | zero => intro _; unfold shannonEntropy; simp [negPLogP, log2]
            | succ k ih =>
              intro Rk
              unfold shannonEntropy; dsimp only
              let e : (Fin (k + 1) → Fin (r + 1)) ≃ Fin (r + 1) × (Fin k → Fin (r + 1)) :=
                { toFun := fun u => (u 0, u ∘ Fin.succ)
                  invFun := fun p => Fin.cons p.1 p.2
                  left_inv := fun u => by funext i; refine Fin.cases rfl (fun _ => rfl) i
                  right_inv := fun ⟨_, _⟩ => rfl }
              rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
              have hprod : ∀ (u0 : Fin (r + 1)) (u' : Fin k → Fin (r + 1)),
                  ∏ c : Fin (k + 1), (Rk c).pmf (e.symm (u0, u') c) =
                  (Rk 0).pmf u0 * ∏ c : Fin k, (Rk c.succ).pmf (u' c) := fun u0 u' => by
                rw [Fin.prod_univ_succ]; rfl
              simp_rw [hprod]
              have hsplit : ∀ u0 : Fin (r + 1),
                  ∑ u' : Fin k → Fin (r + 1), negPLogP ((Rk 0).pmf u0 * ∏ c : Fin k, (Rk c.succ).pmf (u' c)) =
                  negPLogP ((Rk 0).pmf u0) + (Rk 0).pmf u0 * ∑ u' : Fin k → Fin (r + 1), negPLogP (∏ c : Fin k, (Rk c.succ).pmf (u' c)) := fun u0 => by
                have ht : ∀ u' : Fin k → Fin (r + 1), negPLogP ((Rk 0).pmf u0 * ∏ c : Fin k, (Rk c.succ).pmf (u' c)) =
                    (∏ c : Fin k, (Rk c.succ).pmf (u' c)) * negPLogP ((Rk 0).pmf u0) +
                    (Rk 0).pmf u0 * negPLogP (∏ c : Fin k, (Rk c.succ).pmf (u' c)) := fun u' =>
                  negPLogP_mul_eq ((Rk 0).nonneg u0) (Finset.prod_nonneg fun c _ => (Rk c.succ).nonneg _)
                simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
                have hsum1 : ∑ u' : Fin k → Fin (r + 1), ∏ c : Fin k, (Rk c.succ).pmf (u' c) = 1 := by
                  rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun c _ => (Rk c.succ).sum_one
                rw [hsum1, one_mul]
              simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, (Rk 0).sum_one, one_mul]
              have hih := ih (fun c => Rk c.succ)
              unfold shannonEntropy at hih
              rw [hih]
              exact (Fin.sum_univ_succ (fun c => ∑ a, negPLogP ((Rk c).pmf a))).symm
          exact hgen (m - 1) (fun c => cutDist xg.1 c (xg.2.2 c))
        simp_rw [hH_prod, Finset.mul_sum]
        rw [Finset.sum_comm]
        -- Each cut c contributes exactly η_r(P, 1 - p)!
        have hcut_val : ∀ c : Fin (m - 1),
            ∑ xg, (QXD.map (fun xd => (obsU xd, (xd.1, obsG xd)))).snd.pmf xg *
              shannonEntropy (cutDist xg.1 c (xg.2.2 c)) = eta_r (by omega) P p r := fun c => by
          -- Rewrite expectation over snd of (obsU, (X, obsG)) as expectation over QXD!
          have hexp : ∀ g : (Fin m → Word n) × ((Fin m → Fin n → Bool) × (Fin (m - 1) → Fin (2 * r + 1))) → ℝ,
              ∑ xg, (QXD.map (fun xd => (obsU xd, (xd.1, obsG xd)))).snd.pmf xg * g xg =
              ∑ xd, QXD.pmf xd * g (xd.1, obsG xd) := fun g => by
            simp only [ProbDist.snd, ProbDist.map, Finset.sum_mul]
            trans (∑ xd, ∑ xg, ∑ u, if (obsU xd, (xd.1, obsG xd)) = (u, xg) then QXD.pmf xd * g xg else 0)
            · conv_lhs => arg 2; ext xg; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun xd _ => Finset.sum_congr rfl fun xg _ => Finset.sum_congr rfl fun u _ => by
                split_ifs <;> ring
            · refine Finset.sum_congr rfl fun xd _ => ?_
              rw [Finset.sum_eq_single (xd.1, obsG xd)]
              · rw [Finset.sum_eq_single (obsU xd)]
                · simp
                · intro u _ hu; simp [Prod.mk.injEq, Ne.symm hu]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro xg _ hxg; apply Finset.sum_eq_zero; intro u _; simp [Prod.mk.injEq, Ne.symm hxg]
              · intro h; exact absurd (Finset.mem_univ _) h
          rw [hexp]
          simp only [QXD, prodDist, obsG, Fintype.sum_prod_type]
          -- For fixed X, average shannonEntropy (cutDist X c (obsK (X, D) c)) over D:
          -- Since obsK (X, D) c = U_c + V_c ~ Bin(leftLen X c + rightLen X c, p),
          -- the inner expectation over D equals hypCondEntropy (leftLen X c) (rightLen X c) p!
          have hinner_D : ∀ X : Fin m → Word n,
              ∑ D : Fin m → Fin n → Bool,
                (InfoTheory.Bridge.iidDist P m).pmf X * (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf D *
                  shannonEntropy (cutDist X c (obsK (X, D) c)) =
              (InfoTheory.Bridge.iidDist P m).pmf X *
                (if X ⟨c.1, by omega⟩ ⟨n - 1, by omega⟩ = X ⟨c.1 + 1, by omega⟩ ⟨0, by omega⟩ then
                  hypCondEntropy (truncTerminalRun r (X ⟨c.1, by omega⟩)) (truncInitialRun r (X ⟨c.1 + 1, by omega⟩)) p
                else 0) := fun X => by
            simp_rw [mul_assoc, ← Finset.mul_sum]
            congr 1
            by_cases hmc : X ⟨c.1, by omega⟩ ⟨n - 1, by omega⟩ = X ⟨c.1 + 1, by omega⟩ ⟨0, by omega⟩
            · rw [if_pos hmc]
              have hmc_t : matchCut X c = true := by simp [matchCut, hmc]
              have ha_eq : leftLen X c = truncTerminalRun r (X ⟨c.1, by omega⟩) := by simp [leftLen, hmc_t]
              have hb_eq : rightLen X c = truncInitialRun r (X ⟨c.1 + 1, by omega⟩) := by simp [rightLen, hmc_t]
              rw [← ha_eq, ← hb_eq]
              -- Group sum over D by k = obsK (X, D) c ∈ Fin (a + b + 1)
              have hK_le : ∀ D, (obsK (X, D) c).1 ≤ leftLen X c + rightLen X c := fun D => by
                dsimp [obsK]
                have h1 : (obsU (X, D) c).1 ≤ leftLen X c := by
                  have hle : leftLen X c ≤ n := by rw [ha_eq]; exact (truncTerminalRun_le r _).trans (min_le_right _ _)
                  have hc1 : (Finset.univ.filter (fun i : Fin n => n - leftLen X c ≤ i.1 ∧ D ⟨c.1, by omega⟩ i = true)).card ≤
                      (Finset.univ.filter (fun i : Fin n => n - leftLen X c ≤ i.1)).card :=
                    Finset.card_le_card (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1)
                  have hc2 : (Finset.univ.filter (fun i : Fin n => n - leftLen X c ≤ i.1)).card = leftLen X c :=
                    Finset.card_bij (fun (i : Fin n) hi => (⟨i.1 - (n - leftLen X c), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩ : Fin (leftLen X c)))
                      (fun _ _ => Finset.mem_univ _)
                      (fun a ha b hb h => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; have hv := congr_arg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
                      (fun k _ => ⟨⟨n - leftLen X c + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩) |>.trans (by simp)
                  dsimp only [obsU]; omega
                have h2 : (obsV (X, D) c).1 ≤ rightLen X c := by
                  have hle : rightLen X c ≤ n := by rw [hb_eq]; exact (truncInitialRun_le r _).trans (min_le_right _ _)
                  have hc1 : (Finset.univ.filter (fun i : Fin n => i.1 < rightLen X c ∧ D ⟨c.1 + 1, by omega⟩ i = true)).card ≤
                      (Finset.univ.filter (fun i : Fin n => i.1 < rightLen X c)).card :=
                    Finset.card_le_card (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1)
                  have hc2 : (Finset.univ.filter (fun i : Fin n => i.1 < rightLen X c)).card = rightLen X c :=
                    Finset.card_bij (fun (i : Fin n) hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (rightLen X c)))
                      (fun _ _ => Finset.mem_univ _)
                      (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
                      (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩) |>.trans (by simp)
                  dsimp only [obsV]; omega
                omega
              have hH_cut : ∀ D, shannonEntropy (cutDist X c (obsK (X, D) c)) =
                  shannonEntropy (hypDist (leftLen X c) (rightLen X c) (obsK (X, D) c).1 (hK_le D)) := fun D => by
                dsimp only [cutDist]; rw [dif_pos (hK_le D)]
                exact shannonEntropy_map_injective _ _ (fun a b h => Fin.ext (Fin.mk.inj h))
              simp_rw [hH_cut]
              -- Sum over D by fiber k : Fin (a + b + 1):
              unfold hypCondEntropy
              have hfib : ∑ D : Fin m → Fin n → Bool,
                    (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf D *
                      shannonEntropy (hypDist (leftLen X c) (rightLen X c) (obsK (X, D) c).1 (hK_le D)) =
                  ∑ k : Fin (leftLen X c + rightLen X c + 1),
                    (∑ D : Fin m → Fin n → Bool, if (obsK (X, D) c).1 = k.1 then (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf D else 0) *
                      shannonEntropy (hypDist (leftLen X c) (rightLen X c) k.1 (Nat.lt_succ_iff.mp k.2)) := by
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun D _ => ?_
                rw [Finset.sum_eq_single (⟨(obsK (X, D) c).1, Nat.lt_succ_of_le (hK_le D)⟩ : Fin (leftLen X c + rightLen X c + 1))]
                · simp
                · intro k _ hk
                  have hne : (obsK (X, D) c).1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
                  simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hfib]
              refine Finset.sum_congr rfl fun k _ => ?_
              congr 1
              -- Show Pr(obsK (X, D) c = k) = C(a + b, k) p^k (1 - p)^{a + b - k}
              -- Since obsK (X, D) c is the sum of a + b disjoint i.i.d. Bern(p) flags!
              let S_idx : Finset (Fin m × Fin n) :=
                (Finset.univ.filter (fun i : Fin n => n - leftLen X c ≤ i.1)).map ⟨fun i => (⟨c.1, by omega⟩, i), fun _ _ h => (Prod.mk.inj h).2⟩ ∪
                (Finset.univ.filter (fun i : Fin n => i.1 < rightLen X c)).map ⟨fun i => (⟨c.1 + 1, by omega⟩, i), fun _ _ h => (Prod.mk.inj h).2⟩
              have hS_card : S_idx.card = leftLen X c + rightLen X c := by
                have hdisj : Disjoint
                    ((Finset.univ.filter (fun i : Fin n => n - leftLen X c ≤ i.1)).map (Function.Embedding.mk (fun i => ((⟨c.1, by omega⟩ : Fin m), i)) (fun _ _ h => (Prod.mk.inj h).2)))
                    ((Finset.univ.filter (fun i : Fin n => i.1 < rightLen X c)).map (Function.Embedding.mk (fun i => ((⟨c.1 + 1, by omega⟩ : Fin m), i)) (fun _ _ h => (Prod.mk.inj h).2))) := by
                  rw [Finset.disjoint_left]; intro p h1 h2
                  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
                  obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2'⟩ := h2
                  have := congr_arg Fin.val (Prod.mk.inj h2').1; dsimp at this; omega
                rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
                have hle1 : leftLen X c ≤ n := by rw [ha_eq]; exact (truncTerminalRun_le r _).trans (min_le_right _ _)
                have hle2 : rightLen X c ≤ n := by rw [hb_eq]; exact (truncInitialRun_le r _).trans (min_le_right _ _)
                have hc1 : (Finset.univ.filter (fun i : Fin n => n - leftLen X c ≤ i.1)).card = leftLen X c :=
                  Finset.card_bij (fun (i : Fin n) hi => (⟨i.1 - (n - leftLen X c), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩ : Fin (leftLen X c)))
                    (fun _ _ => Finset.mem_univ _)
                    (fun a ha b hb h => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; have hv := congr_arg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
                    (fun k _ => ⟨⟨n - leftLen X c + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩) |>.trans (by simp)
                have hc2 : (Finset.univ.filter (fun i : Fin n => i.1 < rightLen X c)).card = rightLen X c :=
                  Finset.card_bij (fun (i : Fin n) hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (rightLen X c)))
                    (fun _ _ => Finset.mem_univ _)
                    (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
                    (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩) |>.trans (by simp)
                rw [hc1, hc2]
              have hK_eq_S : ∀ D : Fin m → Fin n → Bool,
                  (obsK (X, D) c).1 = (S_idx.filter (fun ji => D ji.1 ji.2 = true)).card := fun D => by
                dsimp only [obsK, obsU, obsV, S_idx]
                have hdisj : Disjoint
                    (((Finset.univ.filter (fun i : Fin n => n - leftLen X c ≤ i.1)).map ⟨fun i => (⟨c.1, by omega⟩, i), fun _ _ h => (Prod.mk.inj h).2⟩).filter (fun ji => D ji.1 ji.2 = true))
                    (((Finset.univ.filter (fun i : Fin n => i.1 < rightLen X c)).map ⟨fun i => (⟨c.1 + 1, by omega⟩, i), fun _ _ h => (Prod.mk.inj h).2⟩).filter (fun ji => D ji.1 ji.2 = true)) := by
                  rw [Finset.disjoint_left]; intro p h1 h2
                  simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
                  obtain ⟨⟨_, _, rfl⟩, _⟩ := h1; obtain ⟨⟨_, _, h2'⟩, _⟩ := h2
                  have := congr_arg Fin.val (Prod.mk.inj h2').1; dsimp at this; omega
                rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj]
                congr 1
                · refine Finset.card_bij (fun i _ => (⟨c.1, by omega⟩, i))
                    (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk] at hi ⊢; exact ⟨⟨i, hi.1, rfl⟩, hi.2⟩)
                    (fun _ _ _ _ h => (Prod.mk.inj h).2)
                    (fun p hp => by simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hp; obtain ⟨⟨i, hi1, rfl⟩, hi2⟩ := hp; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hi2⟩, rfl⟩)
                · refine Finset.card_bij (fun i _ => (⟨c.1 + 1, by omega⟩, i))
                    (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk] at hi ⊢; exact ⟨⟨i, hi.1, rfl⟩, hi.2⟩)
                    (fun _ _ _ _ h => (Prod.mk.inj h).2)
                    (fun p hp => by simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hp; obtain ⟨⟨i, hi1, rfl⟩, hi2⟩ := hp; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hi2⟩, rfl⟩)
              -- General lemma: sum over i.i.d. Bern(p) on Fin m × Fin n with weight k on S_idx = C(|S_idx|, k) p^k (1-p)^{|S_idx|-k}!
              let eAll : (Fin m → Fin n → Bool) ≃ ((S_idx → Bool) × (↥S_idxᶜ → Bool)) :=
                { toFun := fun D => (fun s => D s.1.1 s.1.2, fun s => D s.1.1 s.1.2)
                  invFun := fun ab j i => if h : (j, i) ∈ S_idx then ab.1 ⟨(j, i), h⟩ else ab.2 ⟨(j, i), Finset.mem_compl.mpr h⟩
                  left_inv := fun D => by funext j i; dsimp only; split_ifs <;> rfl
                  right_inv := fun ⟨a, b⟩ => by
                    ext ⟨⟨j, i⟩, hs⟩
                    · simp [hs]
                    · simp [Finset.mem_compl.mp hs] }
              simp_rw [hK_eq_S]
              rw [← Equiv.sum_comp eAll.symm, Fintype.sum_prod_type]
              have hfac_all : ∀ (a : S_idx → Bool) (b : ↥S_idxᶜ → Bool),
                  (if (S_idx.filter (fun ji => eAll.symm (a, b) ji.1 ji.2 = true)).card = k.1 then
                    (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf (eAll.symm (a, b)) else 0) =
                  (if (Finset.univ.filter (fun s : S_idx => a s = true)).card = k.1 then
                    ∏ s : S_idx, (if a s then p else 1 - p) else 0) *
                  (∏ s : ↥S_idxᶜ, if b s then p else 1 - p) := fun a b => by
                have hcard_a : (S_idx.filter (fun ji => eAll.symm (a, b) ji.1 ji.2 = true)).card =
                    (Finset.univ.filter (fun s : S_idx => a s = true)).card :=
                  Finset.card_bij (fun ji hji => ⟨ji, (Finset.mem_filter.mp hji).1⟩)
                    (fun ji hji => by
                      have h1 := Finset.mem_filter.mp hji
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      simpa [eAll, h1.1] using h1.2)
                    (fun _ _ _ _ h => congr_arg Subtype.val h)
                    (fun s hs => ⟨s.1, Finset.mem_filter.mpr ⟨s.2, by simpa [eAll, s.2] using (Finset.mem_filter.mp hs).2⟩, rfl⟩)
                have hpmf_ab : (InfoTheory.Bridge.iidDist (maskDist p hp0.le hp1.le n) m).pmf (eAll.symm (a, b)) =
                    (∏ s : S_idx, if a s then p else 1 - p) * (∏ s : ↥S_idxᶜ, if b s then p else 1 - p) := by
                  dsimp only [InfoTheory.Bridge.iidDist, maskDist, maskWeight]
                  rw [← Fintype.prod_prod_type']
                  change (∏ ji : Fin m × Fin n, if eAll.symm (a, b) ji.1 ji.2 then p else 1 - p) = _
                  rw [← Finset.prod_mul_prod_compl S_idx]
                  congr 1
                  · rw [← Finset.prod_attach S_idx]
                    exact Finset.prod_congr rfl fun s _ => by simp [eAll, s.2]
                  · rw [← Finset.prod_attach S_idxᶜ]
                    exact Finset.prod_congr rfl fun s _ => by simp [eAll, Finset.mem_compl.mp s.2]
                rw [hcard_a, hpmf_ab]; split_ifs <;> ring
              simp_rw [hfac_all, ← Finset.mul_sum]
              have hsum_b : ∑ b : ↥S_idxᶜ → Bool, ∏ s : ↥S_idxᶜ, (if b s then p else 1 - p) = 1 := by
                rw [← Fintype.prod_sum (fun (_ : ↥S_idxᶜ) (b : Bool) => if b then p else 1 - p)]; simp
              simp_rw [hsum_b, mul_one]
              rw [← Finset.sum_filter]
              have hconst : ∀ a ∈ Finset.univ.filter (fun a : S_idx → Bool =>
                  (Finset.univ.filter (fun s : S_idx => a s = true)).card = k.1),
                  (∏ s : S_idx, if a s then p else 1 - p) = p ^ k.1 * (1 - p) ^ (leftLen X c + rightLen X c - k.1) := fun a ha => by
                have hca := (Finset.mem_filter.mp ha).2
                rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s : S_idx => a s = true)]
                have h1 : ∏ s ∈ Finset.univ.filter (fun s : S_idx => a s = true), (if a s then p else 1 - p) = p ^ k.1 := by
                  rw [Finset.prod_congr rfl (fun s hs => if_pos (Finset.mem_filter.mp hs).2), Finset.prod_const, hca]
                have h2 : ∏ s ∈ Finset.univ.filter (fun s : S_idx => ¬a s = true), (if a s then p else 1 - p) =
                    (1 - p) ^ (leftLen X c + rightLen X c - k.1) := by
                  rw [Finset.prod_congr rfl (fun s hs => if_neg (Finset.mem_filter.mp hs).2), Finset.prod_const]
                  congr 1
                  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S_idx)) (fun s => a s = true)
                  rw [Finset.card_univ, Fintype.card_coe, hS_card, hca] at htot; omega
                rw [h1, h2]
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
              have hcard_a : (Finset.univ.filter (fun a : S_idx → Bool =>
                  (Finset.univ.filter (fun s : S_idx => a s = true)).card = k.1)).card =
                  Nat.choose (leftLen X c + rightLen X c) k.1 := by
                let e : (S_idx → Bool) ≃ Finset S_idx :=
                  { toFun := fun a => Finset.univ.filter (fun s => a s = true)
                    invFun := fun T s => decide (s ∈ T)
                    left_inv := fun a => by funext s; cases h : a s <;> simp [h]
                    right_inv := fun T => by ext s; simp }
                have h1 : (Finset.univ.filter (fun a : S_idx → Bool =>
                    (Finset.univ.filter (fun s : S_idx => a s = true)).card = k.1)).card =
                    (Finset.powersetCard k.1 (Finset.univ : Finset S_idx)).card :=
                  Finset.card_bij (fun a _ => e a)
                    (fun a ha => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp ha).2⟩)
                    (fun _ _ _ _ h => e.injective h)
                    (fun T hT => ⟨e.symm T, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      (congr_arg Finset.card (e.apply_symm_apply T)).trans (Finset.mem_powersetCard.mp hT).2⟩,
                      e.apply_symm_apply T⟩)
                rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, hS_card]
              rw [hcard_a]; ring
            · rw [if_neg hmc]
              have hmc_f : matchCut X c = false := by simp [matchCut, hmc]
              have ha0 : leftLen X c = 0 := by simp [leftLen, hmc_f]
              have hb0 : rightLen X c = 0 := by simp [rightLen, hmc_f]
              apply Finset.sum_eq_zero; intro D _
              have hH0 : shannonEntropy (cutDist X c (obsK (X, D) c)) = 0 := by
                dsimp only [cutDist]
                by_cases h : (obsK (X, D) c).1 ≤ leftLen X c + rightLen X c
                · rw [dif_pos h, shannonEntropy_map_injective _ _ (fun a b h => Fin.ext (Fin.mk.inj h))]
                  have hcard : Fintype.card (Fin (leftLen X c + 1)) = 1 := by rw [Fintype.card_fin, ha0]
                  have hle := shannonEntropy_le_log2_card (hypDist (leftLen X c) (rightLen X c) (obsK (X, D) c).1 h)
                  rw [hcard, Nat.cast_one, show log2 1 = 0 by simp [log2]] at hle
                  exact le_antisymm hle (shannonEntropy_nonneg _)
                · rw [dif_neg h]
                  unfold shannonEntropy
                  apply Finset.sum_eq_zero; intro u _
                  change negPLogP (if u = 0 then 1 else 0) = 0
                  split_ifs <;> simp [negPLogP, log2]
              rw [hH0, mul_zero]
          simp_rw [hinner_D]
          -- Average over X ~ InfoTheory.Bridge.iidDist P m: only coordinates c and c + 1 matter!
          have hc_ne : (⟨c.1, by omega⟩ : Fin m) ≠ ⟨c.1 + 1, by omega⟩ := fun h => by
            have := congr_arg Fin.val h; dsimp at this; omega
          let g : Word n → Word n → ℝ := fun x x' =>
            if x ⟨n - 1, by omega⟩ = x' ⟨0, by omega⟩ then
              hypCondEntropy (truncTerminalRun r x) (truncInitialRun r x') p
            else 0
          let eX : (Fin m → Word n) ≃ (Word n × Word n) × ({ j : Fin m // j ≠ ⟨c.1, by omega⟩ ∧ j ≠ ⟨c.1 + 1, by omega⟩ } → Word n) :=
            { toFun := fun X => ((X ⟨c.1, by omega⟩, X ⟨c.1 + 1, by omega⟩), fun j => X j.1)
              invFun := fun ⟨⟨x1, x2⟩, rest⟩ j =>
                if h1 : j = ⟨c.1, by omega⟩ then x1
                else if h2 : j = ⟨c.1 + 1, by omega⟩ then x2
                else rest ⟨j, h1, h2⟩
              left_inv := fun X => by
                funext j; dsimp only
                by_cases h1 : j = ⟨c.1, by omega⟩
                · simp [h1]
                · by_cases h2 : j = ⟨c.1 + 1, by omega⟩
                  · simp [h1, h2]
                  · simp [h1, h2]
              right_inv := fun ⟨⟨x1, x2⟩, rest⟩ => by
                refine Prod.ext (Prod.ext (by simp) (by simp [Ne.symm hc_ne])) ?_
                funext ⟨j, hj1, hj2⟩; simp [hj1, hj2] }
          rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
          unfold eta_r
          refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
          have hterm_r : ∀ rest : { j : Fin m // j ≠ ⟨c.1, by omega⟩ ∧ j ≠ ⟨c.1 + 1, by omega⟩ } → Word n,
              (InfoTheory.Bridge.iidDist P m).pmf (eX.symm ((x1, x2), rest)) *
                g (eX.symm ((x1, x2), rest) ⟨c.1, by omega⟩) (eX.symm ((x1, x2), rest) ⟨c.1 + 1, by omega⟩) =
              (P.pmf x1 * P.pmf x2 * g x1 x2) * ∏ j : { j : Fin m // j ≠ ⟨c.1, by omega⟩ ∧ j ≠ ⟨c.1 + 1, by omega⟩ }, P.pmf (rest j) := fun rest => by
            have hx1 : eX.symm ((x1, x2), rest) ⟨c.1, by omega⟩ = x1 := by simp [eX]
            have hx2 : eX.symm ((x1, x2), rest) ⟨c.1 + 1, by omega⟩ = x2 := by simp [eX, Ne.symm hc_ne]
            rw [hx1, hx2]
            have hpmf_split : (InfoTheory.Bridge.iidDist P m).pmf (eX.symm ((x1, x2), rest)) =
                P.pmf x1 * P.pmf x2 * ∏ j : { j : Fin m // j ≠ ⟨c.1, by omega⟩ ∧ j ≠ ⟨c.1 + 1, by omega⟩ }, P.pmf (rest j) := by
              dsimp only [InfoTheory.Bridge.iidDist]
              have hS : (Finset.univ : Finset (Fin m)) =
                  insert ⟨c.1, by omega⟩ (insert ⟨c.1 + 1, by omega⟩
                    (Finset.univ.filter (fun j : Fin m => j ≠ ⟨c.1, by omega⟩ ∧ j ≠ ⟨c.1 + 1, by omega⟩))) := by
                ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]; tauto
              have hnot1 : (⟨c.1, by omega⟩ : Fin m) ∉ insert (⟨c.1 + 1, by omega⟩ : Fin m)
                  (Finset.univ.filter (fun j : Fin m => j ≠ ⟨c.1, by omega⟩ ∧ j ≠ ⟨c.1 + 1, by omega⟩)) := by
                simp [hc_ne]
              have hnot2 : (⟨c.1 + 1, by omega⟩ : Fin m) ∉
                  Finset.univ.filter (fun j : Fin m => j ≠ ⟨c.1, by omega⟩ ∧ j ≠ ⟨c.1 + 1, by omega⟩) := by simp
              conv_lhs => rw [hS, Finset.prod_insert hnot1, Finset.prod_insert hnot2]
              rw [hx1, hx2, mul_assoc]; congr 1; congr 1
              rw [← Finset.prod_attach]
              refine Finset.prod_bij (fun j _ => ⟨j.1, (Finset.mem_filter.mp j.2).2⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
                (fun j _ => ⟨⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩, Finset.mem_univ _, rfl⟩)
                (fun j _ => by have hj := (Finset.mem_filter.mp j.2).2; simp [eX, hj.1, hj.2])
            rw [hpmf_split]; ring
          dsimp only [g] at hterm_r
          simp_rw [hterm_r, ← Finset.mul_sum]
          have hsum_rest : ∑ rest : { j : Fin m // j ≠ ⟨c.1, by omega⟩ ∧ j ≠ ⟨c.1 + 1, by omega⟩ } → Word n,
              ∏ j, P.pmf (rest j) = 1 := by
            rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => P.sum_one
          rw [hsum_rest, mul_one]
        simp_rw [hcut_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    linarith
  -- Divide hfinite by m * n and send m → ∞!
  have hdiv : ∀ m : ℕ, 1 ≤ m →
      (deletionChannelMI (1 - p) n P - shannonEntropy (binomDist n p hp0.le hp1.le) +
        ((m - 1 : ℕ) : ℝ) / (m : ℝ) * eta_r (by omega) P p r) / (n : ℝ) ≤
      F p + log2 ((m * n : ℕ) + 1 : ℝ) / ((m * n : ℕ) : ℝ) := fun m hm => by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hmn_pos : (0 : ℝ) < (m * n : ℕ) := by push_cast; positivity
    have h := hfinite m hm
    have h1 := div_le_div_of_nonneg_right h hmn_pos.le
    have hL : ((m : ℝ) * deletionChannelMI (1 - p) n P - (m : ℝ) * shannonEntropy (binomDist n p hp0.le hp1.le) +
        ((m - 1 : ℕ) : ℝ) * eta_r (by omega) P p r) / ((m * n : ℕ) : ℝ) =
        (deletionChannelMI (1 - p) n P - shannonEntropy (binomDist n p hp0.le hp1.le) +
          ((m - 1 : ℕ) : ℝ) / (m : ℝ) * eta_r (by omega) P p r) / (n : ℝ) := by
      push_cast; field_simp [hm_pos.ne', hn_pos.ne']
    have hR : (((m * n : ℕ) : ℝ) * F p + log2 ((m * n : ℕ) + 1 : ℝ)) / ((m * n : ℕ) : ℝ) =
        F p + log2 ((m * n : ℕ) + 1 : ℝ) / ((m * n : ℕ) : ℝ) := by
      field_simp [hmn_pos.ne']
    rw [hL, hR] at h1
    exact h1
  -- Send m → ∞
  have hL_lim : Tendsto (fun m : ℕ =>
      (deletionChannelMI (1 - p) n P - shannonEntropy (binomDist n p hp0.le hp1.le) +
        ((m - 1 : ℕ) : ℝ) / (m : ℝ) * eta_r (by omega) P p r) / (n : ℝ)) atTop
      (𝓝 ((deletionChannelMI (1 - p) n P - shannonEntropy (binomDist n p hp0.le hp1.le) +
        eta_r (by omega) P p r) / (n : ℝ))) := by
    have hratio : Tendsto (fun m : ℕ => ((m - 1 : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) - (m : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hm, Nat.cast_one]; field_simp [hm0]
    have hmul := hratio.mul tendsto_const_nhds (b := eta_r (by omega) P p r)
    rw [one_mul] at hmul
    exact (tendsto_const_nhds.add hmul).div_const (n : ℝ)
  have hR_lim : Tendsto (fun m : ℕ => F p + log2 ((m * n : ℕ) + 1 : ℝ) / ((m * n : ℕ) : ℝ)) atTop (𝓝 (F p)) := by
    have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hmn_top : Tendsto (fun m : ℕ => ((m * n : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop_of_monotone (fun a b h => Nat.mul_le_mul_right n h)
          (fun b => ⟨b, Nat.le_mul_of_pos_right b (by omega)⟩))
    have hcomp := hlog.comp (hmn_top.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hratio : Tendsto (fun m : ℕ => (((m * n : ℕ) : ℝ) + 1) / ((m * n : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) + (((m * n : ℕ) : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hmn_top)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hne : ((m * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
      field_simp [hne]
    have hprod := (hcomp.mul hratio).div_const (Real.log 2)
    rw [zero_mul, zero_div] at hprod
    have hlog0 : Tendsto (fun m : ℕ => log2 ((m * n : ℕ) + 1 : ℝ) / ((m * n : ℕ) : ℝ)) atTop (𝓝 0) := by
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have h1 : ((m * n : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [Function.comp_def]; unfold log2; field_simp [h1]
    simpa [add_zero] using tendsto_const_nhds (x := F p).add hlog0
  exact le_of_tendsto_of_tendsto hL_lim hR_lim (Filter.eventually_atTop.mpr ⟨1, hdiv⟩)

/-! ### Part 2b: Complement symmetry of `P_n^*(p)` and universal `r = 1` bound (eq. (642)) -/

/-- **Theorem 6, Part 2b (`thm:finite-brackets`, Universal `r = 1` Marker Bound, eq. (642)):**
At `r = 1` and the unique maximizer `P_n^*(p)`, `η_1(P_n^*(p), 1 - p) = p(1 - p)`, and hence
`F(p) ≥ (J_n(p) - H(Bin(n, p)) + p(1 - p)) / n` for all `n ≥ 2` and `p ∈ (0, 1)`. -/
theorem thm_finite_brackets_marker_universal {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (Pstar : ProbDist (Word n)) (hPstar : deletionChannelMI (1 - p) n Pstar = J n p) :
    eta_r (by omega) Pstar p 1 = p * (1 - p) ∧
    (J n p - shannonEntropy (binomDist n p hp0.le hp1.le) + p * (1 - p)) / (n : ℝ) ≤ F p := by
  have hsym := maximizer_complement_invariant hp0 hp1 Pstar hPstar
  have hη : eta_r (by omega) Pstar p 1 = p * (1 - p) := by
    unfold eta_r
    -- For r = 1, truncTerminalRun 1 x = 1 and truncInitialRun 1 x' = 1!
    have htr : ∀ x : Word n, truncTerminalRun 1 x = 1 := fun x =>
      le_antisymm ((truncTerminalRun_le 1 x).trans (min_le_left _ _)) (truncTerminalRun_pos (by omega) le_rfl x)
    have hin : ∀ x : Word n, truncInitialRun 1 x = 1 := fun x =>
      le_antisymm ((truncInitialRun_le 1 x).trans (min_le_left _ _)) (truncInitialRun_pos (by omega) le_rfl x)
    simp_rw [htr, hin, hypCondEntropy_one_one]
    -- Each single-bit marginal of Pstar is 1/2 by complement symmetry!
    have hmarg : ∀ (idx : Fin n) (b : Bool),
        ∑ x : Word n, (if x idx = b then Pstar.pmf x else 0) = 1 / 2 := fun idx b => by
      have hswap : ∑ x : Word n, (if x idx = b then Pstar.pmf x else 0) =
          ∑ x : Word n, (if x idx = !b then Pstar.pmf x else 0) := by
        let e : Word n ≃ Word n := Equiv.mk bitNeg bitNeg bitNeg_involutive bitNeg_involutive
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun x _ => ?_
        change (if bitNeg x idx = b then Pstar.pmf (bitNeg x) else 0) = if x idx = !b then Pstar.pmf x else 0
        rw [hsym x]
        cases h : x idx <;> cases b <;> simp [bitNeg, h]
      have htot : (∑ x : Word n, if x idx = b then Pstar.pmf x else 0) +
          (∑ x : Word n, if x idx = !b then Pstar.pmf x else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ x : Word n, (if x idx = b then Pstar.pmf x else 0) + (if x idx = !b then Pstar.pmf x else 0) = Pstar.pmf x := fun x => by
          cases h : x idx <;> cases b <;> simp [h]
        simp_rw [h1, Pstar.sum_one]
      linarith
    have hmatch_prob : ∑ x : Word n, ∑ x' : Word n,
        Pstar.pmf x * Pstar.pmf x' * (if x ⟨n - 1, by omega⟩ = x' ⟨0, by omega⟩ then (2 * p * (1 - p)) else 0) =
        p * (1 - p) := by
      have hsplit : ∀ x : Word n, ∑ x' : Word n,
          Pstar.pmf x * Pstar.pmf x' * (if x ⟨n - 1, by omega⟩ = x' ⟨0, by omega⟩ then (2 * p * (1 - p)) else 0) =
          Pstar.pmf x * (p * (1 - p)) := fun x => by
        have h1 : ∀ x' : Word n,
            Pstar.pmf x * Pstar.pmf x' * (if x ⟨n - 1, by omega⟩ = x' ⟨0, by omega⟩ then (2 * p * (1 - p)) else 0) =
            (Pstar.pmf x * (2 * p * (1 - p))) * (if x' ⟨0, by omega⟩ = x ⟨n - 1, by omega⟩ then Pstar.pmf x' else 0) := fun x' => by
          by_cases h : x ⟨n - 1, by omega⟩ = x' ⟨0, by omega⟩
          · rw [if_pos h, if_pos h.symm]; ring
          · rw [if_neg h, if_neg (Ne.symm h)]; ring
        simp_rw [h1, ← Finset.mul_sum, hmarg ⟨0, by omega⟩ (x ⟨n - 1, by omega⟩)]; ring
      simp_rw [hsplit, ← Finset.sum_mul, Pstar.sum_one, one_mul]
    exact hmatch_prob
  refine ⟨hη, ?_⟩
  have hsh := thm_finite_brackets_marker_sharpened hn le_rfl (by omega : 1 ≤ n / 2) hp0 hp1 Pstar
  rwa [hPstar, hη] at hsh

/-! ### Part 2c: Stationary symmetric first-order Markov block formula (eq. (646)) -/

/-- Stationary symmetric first-order Markov block distribution on `Word n` (`n ≥ 1`)
with transition flip probability `γ ∈ (0, 1)`. -/
noncomputable def markovBlockDist (n : ℕ) (hn : 1 ≤ n) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ProbDist (Word n) where
  pmf x := (1 / 2 : ℝ) * ∏ i : Fin (n - 1), if x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩ then 1 - γ else γ
  nonneg x := mul_nonneg (by norm_num) (Finset.prod_nonneg fun i _ => by split_ifs <;> linarith)
  sum_one := by
    -- Bijection x ↦ (x 0, fun i : Fin (n - 1) => decide (x i = x (i + 1)))
    let e : Word n ≃ Bool × (Fin (n - 1) → Bool) :=
      { toFun := fun x => (x ⟨0, by omega⟩, fun i => decide (x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩))
        invFun := fun ⟨b0, eqs⟩ j =>
          -- XOR b0 with the number of false entries in eqs[0..j-1]
          let flips := (Finset.univ.filter (fun i : Fin (n - 1) => i.1 < j.1 ∧ eqs i = false)).card
          if flips % 2 = 0 then b0 else !b0
        left_inv := fun x => by
          funext j
          suffices hind : ∀ (k : ℕ) (hk : k < n),
              (if (Finset.univ.filter (fun i : Fin (n - 1) => i.1 < k ∧ decide (x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩) = false)).card % 2 = 0
               then x ⟨0, by omega⟩ else !x ⟨0, by omega⟩) = x ⟨k, hk⟩ by
            exact hind j.1 j.2
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            have hih := ih (by omega)
            have hset : Finset.univ.filter (fun i : Fin (n - 1) => i.1 < k + 1 ∧ decide (x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩) = false) =
                Finset.univ.filter (fun i : Fin (n - 1) => i.1 < k ∧ decide (x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩) = false) ∪
                (if x ⟨k, by omega⟩ = x ⟨k + 1, hk⟩ then ∅ else {⟨k, by omega⟩}) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              by_cases heq : x ⟨k, by omega⟩ = x ⟨k + 1, hk⟩
              · rw [if_pos heq]; simp only [Finset.notMem_empty, or_false]
                constructor
                · rintro ⟨hlt, hf⟩
                  refine ⟨?_, hf⟩
                  by_contra hge
                  have hik : i.1 = k := by omega
                  have : decide (x ⟨k, by omega⟩ = x ⟨k + 1, hk⟩) = false := by
                    simpa [hik] using hf
                  simp [heq] at this
                · rintro ⟨hlt, hf⟩; exact ⟨by omega, hf⟩
              · rw [if_neg heq]; simp only [Finset.mem_singleton]
                constructor
                · rintro ⟨hlt, hf⟩
                  by_cases hik : i.1 = k
                  · right; exact Fin.ext hik
                  · left; exact ⟨by omega, hf⟩
                · rintro (⟨hlt, hf⟩ | rfl)
                  · exact ⟨by omega, hf⟩
                  · exact ⟨Nat.lt_succ_self k, by simp [heq]⟩
            rw [hset]
            by_cases heq : x ⟨k, by omega⟩ = x ⟨k + 1, hk⟩
            · rw [if_pos heq, Finset.union_empty, hih, heq]
            · rw [if_neg heq]
              have hnot : (⟨k, by omega⟩ : Fin (n - 1)) ∉
                  Finset.univ.filter (fun i : Fin (n - 1) => i.1 < k ∧ decide (x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩) = false) := by
                simp
              rw [Finset.union_singleton, Finset.card_insert_of_notMem hnot]
              cases hpar : (Finset.univ.filter (fun i : Fin (n - 1) => i.1 < k ∧ decide (x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩) = false)).card % 2
              · have h1 : ((Finset.univ.filter (fun i : Fin (n - 1) => i.1 < k ∧ decide (x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩) = false)).card + 1) % 2 = 1 := by omega
                rw [h1]; simp only [one_ne_zero, ↓reduceIte]
                simp only [hpar, ↓reduceIte] at hih
                rw [hih]; cases h1 : x ⟨k, by omega⟩ <;> cases h2 : x ⟨k + 1, hk⟩ <;> simp [h1, h2] at heq ⊢
              · have h1 : ((Finset.univ.filter (fun i : Fin (n - 1) => i.1 < k ∧ decide (x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩) = false)).card + 1) % 2 = 0 := by omega
                rw [h1]; simp only [↓reduceIte]
                simp only [hpar, Nat.succ_ne_zero, ↓reduceIte] at hih
                cases h0 : x ⟨0, by omega⟩ <;> simp [h0] at hih ⊢ <;> cases h2 : x ⟨k + 1, hk⟩ <;> simp [hih, h2] at heq ⊢
        right_inv := fun ⟨b0, eqs⟩ => by
          apply Prod.ext
          · simp
          · funext i
            have hset : Finset.univ.filter (fun j : Fin (n - 1) => j.1 < i.1 + 1 ∧ eqs j = false) =
                Finset.univ.filter (fun j : Fin (n - 1) => j.1 < i.1 ∧ eqs j = false) ∪
                (if eqs i = false then {i} else ∅) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              by_cases he : eqs i = false
              · rw [if_pos he, Finset.mem_singleton]
                constructor
                · rintro ⟨hlt, hf⟩; by_cases hji : j = i; exact Or.inr hji; exact Or.inl ⟨by have := Fin.val_ne_of_ne hji; omega, hf⟩
                · rintro (⟨hlt, hf⟩ | rfl); exact ⟨by omega, hf⟩; exact ⟨by omega, he⟩
              · rw [if_neg he]; simp only [Finset.notMem_empty, or_false]
                constructor
                · rintro ⟨hlt, hf⟩; refine ⟨?_, hf⟩; by_contra hge; have : j = i := Fin.ext (by omega); subst this; exact he hf
                · rintro ⟨hlt, hf⟩; exact ⟨by omega, hf⟩
            dsimp; simp only [hset]
            have hnot : i ∉ Finset.univ.filter (fun j : Fin (n - 1) => j.1 < i.1 ∧ eqs j = false) := by simp
            cases he : eqs i
            · rw [if_pos rfl, Finset.union_singleton, Finset.card_insert_of_notMem hnot]
              cases hpar : (Finset.univ.filter (fun j : Fin (n - 1) => j.1 < i.1 ∧ eqs j = false)).card % 2
              · have h1 : ((Finset.univ.filter (fun j : Fin (n - 1) => j.1 < i.1 ∧ eqs j = false)).card + 1) % 2 = 1 := by omega
                rw [h1]; simp
              · have h1 : ((Finset.univ.filter (fun j : Fin (n - 1) => j.1 < i.1 ∧ eqs j = false)).card + 1) % 2 = 0 := by omega
                rw [h1]; simp
            · simp only [Bool.true_eq_false, ↓reduceIte, Finset.union_empty]; simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hterm : ∀ (b0 : Bool) (eqs : Fin (n - 1) → Bool),
        (1 / 2 : ℝ) * ∏ i : Fin (n - 1),
          (if e.symm (b0, eqs) ⟨i.1, by omega⟩ = e.symm (b0, eqs) ⟨i.1 + 1, by omega⟩ then 1 - γ else γ) =
        (1 / 2 : ℝ) * ∏ i : Fin (n - 1), (if eqs i then 1 - γ else γ) := fun b0 eqs => by
      congr 1; refine Finset.prod_congr rfl fun i _ => ?_
      have he : decide (e.symm (b0, eqs) ⟨i.1, by omega⟩ = e.symm (b0, eqs) ⟨i.1 + 1, by omega⟩) = eqs i :=
        congr_fun (congr_arg Prod.snd (e.apply_symm_apply (b0, eqs))) i
      cases h : eqs i <;> simp_all
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_eqs : ∑ eqs : Fin (n - 1) → Bool, ∏ i : Fin (n - 1), (if eqs i then 1 - γ else γ) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin (n - 1)) (b : Bool) => if b then 1 - γ else γ)]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, sub_add_cancel, Finset.prod_const_one]
    simp only [hsum_eqs, mul_one, Fintype.sum_bool]; norm_num

/-- Truncated geometric run-length weight `w_a` for stationary symmetric Markov blocks (eq. (646)):
`w_a = γ (1 - γ)^{a - 1}` for `1 ≤ a < r`, and `w_r = (1 - γ)^{r - 1}`. -/
def markovRunWeight (r : ℕ) (γ : ℝ) (a : ℕ) : ℝ :=
  if a < r then γ * (1 - γ) ^ (a - 1) else (1 - γ) ^ (r - 1)

/-- **Theorem 6, Part 2c (`thm:finite-brackets`, Markov Block Closed Form, eq. (646)):**
For stationary symmetric first-order Markov blocks `P_γ` of length `n ≥ 2` with flip probability `γ ∈ (0, 1)`
and `1 ≤ r ≤ n / 2`,
`η_r(P_γ, 1 - p) = (1/2) ∑_{a=1}^r ∑_{b=1}^r w_a w_b hypCondEntropy a b p`. -/
theorem thm_finite_brackets_marker_markov {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hr2 : r ≤ n / 2)
    {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    eta_r (by omega) (markovBlockDist n (by omega) hγ0.le hγ1.le) p r =
      (1 / 2 : ℝ) * ∑ a : Fin r, ∑ b : Fin r,
        markovRunWeight r γ (a.1 + 1) * markovRunWeight r γ (b.1 + 1) *
          hypCondEntropy (a.1 + 1) (b.1 + 1) p := by
  let Pγ := markovBlockDist n (by omega) hγ0.le hγ1.le
  -- First show: under Pγ, the initial bit X_0 is fair and independent of truncInitialRun r X (which has law w_b),
  -- and similarly the terminal bit X_{n-1} is fair and independent of truncTerminalRun r X (which has law w_a)!
  have hinit_law : ∀ (bit : Bool) (b : Fin r),
      ∑ x : Word n, (if x ⟨0, by omega⟩ = bit ∧ truncInitialRun r x = b.1 + 1 then Pγ.pmf x else 0) =
      (1 / 2 : ℝ) * markovRunWeight r γ (b.1 + 1) := by
    intro bit b
    -- Use the exact bijection x ↦ (x 0, eqs) where eqs i = decide (x i = x (i + 1))!
    -- Under this bijection, truncInitialRun r x = b.1 + 1 depends ONLY on the first min (b.1 + 1) (r - 1) entries of eqs:
    --   if b.1 + 1 < r: eqs 0 = true, ..., eqs (b.1 - 1) = true, eqs b.1 = false (prob (1-γ)^{b.1} * γ = w_{b.1+1})
    --   if b.1 + 1 = r: eqs 0 = true, ..., eqs (r - 2) = true (prob (1-γ)^{r-1} = w_r)!
    let e : Word n ≃ Bool × (Fin (n - 1) → Bool) :=
      { toFun := fun x => (x ⟨0, by omega⟩, fun i => decide (x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩))
        invFun := fun ⟨b0, eqs⟩ j =>
          let flips := (Finset.univ.filter (fun i : Fin (n - 1) => i.1 < j.1 ∧ eqs i = false)).card
          if flips % 2 = 0 then b0 else !b0
        left_inv := fun x => by
          funext j
          suffices hind : ∀ (k : ℕ) (hk : k < n),
              (if (Finset.univ.filter (fun i : Fin (n - 1) => i.1 < k ∧ decide (x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩) = false)).card % 2 = 0
               then x ⟨0, by omega⟩ else !x ⟨0, by omega⟩) = x ⟨k, hk⟩ from hind j.1 j.2
          intro k; induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk; have hih := ih (by omega)
            have hset : Finset.univ.filter (fun i : Fin (n - 1) => i.1 < k + 1 ∧ decide (x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩) = false) =
                Finset.univ.filter (fun i : Fin (n - 1) => i.1 < k ∧ decide (x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩) = false) ∪
                (if x ⟨k, by omega⟩ = x ⟨k + 1, hk⟩ then ∅ else {⟨k, by omega⟩}) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              by_cases heq : x ⟨k, by omega⟩ = x ⟨k + 1, hk⟩
              · rw [if_pos heq]; simp only [Finset.notMem_empty, or_false]
                constructor
                · rintro ⟨hlt, hf⟩; refine ⟨?_, hf⟩; by_contra hge
                  have hik : i.1 = k := by omega
                  have : decide (x ⟨k, by omega⟩ = x ⟨k + 1, hk⟩) = false := by
                    have h1 : (⟨i.1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext hik
                    have h2 : (⟨i.1 + 1, by omega⟩ : Fin n) = ⟨k + 1, hk⟩ := Fin.ext (by dsimp; omega)
                    rw [h1, h2] at hf; exact hf
                  simp [heq] at this
                · rintro ⟨hlt, hf⟩; exact ⟨by omega, hf⟩
              · rw [if_neg heq]; simp only [Finset.mem_singleton]
                constructor
                · rintro ⟨hlt, hf⟩; by_cases hik : i.1 = k; exact Or.inr (Fin.ext hik); exact Or.inl ⟨by omega, hf⟩
                · rintro (⟨hlt, hf⟩ | rfl); exact ⟨by omega, hf⟩; exact ⟨Nat.lt_succ_self k, by simp [heq]⟩
            rw [hset]
            by_cases heq : x ⟨k, by omega⟩ = x ⟨k + 1, hk⟩
            · rw [if_pos heq, Finset.union_empty, hih, heq]
            · rw [if_neg heq]
              have hnot : (⟨k, by omega⟩ : Fin (n - 1)) ∉ Finset.univ.filter (fun i : Fin (n - 1) => i.1 < k ∧ decide (x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩) = false) := by simp
              rw [Finset.union_singleton, Finset.card_insert_of_notMem hnot]
              cases hpar : (Finset.univ.filter (fun i : Fin (n - 1) => i.1 < k ∧ decide (x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩) = false)).card % 2
              · rw [show (_ + 1) % 2 = 1 by omega]; simp only [one_ne_zero, ↓reduceIte]; simp only [hpar, ↓reduceIte] at hih; rw [hih]; cases h1 : x ⟨k, by omega⟩ <;> cases h2 : x ⟨k + 1, hk⟩ <;> simp [h1, h2] at heq ⊢
              · rw [show (_ + 1) % 2 = 0 by omega]; simp only [↓reduceIte]; simp only [hpar, Nat.succ_ne_zero, ↓reduceIte] at hih; cases h0 : x ⟨0, by omega⟩ <;> simp [h0] at hih ⊢ <;> cases h2 : x ⟨k + 1, hk⟩ <;> simp [hih, h2] at heq ⊢
        right_inv := fun ⟨b0, eqs⟩ => by
          apply Prod.ext
          · simp
          · funext i
            have hset : Finset.univ.filter (fun j : Fin (n - 1) => j.1 < i.1 + 1 ∧ eqs j = false) =
                Finset.univ.filter (fun j : Fin (n - 1) => j.1 < i.1 ∧ eqs j = false) ∪
                (if eqs i = false then {i} else ∅) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              by_cases he : eqs i = false
              · rw [if_pos he, Finset.mem_singleton]
                exact ⟨fun ⟨hlt, hf⟩ => by by_cases hji : j = i; exact Or.inr hji; exact Or.inl ⟨by have := Fin.val_ne_of_ne hji; omega, hf⟩, fun h => by rcases h with ⟨hlt, hf⟩ | rfl; exact ⟨by omega, hf⟩; exact ⟨by omega, he⟩⟩
              · rw [if_neg he]; simp only [Finset.notMem_empty, or_false]
                exact ⟨fun ⟨hlt, hf⟩ => ⟨by by_contra hge; have : j = i := Fin.ext (by omega); subst this; exact he hf, hf⟩, fun ⟨hlt, hf⟩ => ⟨by omega, hf⟩⟩
            dsimp; simp only [hset]
            have hnot : i ∉ Finset.univ.filter (fun j : Fin (n - 1) => j.1 < i.1 ∧ eqs j = false) := by simp
            cases he : eqs i
            · rw [if_pos rfl, Finset.union_singleton, Finset.card_insert_of_notMem hnot]
              cases hpar : (Finset.univ.filter (fun j : Fin (n - 1) => j.1 < i.1 ∧ eqs j = false)).card % 2
              · rw [show (_ + 1) % 2 = 1 by omega]; simp
              · rw [show (_ + 1) % 2 = 0 by omega]; simp
            · simp only [Bool.true_eq_false, ↓reduceIte, Finset.union_empty]; simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    -- Only b0 = bit contributes!
    rw [Finset.sum_eq_single bit]
    · -- Characterize truncInitialRun r (e.symm (bit, eqs)) = b.1 + 1 purely in terms of eqs!
      have hrun_iff : ∀ eqs : Fin (n - 1) → Bool,
          truncInitialRun r (e.symm (bit, eqs)) = b.1 + 1 ↔
          (∀ j : Fin (n - 1), j.1 < b.1 → eqs j = true) ∧
          (b.1 + 1 < r → eqs ⟨b.1, by omega⟩ = false) := fun eqs => by
        set x := e.symm (bit, eqs)
        have heqs : ∀ j : Fin (n - 1), decide (x ⟨j.1, by omega⟩ = x ⟨j.1 + 1, by omega⟩) = eqs j := fun j =>
          congr_fun (congr_arg Prod.snd (e.apply_symm_apply (bit, eqs))) j
        have hmin_r : min r n = r := min_eq_left (by omega)
        have hb_lt : b.1 < r := b.2
        -- Helper: x k = x 0 for all k ≤ t ↔ ∀ j < t, eqs j = true
        have hconst_iff : ∀ (t : ℕ) (ht : t < n),
            (∀ (k : ℕ) (hk : k ≤ t), x ⟨k, by omega⟩ = x ⟨0, by omega⟩) ↔
            (∀ j : Fin (n - 1), j.1 < t → eqs j = true) := fun t ht => by
          constructor
          · intro hall j hj
            rw [← heqs j]; simp [hall j.1 (by omega), hall (j.1 + 1) (by omega)]
          · intro hall k hk
            induction k with
            | zero => rfl
            | succ k' ih =>
              have h1 := ih (by omega)
              have h2 := hall ⟨k', by omega⟩ (by dsimp; omega)
              rw [← heqs ⟨k', by omega⟩] at h2
              have h3 : x ⟨k', by omega⟩ = x ⟨k' + 1, by omega⟩ := of_decide_eq_true h2
              rw [← h3, h1]
        have hdrop_head : ∀ (p : Fin r → Bool) (l : List (Fin r)) (a : Fin r) (rest : List (Fin r)),
            l.dropWhile p = a :: rest → p a = false := by
          intro p l
          induction l with
          | nil => intro _ _ h; simp at h
          | cons hd tl ih =>
            intro a rest h
            cases hp : p hd
            · simp only [List.dropWhile_cons, hp, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
              exact h.1 ▸ hp
            · simp only [List.dropWhile_cons, hp, ↓reduceIte] at h
              exact ih a rest h
        -- Also truncInitialRun r x = m ↔ (∀ k < m, x k = x 0) ∧ (m < r → x m ≠ x 0)
        have htw_iff : ∀ (m0 : ℕ) (hm01 : 1 ≤ m0) (hm0r : m0 ≤ r),
            (truncInitialRun r x = m0 ↔
              (∀ (k : ℕ) (hk : k < m0), x ⟨k, by omega⟩ = x ⟨0, by omega⟩) ∧
              (∀ (hlt : m0 < r), x ⟨m0, by omega⟩ ≠ x ⟨0, by omega⟩)) := fun m0 hm01 hm0r => by
          unfold truncInitialRun
          have htw_eq : ∀ (k : ℕ) (hk : k ≤ n) (hk' : k = r),
              (List.takeWhile (fun i : Fin k => decide (x ⟨i.1, by omega⟩ = x ⟨0, by omega⟩)) (List.finRange k)).length =
              (List.takeWhile (fun i : Fin r => decide (x ⟨i.1, by omega⟩ = x ⟨0, by omega⟩)) (List.finRange r)).length := by
            intro k _ hk'; subst hk'; rfl
          rw [dif_pos (by omega : 0 < n)]
          dsimp only
          rw [htw_eq (min r n) (min_le_right _ _) hmin_r]
          -- Use List.takeWhile_length_eq characterization on List.finRange r!
          constructor
          · intro hlen
            refine ⟨fun k hk => ?_, fun hlt heq => ?_⟩
            · have hk' : k < ((List.finRange r).takeWhile (fun i => decide (x ⟨i.1, by omega⟩ = x ⟨0, by omega⟩))).length := by omega
              have hprop := takeWhile_getElem_true (fun i : Fin r => decide (x ⟨i.1, by omega⟩ = x ⟨0, by omega⟩)) (List.finRange r) k hk'
              have hget : ((List.finRange r).takeWhile (fun i => decide (x ⟨i.1, by omega⟩ = x ⟨0, by omega⟩)))[k]'hk' = ⟨k, by omega⟩ := by
                have := List.IsPrefix.getElem (List.takeWhile_prefix _) hk'; simpa [List.getElem_finRange] using this
              rw [hget] at hprop; exact of_decide_eq_true hprop
            · -- If x m0 = x 0 as well, takeWhile has length ≥ m0 + 1!
              have hdrop := List.takeWhile_append_dropWhile (p := fun i : Fin r => decide (x ⟨i.1, by omega⟩ = x ⟨0, by omega⟩)) (l := List.finRange r)
              have hne_drop : ((List.finRange r).dropWhile (fun i => decide (x ⟨i.1, by omega⟩ = x ⟨0, by omega⟩))) ≠ [] := by
                intro hemp
                have := congr_arg List.length hdrop; rw [hemp, List.append_nil, List.length_finRange, hlen] at this; omega
              cases hd : (List.finRange r).dropWhile (fun i => decide (x ⟨i.1, by omega⟩ = x ⟨0, by omega⟩)) with
              | nil => exact absurd hd hne_drop
              | cons a rest =>
                have hfa : decide (x ⟨a.1, by omega⟩ = x ⟨0, by omega⟩) = false :=
                  hdrop_head _ (List.finRange r) a rest hd
                have ha_val : a.1 = m0 := by
                  have hget := congr_arg (fun l : List (Fin r) => l[m0]?) hdrop
                  rw [hd, List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero,
                    List.getElem?_eq_getElem (by simp [hlt]), List.getElem_finRange] at hget
                  exact (congr_arg Fin.val (Option.some.inj hget.symm)).symm
                have : x ⟨a.1, by omega⟩ = x ⟨0, by omega⟩ := by simpa [ha_val] using heq
                simp [this] at hfa
          · rintro ⟨hall, hstop⟩
            -- Both ≤ m0 and ≥ m0
            apply le_antisymm
            · by_contra hgt; push_neg at hgt
              have hlen_le : ((List.finRange r).takeWhile (fun i => decide (x ⟨i.1, by omega⟩ = x ⟨0, by omega⟩))).length ≤ r :=
                (List.IsPrefix.length_le (List.takeWhile_prefix _)).trans (by simp)
              have hlt_r : m0 < r := by omega
              have hprop := takeWhile_getElem_true (fun i : Fin r => decide (x ⟨i.1, by omega⟩ = x ⟨0, by omega⟩)) (List.finRange r) m0 hgt
              have hget : ((List.finRange r).takeWhile (fun i => decide (x ⟨i.1, by omega⟩ = x ⟨0, by omega⟩)))[m0]'hgt = ⟨m0, hlt_r⟩ := by
                have := List.IsPrefix.getElem (List.takeWhile_prefix _) hgt; simpa [List.getElem_finRange] using this
              rw [hget] at hprop; exact hstop hlt_r (of_decide_eq_true hprop)
            · by_contra hlt; push_neg at hlt
              set len := ((List.finRange r).takeWhile (fun i => decide (x ⟨i.1, by omega⟩ = x ⟨0, by omega⟩))).length
              have hdrop := List.takeWhile_append_dropWhile (p := fun i : Fin r => decide (x ⟨i.1, by omega⟩ = x ⟨0, by omega⟩)) (l := List.finRange r)
              have hne_drop : ((List.finRange r).dropWhile (fun i => decide (x ⟨i.1, by omega⟩ = x ⟨0, by omega⟩))) ≠ [] := by
                intro hemp; have := congr_arg List.length hdrop; rw [hemp, List.append_nil, List.length_finRange] at this; omega
              cases hd : (List.finRange r).dropWhile (fun i => decide (x ⟨i.1, by omega⟩ = x ⟨0, by omega⟩)) with
              | nil => exact absurd hd hne_drop
              | cons a rest =>
                have hfa : decide (x ⟨a.1, by omega⟩ = x ⟨0, by omega⟩) = false :=
                  hdrop_head _ (List.finRange r) a rest hd
                have ha_val : a.1 = len := by
                  have hget := congr_arg (fun l : List (Fin r) => l[len]?) hdrop
                  rw [hd, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
                    List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange] at hget
                  exact (congr_arg Fin.val (Option.some.inj hget.symm)).symm
                have hax : x ⟨a.1, by omega⟩ = x ⟨0, by omega⟩ := by simpa [ha_val] using hall len hlt
                simp [hax] at hfa
        rw [htw_iff (b.1 + 1) (by omega) b.2]
        constructor
        · rintro ⟨hall, hstop⟩
          have h1 : ∀ j : Fin (n - 1), j.1 < b.1 → eqs j = true :=
            (hconst_iff b.1 (by omega)).mp (fun k hk => hall k (by omega))
          refine ⟨h1, fun hlt => ?_⟩
          rw [← heqs ⟨b.1, by omega⟩]
          have hxb : x ⟨b.1, by omega⟩ = x ⟨0, by omega⟩ := hall b.1 (by omega)
          have hne : x ⟨b.1, by omega⟩ ≠ x ⟨b.1 + 1, by omega⟩ := by rw [hxb]; exact (hstop hlt).symm
          simp [hne]
        · rintro ⟨hall, hstop⟩
          have h1 : ∀ (k : ℕ) (hk : k ≤ b.1), x ⟨k, by omega⟩ = x ⟨0, by omega⟩ := (hconst_iff b.1 (by omega)).mpr hall
          refine ⟨fun k hk => h1 k (by omega), fun hlt => ?_⟩
          have hf := hstop hlt
          rw [← heqs ⟨b.1, by omega⟩] at hf
          have hne : x ⟨b.1, by omega⟩ ≠ x ⟨b.1 + 1, by omega⟩ := by simpa using hf
          rw [← h1 b.1 le_rfl]; exact hne.symm
      -- Now evaluate the product sum over eqs!
      have hterm : ∀ eqs : Fin (n - 1) → Bool,
          (if e.symm (bit, eqs) ⟨0, by omega⟩ = bit ∧ truncInitialRun r (e.symm (bit, eqs)) = b.1 + 1 then
            Pγ.pmf (e.symm (bit, eqs)) else 0) =
          (1 / 2 : ℝ) * ∏ j : Fin (n - 1),
            if j.1 < b.1 then (if eqs j then 1 - γ else 0)
            else if j.1 = b.1 ∧ b.1 + 1 < r then (if eqs j then 0 else γ)
            else (if eqs j then 1 - γ else γ) := fun eqs => by
        have h0 : e.symm (bit, eqs) ⟨0, by omega⟩ = bit := by simp [e]
        have heqs : ∀ j : Fin (n - 1), (if e.symm (bit, eqs) ⟨j.1, by omega⟩ = e.symm (bit, eqs) ⟨j.1 + 1, by omega⟩ then 1 - γ else γ) =
            if eqs j then 1 - γ else γ := fun j => by
          have he : decide (e.symm (bit, eqs) ⟨j.1, by omega⟩ = e.symm (bit, eqs) ⟨j.1 + 1, by omega⟩) = eqs j :=
            congr_fun (congr_arg Prod.snd (e.apply_symm_apply (bit, eqs))) j
          cases h : eqs j <;> simp_all
        simp only [h0, true_and, hrun_iff eqs]
        by_cases hcond : (∀ j : Fin (n - 1), j.1 < b.1 → eqs j = true) ∧ (b.1 + 1 < r → eqs ⟨b.1, by omega⟩ = false)
        · rw [if_pos hcond]
          dsimp only [Pγ, markovBlockDist]; congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [heqs j]
          by_cases hlt : j.1 < b.1
          · rw [if_pos hlt, hcond.1 j hlt]; simp
          · rw [if_neg hlt]
            by_cases heq : j.1 = b.1 ∧ b.1 + 1 < r
            · rw [if_pos heq]
              have hj : j = ⟨b.1, by omega⟩ := Fin.ext heq.1
              rw [hj, hcond.2 heq.2]; simp
            · rw [if_neg heq]
        · rw [if_neg hcond]
          push_neg at hcond
          by_cases h1 : ∀ j : Fin (n - 1), j.1 < b.1 → eqs j = true
          · obtain ⟨hlt, hne⟩ := hcond h1
            have htrue : eqs ⟨b.1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hne
            have h0j : (if (⟨b.1, by omega⟩ : Fin (n - 1)).1 < b.1 then (if eqs ⟨b.1, by omega⟩ then 1 - γ else 0)
                else if (⟨b.1, by omega⟩ : Fin (n - 1)).1 = b.1 ∧ b.1 + 1 < r then (if eqs ⟨b.1, by omega⟩ then 0 else γ)
                else (if eqs ⟨b.1, by omega⟩ then 1 - γ else γ)) = 0 := by
              simp [htrue, hlt]
            rw [Finset.prod_eq_zero (Finset.mem_univ (⟨b.1, by omega⟩ : Fin (n - 1))) h0j, mul_zero]
          · push_neg at h1; obtain ⟨j₀, hj₀, hne⟩ := h1
            have hfalse : eqs j₀ = false := Bool.eq_false_iff.mpr hne
            have h0j : (if j₀.1 < b.1 then (if eqs j₀ then 1 - γ else 0)
                else if j₀.1 = b.1 ∧ b.1 + 1 < r then (if eqs j₀ then 0 else γ)
                else (if eqs j₀ then 1 - γ else γ)) = 0 := by simp [hj₀, hfalse]
            rw [Finset.prod_eq_zero (Finset.mem_univ j₀) h0j, mul_zero]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [← Fintype.prod_sum (fun (j : Fin (n - 1)) (c : Bool) =>
        if j.1 < b.1 then (if c then 1 - γ else 0)
        else if j.1 = b.1 ∧ b.1 + 1 < r then (if c then 0 else γ)
        else (if c then 1 - γ else γ))]
      -- Each factor j < b.1 gives (1 - γ); j = b.1 (if b.1 + 1 < r) gives γ; all other j give 1!
      have hfac : ∀ j : Fin (n - 1),
          (∑ c : Bool, if j.1 < b.1 then (if c then 1 - γ else 0)
            else if j.1 = b.1 ∧ b.1 + 1 < r then (if c then 0 else γ)
            else (if c then 1 - γ else γ)) =
          if j.1 < b.1 then 1 - γ else if j.1 = b.1 ∧ b.1 + 1 < r then γ else 1 := fun j => by
        by_cases h1 : j.1 < b.1
        · simp [h1]
        · by_cases h2 : j.1 = b.1 ∧ b.1 + 1 < r
          · simp [h1, h2]
          · simp [h1, h2]
      simp_rw [hfac]
      -- Compute product!
      have hprod_lt : ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => j.1 < b.1), (1 - γ) = (1 - γ) ^ b.1 := by
        rw [Finset.prod_const]
        congr 1
        refine Finset.card_bij (fun (j : Fin (n - 1)) hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin b.1))
          (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
          (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩) |>.trans (by simp)
      by_cases hbr : b.1 + 1 < r
      · rw [show markovRunWeight r γ (b.1 + 1) = γ * (1 - γ) ^ b.1 by simp [markovRunWeight, hbr]]
        have hsplit := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin (n - 1))))
          (p := fun j : Fin (n - 1) => j.1 < b.1)
          (f := fun j : Fin (n - 1) => if j.1 < b.1 then 1 - γ else if j.1 = b.1 ∧ b.1 + 1 < r then γ else 1)
        rw [← hsplit]
        have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => j.1 < b.1),
            (if j.1 < b.1 then 1 - γ else if j.1 = b.1 ∧ b.1 + 1 < r then γ else 1) = (1 - γ) ^ b.1 := by
          rw [Finset.prod_congr rfl (fun j hj => if_pos (Finset.mem_filter.mp hj).2), hprod_lt]
        have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => ¬j.1 < b.1),
            (if j.1 < b.1 then 1 - γ else if j.1 = b.1 ∧ b.1 + 1 < r then γ else 1) = γ := by
          rw [Finset.prod_eq_single (⟨b.1, by omega⟩ : Fin (n - 1))]
          · simp [hbr]
          · intro j hj hne
            have hge := (Finset.mem_filter.mp hj).2
            have hneq : j.1 ≠ b.1 := fun h => hne (Fin.ext h)
            simp [hge, hneq]
          · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        rw [h1, h2]; ring
      · have hbeq : b.1 = r - 1 := by omega
        rw [show markovRunWeight r γ (b.1 + 1) = (1 - γ) ^ (r - 1) by simp [markovRunWeight, hbr]]
        have hsplit := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin (n - 1))))
          (p := fun j : Fin (n - 1) => j.1 < b.1)
          (f := fun j : Fin (n - 1) => if j.1 < b.1 then 1 - γ else if j.1 = b.1 ∧ b.1 + 1 < r then γ else 1)
        rw [← hsplit]
        have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => j.1 < b.1),
            (if j.1 < b.1 then 1 - γ else if j.1 = b.1 ∧ b.1 + 1 < r then γ else 1) = (1 - γ) ^ b.1 := by
          rw [Finset.prod_congr rfl (fun j hj => if_pos (Finset.mem_filter.mp hj).2), hprod_lt]
        have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => ¬j.1 < b.1),
            (if j.1 < b.1 then 1 - γ else if j.1 = b.1 ∧ b.1 + 1 < r then γ else 1) = 1 :=
          Finset.prod_eq_one fun j hj => by simp [(Finset.mem_filter.mp hj).2, hbr]
        rw [h1, h2, mul_one, hbeq]
    · intro b0 _ hb0; apply Finset.sum_eq_zero; intro eqs _
      have h0 : e.symm (b0, eqs) ⟨0, by omega⟩ = b0 := by simp [e]
      simp [h0, hb0]
    · intro h; exact absurd (Finset.mem_univ bit) h
  -- By reversal symmetry of Pγ, the terminal bit and terminal run have the EXACT SAME law!
  have hterm_law : ∀ (bit : Bool) (a : Fin r),
      ∑ x : Word n, (if x ⟨n - 1, by omega⟩ = bit ∧ truncTerminalRun r x = a.1 + 1 then Pγ.pmf x else 0) =
      (1 / 2 : ℝ) * markovRunWeight r γ (a.1 + 1) := by
    intro bit a
    let rev : Word n ≃ Word n :=
      { toFun := fun x i => x ⟨n - 1 - i.1, by omega⟩
        invFun := fun x i => x ⟨n - 1 - i.1, by omega⟩
        left_inv := fun x => by funext i; dsimp; congr 1; exact Fin.ext (by dsimp; omega)
        right_inv := fun x => by funext i; dsimp; congr 1; exact Fin.ext (by dsimp; omega) }
    rw [← hinit_law bit a, ← Equiv.sum_comp rev]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hbit : rev x ⟨n - 1, by omega⟩ = x ⟨0, by omega⟩ := by simp [rev]
    have hrun : truncTerminalRun r (rev x) = truncInitialRun r x := by
      unfold truncInitialRun truncTerminalRun
      rw [dif_pos (by omega : 0 < n), dif_pos (by omega : 0 < n)]
      dsimp only
      rw [hbit]
      congr 1; congr 1; funext i
      have h1 : n - 1 - (n - 1 - i.1) = i.1 := by have := i.2; omega
      have hf1 : (⟨n - 1 - (n - 1 - i.1), by omega⟩ : Fin n) = ⟨i.1, by have := i.2; omega⟩ := Fin.ext h1
      change decide (x ⟨n - 1 - (n - 1 - i.1), by omega⟩ = x ⟨0, by omega⟩) = decide (x ⟨i.1, by have := i.2; omega⟩ = x ⟨0, by omega⟩)
      rw [hf1]
    have hpmf : Pγ.pmf (rev x) = Pγ.pmf x := by
      dsimp only [Pγ, markovBlockDist]; congr 1
      let eIdx : Fin (n - 1) ≃ Fin (n - 1) :=
        { toFun := fun i => ⟨n - 2 - i.1, by omega⟩
          invFun := fun i => ⟨n - 2 - i.1, by omega⟩
          left_inv := fun i => Fin.ext (by dsimp; omega)
          right_inv := fun i => Fin.ext (by dsimp; omega) }
      rw [← Equiv.prod_comp eIdx]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : (⟨n - 1 - (n - 2 - i.1), by omega⟩ : Fin n) = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨n - 1 - ((n - 2 - i.1) + 1), by omega⟩ : Fin n) = ⟨i.1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [rev, eIdx, Equiv.coe_fn_mk, h1, h2]
      by_cases h : x ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (Ne.symm h), if_neg h]
    rw [hbit, hrun, hpmf]
  -- Now group eta_r by (bit : Bool), (a : Fin r), (b : Fin r)!
  unfold eta_r
  have hgroup :
      ∑ x : Word n, ∑ x' : Word n,
        Pγ.pmf x * Pγ.pmf x' *
          (if x ⟨n - 1, by omega⟩ = x' ⟨0, by omega⟩ then
            hypCondEntropy (truncTerminalRun r x) (truncInitialRun r x') p else 0) =
      ∑ bit : Bool, ∑ a : Fin r, ∑ b : Fin r,
        (∑ x : Word n, if x ⟨n - 1, by omega⟩ = bit ∧ truncTerminalRun r x = a.1 + 1 then Pγ.pmf x else 0) *
        (∑ x' : Word n, if x' ⟨0, by omega⟩ = bit ∧ truncInitialRun r x' = b.1 + 1 then Pγ.pmf x' else 0) *
        hypCondEntropy (a.1 + 1) (b.1 + 1) p := by
    -- Expand RHS into ∑ x, ∑ x', ∑ bit, ∑ a, ∑ b, ...
    symm
    have hexpand : ∀ (bit : Bool) (a b : Fin r),
        (∑ x : Word n, if x ⟨n - 1, by omega⟩ = bit ∧ truncTerminalRun r x = a.1 + 1 then Pγ.pmf x else 0) *
        (∑ x' : Word n, if x' ⟨0, by omega⟩ = bit ∧ truncInitialRun r x' = b.1 + 1 then Pγ.pmf x' else 0) *
        hypCondEntropy (a.1 + 1) (b.1 + 1) p =
        ∑ x : Word n, ∑ x' : Word n,
          if (x ⟨n - 1, by omega⟩ = bit ∧ truncTerminalRun r x = a.1 + 1) ∧
             (x' ⟨0, by omega⟩ = bit ∧ truncInitialRun r x' = b.1 + 1) then
            Pγ.pmf x * Pγ.pmf x' * hypCondEntropy (a.1 + 1) (b.1 + 1) p
          else 0 := fun bit a b => by
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x' _ => by
        by_cases h1 : x ⟨n - 1, by omega⟩ = bit ∧ truncTerminalRun r x = a.1 + 1 <;>
        by_cases h2 : x' ⟨0, by omega⟩ = bit ∧ truncInitialRun r x' = b.1 + 1 <;>
        simp [h1, h2] <;> ring
    simp_rw [hexpand]
    -- Commute (bit, a, b) inside (x, x')
    have hcomm :
        (∑ bit : Bool, ∑ a : Fin r, ∑ b : Fin r, ∑ x : Word n, ∑ x' : Word n,
          if (x ⟨n - 1, by omega⟩ = bit ∧ truncTerminalRun r x = a.1 + 1) ∧
             (x' ⟨0, by omega⟩ = bit ∧ truncInitialRun r x' = b.1 + 1) then
            Pγ.pmf x * Pγ.pmf x' * hypCondEntropy (a.1 + 1) (b.1 + 1) p
          else 0) =
        ∑ x : Word n, ∑ x' : Word n, ∑ bit : Bool, ∑ a : Fin r, ∑ b : Fin r,
          if (x ⟨n - 1, by omega⟩ = bit ∧ truncTerminalRun r x = a.1 + 1) ∧
             (x' ⟨0, by omega⟩ = bit ∧ truncInitialRun r x' = b.1 + 1) then
            Pγ.pmf x * Pγ.pmf x' * hypCondEntropy (a.1 + 1) (b.1 + 1) p
          else 0 := by
      -- Pull x, x' out one step at a time using Finset.sum_comm
      trans (∑ x : Word n, ∑ bit : Bool, ∑ a : Fin r, ∑ b : Fin r, ∑ x' : Word n,
          if (x ⟨n - 1, by omega⟩ = bit ∧ truncTerminalRun r x = a.1 + 1) ∧
             (x' ⟨0, by omega⟩ = bit ∧ truncInitialRun r x' = b.1 + 1) then
            Pγ.pmf x * Pγ.pmf x' * hypCondEntropy (a.1 + 1) (b.1 + 1) p
          else 0)
      · calc _ = ∑ bit, ∑ a, ∑ x, ∑ b, ∑ x', _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ bit, ∑ x, ∑ a, ∑ b, ∑ x', _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      · refine Finset.sum_congr rfl fun x _ => ?_
        calc _ = ∑ bit, ∑ a, ∑ x', ∑ b, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ bit, ∑ x', ∑ a, ∑ b, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    have ha_pos := truncTerminalRun_pos (by omega) hr1 x
    have ha_le : truncTerminalRun r x ≤ r := (truncTerminalRun_le r x).trans (min_le_left _ _)
    have hb_pos := truncInitialRun_pos (by omega) hr1 x'
    have hb_le : truncInitialRun r x' ≤ r := (truncInitialRun_le r x').trans (min_le_left _ _)
    rw [Finset.sum_eq_single (x ⟨n - 1, by omega⟩)]
    · rw [Finset.sum_eq_single (⟨truncTerminalRun r x - 1, by omega⟩ : Fin r)]
      · rw [Finset.sum_eq_single (⟨truncInitialRun r x' - 1, by omega⟩ : Fin r)]
        · have ha_eq : truncTerminalRun r x - 1 + 1 = truncTerminalRun r x := by omega
          have hb_eq : truncInitialRun r x' - 1 + 1 = truncInitialRun r x' := by omega
          by_cases hmatch : x ⟨n - 1, by omega⟩ = x' ⟨0, by omega⟩
          · rw [if_pos ⟨⟨rfl, ha_eq.symm⟩, ⟨hmatch.symm, hb_eq.symm⟩⟩, if_pos hmatch, ha_eq, hb_eq]
          · rw [if_neg (fun h => hmatch h.2.1.symm), if_neg hmatch, mul_zero]
        · intro b _ hb; rw [if_neg (fun h => hb (Fin.ext (by have := h.2.2; dsimp at this ⊢; omega)))]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; apply Finset.sum_eq_zero; intro b _; rw [if_neg (fun h => ha (Fin.ext (by have := h.1.2; dsimp at this ⊢; omega)))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro bit _ hbit; apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
      rw [if_neg (fun h => hbit h.1.1.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hgroup]
  simp_rw [hterm_law, hinit_law, Fintype.sum_bool, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => by ring

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
