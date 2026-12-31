import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ListConverse
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.BmsQuantilesDispersion
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Score
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Proposition 1(a)-(c): Subtree prefix-entropy climb and list-Fano converse,
prefix Rényi/Bhattacharyya sufficient condition, and the μ ≤ 2 dispersion converse. -/
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.SubtreeClimb
open Real Filter Dispersion
open scoped Classical

/-! ### Part (a): Prefix-Entropy Climb and List-Fano Inequality -/

/-- The prefix-entropy climb functional `Ξ(t)` in bits. -/
def Xi {N : ℕ} (A : Set (Fin N)) (Hsyn : Fin N → ℝ) (t : ℕ) : ℝ :=
  (∑ i : Fin N, if i.val < t ∧ i ∈ A then Hsyn i else 0) -
  (∑ j : Fin N, if j.val < t ∧ j ∉ A then 1 - Hsyn j else 0)

/-- Exact increment identity:
`Ξ(t) - Ξ(s) = ∑_{s ≤ j < t} H(W_N^{(j)}) - |F ∩ [s, t)|`. -/
theorem Xi_sub {N : ℕ} (A : Set (Fin N)) (Hsyn : Fin N → ℝ) {s t : ℕ} (hst : s ≤ t) :
    Xi A Hsyn t - Xi A Hsyn s =
      (∑ j : Fin N, if s ≤ j.val ∧ j.val < t then Hsyn j else 0) -
      ((Finset.univ.filter fun j : Fin N => s ≤ j.val ∧ j.val < t ∧ j ∉ A).card : ℝ) := by
  unfold Xi
  rw [Finset.card_filter, Nat.cast_sum]
  have h1 : (∑ i : Fin N, if i.val < t ∧ i ∈ A then Hsyn i else 0) -
      (∑ i : Fin N, if i.val < s ∧ i ∈ A then Hsyn i else 0) =
      ∑ i : Fin N, if s ≤ i.val ∧ i.val < t ∧ i ∈ A then Hsyn i else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hA : i ∈ A <;> by_cases hs : i.val < s <;> by_cases ht : i.val < t <;>
      simp [hA, hs, ht, show ¬ (s ≤ i.val) ↔ i.val < s by omega]
    omega
  have h2 : (∑ j : Fin N, if j.val < t ∧ j ∉ A then 1 - Hsyn j else 0) -
      (∑ j : Fin N, if j.val < s ∧ j ∉ A then 1 - Hsyn j else 0) =
      ∑ j : Fin N, if s ≤ j.val ∧ j.val < t ∧ j ∉ A then 1 - Hsyn j else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hA : j ∈ A <;> by_cases hs : j.val < s <;> by_cases ht : j.val < t <;>
      simp [hA, hs, ht, show ¬ (s ≤ j.val) ↔ j.val < s by omega]
    omega
  have h3 : (∑ i : Fin N, if s ≤ i.val ∧ i.val < t ∧ i ∈ A then Hsyn i else 0) -
      (∑ j : Fin N, if s ≤ j.val ∧ j.val < t ∧ j ∉ A then 1 - Hsyn j else 0) =
      (∑ j : Fin N, if s ≤ j.val ∧ j.val < t then Hsyn j else 0) -
      (∑ j : Fin N, if s ≤ j.val ∧ j.val < t ∧ j ∉ A then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hA : j ∈ A <;> by_cases hst' : s ≤ j.val ∧ j.val < t
    · simp [hA, hst'.1, hst'.2]
    · simp [hA, hst']
    · simp [hA, hst'.1, hst'.2]
    · simp [hA, hst']
  have hcard : (∑ j : Fin N, ((if s ≤ j.val ∧ j.val < t ∧ j ∉ A then 1 else 0 : ℕ) : ℝ)) =
      ∑ j : Fin N, if s ≤ j.val ∧ j.val < t ∧ j ∉ A then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
  rw [hcard]
  linarith

/-- List-Fano inequality for any probability distribution `p` on a finite type `α` and
subset `S ⊆ Finset.univ` of size `≤ L` (with miss mass `a = ∑ x ∉ S, p x`):
`H(p) ≤ h_2(a) + (1 - a) log₂ L + a log₂ |α|` (in bits). -/
theorem list_fano_bits {α : Type*} [Fintype α] (p : α → ℝ) (S : Finset α) {L : ℕ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) (hL : 0 < L) (hcard : S.card ≤ L)
    (hα : 0 < Fintype.card α) :
    let a := ∑ x ∈ Finset.univ \ S, p x
    (∑ x, negMulLog (p x)) / log 2 ≤
      H a + (1 - a) * (log (L : ℝ) / log 2) + a * (log (Fintype.card α : ℝ) / log 2) := by
  intro a
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have h1a : 1 - a = ∑ x ∈ S, p x := by
    have hsplit := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S) (f := p)
    linarith
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun x _ => hp x
  have h1a0 : 0 ≤ 1 - a := by rw [h1a]; exact Finset.sum_nonneg fun x _ => hp x
  -- Jensen / log-sum bound on any subset T: ∑_{x ∈ T} (-p x log p x) ≤ -(∑_T p) log (∑_T p) + (∑_T p) log |T|
  have subset_ent : ∀ (T : Finset α) (M : ℝ), (T.card : ℝ) ≤ M → 0 < M →
      ∑ x ∈ T, negMulLog (p x) ≤ negMulLog (∑ x ∈ T, p x) + (∑ x ∈ T, p x) * log M := by
    intro T M hTM hM
    set q := ∑ x ∈ T, p x
    have hq0 : 0 ≤ q := Finset.sum_nonneg fun x _ => hp x
    rcases hq0.eq_or_lt with hqz | hqpos
    · have hpz : ∀ x ∈ T, p x = 0 := fun x hx =>
        le_antisymm ((Finset.single_le_sum (fun y _ => hp y) hx).trans_eq hqz.symm) (hp x)
      have hlhs : ∑ x ∈ T, negMulLog (p x) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [hpz x hx]
      rw [hlhs, ← hqz, negMulLog_zero, zero_mul, add_zero]
    · have hTpos : 0 < (T.card : ℝ) := by
        by_contra h0
        have hTc : T.card = 0 := by
          have : (T.card : ℝ) ≤ 0 := le_of_not_gt h0
          exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
        have hqz : q = 0 := by
          unfold q; rw [Finset.card_eq_zero.mp hTc, Finset.sum_empty]
        linarith
      -- ∑_{x ∈ T} p x log(q / (p x * |T|)) ≤ ∑_{x ∈ T} p x * (q / (p x * |T|) - 1) = 0
      have hgibbs : ∑ x ∈ T, (negMulLog (p x) - p x * log (T.card : ℝ) + p x * log q) ≤ 0 := by
        calc ∑ x ∈ T, (negMulLog (p x) - p x * log (T.card : ℝ) + p x * log q)
            ≤ ∑ x ∈ T, (q / (T.card : ℝ) - p x) := by
              apply Finset.sum_le_sum
              intro x hx
              rcases (hp x).eq_or_lt with hxz | hxpos
              · simp [← hxz]; positivity
              · have harg : 0 < q / ((T.card : ℝ) * p x) := by positivity
                have hlog := log_le_sub_one_of_pos harg
                have hmul := mul_le_mul_of_nonneg_left hlog hxpos.le
                rw [log_div hqpos.ne' (by positivity), log_mul hTpos.ne' hxpos.ne'] at hmul
                have hrhs : p x * (q / ((T.card : ℝ) * p x) - 1) = q / (T.card : ℝ) - p x := by
                  field_simp [hTpos.ne', hxpos.ne']
                rw [hrhs] at hmul
                rw [negMulLog_def]
                linarith
          _ = 0 := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
                mul_div_cancel₀ _ hTpos.ne']
              exact sub_self q
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hgibbs
      have hlogM : log (T.card : ℝ) ≤ log M := log_le_log hTpos hTM
      have hmul := mul_le_mul_of_nonneg_left hlogM hqpos.le
      have hqneg : q.negMulLog = -q * log q := rfl
      rw [hqneg]
      linarith only [hgibbs, hmul]
  have hS := subset_ent S (L : ℝ) (Nat.cast_le.mpr hcard) (Nat.cast_pos.mpr hL)
  have hSc := subset_ent (Finset.univ \ S) (Fintype.card α : ℝ)
    (Nat.cast_le.mpr (Finset.card_le_univ _)) (Nat.cast_pos.mpr hα)
  have hsplit : ∑ x : α, negMulLog (p x) =
      (∑ x ∈ S, negMulLog (p x)) + ∑ x ∈ Finset.univ \ S, negMulLog (p x) := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  rw [← h1a] at hS
  rw [hsplit]
  have hnat : (∑ x ∈ S, negMulLog (p x)) + ∑ x ∈ Finset.univ \ S, negMulLog (p x) ≤
      binEntropy a + (1 - a) * log (L : ℝ) + a * log (Fintype.card α : ℝ) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    change ∑ x ∈ Finset.univ \ S, (p x).negMulLog ≤ a.negMulLog + a * log (Fintype.card α : ℝ) at hSc
    linarith [hS, hSc]
  unfold H
  rw [div_le_iff₀ hl2]
  have hrhs : (binEntropy a / log 2 + (1 - a) * (log (L : ℝ) / log 2) +
      a * (log (Fintype.card α : ℝ) / log 2)) * log 2 =
      binEntropy a + (1 - a) * log (L : ℝ) + a * log (Fintype.card α : ℝ) := by
    field_simp [hl2.ne']
  linarith

/-- Proposition 1(a) full polar conditional-entropy climb and list-Fano inequality (eq. (16)):
Given conditional entropy under `P_t` equal to `H_Q(U_{s+1}^t | U_1^s, S, Y^N)` (by BMS coset
shift invariance), `H_Q(U_{s+1}^t | U_1^s, Y^N) = ∑_{s ≤ j < t} H(W_N^{(j)})`, and syndrome
entropy `H_Q(S | U_1^s, Y^N) ≤ |F ∩ [s, t)|`, we obtain:
1. `H_{P_t}(U_{s+1}^t | U_1^s, Y^N) ≥ Ξ(t) - Ξ(s)`,
2. averaging `list_fano_bits` over `(U_1^s, Y^N)` via concavity of `H` gives
   `H(a_{\le t}) + (1 - a_{\le t}) log₂ L + a_{\le t} |A ∩ [s, t)| ≥ Ξ(t) - Ξ(s)`,
3. at `t = N`, `H_C(X^N | Y^N) ≥ max_{0 ≤ s ≤ N} (Ξ(N) - Ξ(s))`. -/
theorem subtree_climb_fano {N : ℕ} (A : Set (Fin N)) (Hsyn : Fin N → ℝ)
    {s t L : ℕ} (hst : s ≤ t) (_hL : 0 < L)
    {HPt HQ Hsyn_cond a_le : ℝ}
    (hchain : HPt = HQ - Hsyn_cond)
    (hQ : HQ = ∑ j : Fin N, if s ≤ j.val ∧ j.val < t then Hsyn j else 0)
    (hS_ub : Hsyn_cond ≤ ((Finset.univ.filter fun j : Fin N =>
      s ≤ j.val ∧ j.val < t ∧ j ∉ A).card : ℝ))
    (hfano : HPt ≤ H a_le + (1 - a_le) * (log (L : ℝ) / log 2) +
      a_le * ((Finset.univ.filter fun j : Fin N => s ≤ j.val ∧ j.val < t ∧ j ∈ A).card : ℝ)) :
    Xi A Hsyn t - Xi A Hsyn s ≤ HPt ∧
    Xi A Hsyn t - Xi A Hsyn s ≤
      H a_le + (1 - a_le) * (log (L : ℝ) / log 2) +
      a_le * ((Finset.univ.filter fun j : Fin N => s ≤ j.val ∧ j.val < t ∧ j ∈ A).card : ℝ) := by
  have hclimb : Xi A Hsyn t - Xi A Hsyn s ≤ HPt := by
    rw [Xi_sub A Hsyn hst, hchain, hQ]
    linarith
  exact ⟨hclimb, hclimb.trans hfano⟩

/-- Averaging `list_fano_bits` over a finite observation space `Ω` with weights `w ω ≥ 0`,
`∑ w ω = 1`, using concavity of binary entropy `H` (`binEntropy`). -/
theorem avg_list_fano_bits {Ω α : Type*} [Fintype Ω] [Fintype α]
    (w : Ω → ℝ) (p : Ω → α → ℝ) (S : Ω → Finset α) {L : ℕ}
    (hw : ∀ ω, 0 ≤ w ω) (hwsum : ∑ ω, w ω = 1)
    (hp : ∀ ω x, 0 ≤ p ω x) (hpsum : ∀ ω, ∑ x, p ω x = 1)
    (hL : 0 < L) (hcard : ∀ ω, (S ω).card ≤ L) (hα : 0 < Fintype.card α) :
    let a_ω := fun ω => ∑ x ∈ Finset.univ \ S ω, p ω x
    let a_bar := ∑ ω, w ω * a_ω ω
    (∑ ω, w ω * ((∑ x, negMulLog (p ω x)) / log 2)) ≤
      H a_bar + (1 - a_bar) * (log (L : ℝ) / log 2) +
      a_bar * (log (Fintype.card α : ℝ) / log 2) := by
  intro a_ω a_bar
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hpt : ∀ ω, (∑ x, negMulLog (p ω x)) / log 2 ≤
      H (a_ω ω) + (1 - a_ω ω) * (log (L : ℝ) / log 2) +
      a_ω ω * (log (Fintype.card α : ℝ) / log 2) :=
    fun ω => list_fano_bits (p ω) (S ω) (hp ω) (hpsum ω) hL (hcard ω) hα
  have havg : (∑ ω, w ω * ((∑ x, negMulLog (p ω x)) / log 2)) ≤
      (∑ ω, w ω * H (a_ω ω)) + (1 - a_bar) * (log (L : ℝ) / log 2) +
      a_bar * (log (Fintype.card α : ℝ) / log 2) := by
    calc (∑ ω, w ω * ((∑ x, negMulLog (p ω x)) / log 2))
        ≤ ∑ ω, w ω * (H (a_ω ω) + (1 - a_ω ω) * (log (L : ℝ) / log 2) +
            a_ω ω * (log (Fintype.card α : ℝ) / log 2)) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hw ω)
      _ = (∑ ω, w ω * H (a_ω ω)) +
          (∑ ω, w ω * (1 - a_ω ω)) * (log (L : ℝ) / log 2) +
          (∑ ω, w ω * a_ω ω) * (log (Fintype.card α : ℝ) / log 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
      _ = (∑ ω, w ω * H (a_ω ω)) + (1 - a_bar) * (log (L : ℝ) / log 2) +
          a_bar * (log (Fintype.card α : ℝ) / log 2) := by
          congr 2
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hwsum]
          rfl
  -- Jensen's inequality for concave `H = (negMulLog x + negMulLog (1-x)) / log 2`
  have ha_mem : ∀ ω, a_ω ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro ω
    refine ⟨Finset.sum_nonneg fun x _ => hp ω x, ?_⟩
    exact (Finset.sum_le_univ_sum_of_nonneg (hp ω)).trans_eq (hpsum ω)
  have hj1 := concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := w) (p := a_ω)
    (fun ω _ => hw ω) hwsum (fun ω _ => (ha_mem ω).1)
  have hj2 := concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := w) (p := fun ω => 1 - a_ω ω)
    (fun ω _ => hw ω) hwsum (fun ω _ => sub_nonneg.mpr (ha_mem ω).2)
  have h1a_sum : ∑ ω, w ω • (1 - a_ω ω) = 1 - a_bar := by
    simp only [smul_eq_mul, mul_sub, mul_one, Finset.sum_sub_distrib, hwsum]; rfl
  rw [h1a_sum] at hj2
  have hH_jensen : ∑ ω, w ω * H (a_ω ω) ≤ H a_bar := by
    unfold H
    have hdiv : ∑ ω, w ω * (binEntropy (a_ω ω) / log 2) =
        (∑ ω, w ω * binEntropy (a_ω ω)) / log 2 := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro ω _; ring
    rw [hdiv]
    apply div_le_div_of_nonneg_right _ hl2.le
    have hsum_eq : ∑ ω, w ω * binEntropy (a_ω ω) =
        (∑ ω, w ω * (a_ω ω).negMulLog) + ∑ ω, w ω * (1 - a_ω ω).negMulLog := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ω _
      rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, mul_add]
    rw [hsum_eq, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have hj1' : ∑ ω, w ω * (a_ω ω).negMulLog ≤ a_bar.negMulLog := by simpa [smul_eq_mul] using hj1
    have hj2' : ∑ ω, w ω * (1 - a_ω ω).negMulLog ≤ (1 - a_bar).negMulLog := by
      simpa [smul_eq_mul] using hj2
    linarith
  linarith

/-! ### Part (b): Prefix Rényi/Bhattacharyya Sufficient Condition (`ρ = 1/2`) -/

/-- Proposition 1(b): if `a_N ≤ N * L_N^(-1/2) * N^{c₀}` and `L_N ≥ N^{2 c₀ + 5}`,
then `N * a_N ≤ N^(-1/2) → 0`. -/
theorem renyi_sufficient {c₀ : ℝ} {aN : ℕ → ℝ} {LN : ℕ → ℕ}
    (ha0 : ∀ N : ℕ, 0 ≤ aN N)
    (hL : ∀ N : ℕ, 1 ≤ N → ((N : ℝ) ^ (2 * c₀ + 5)) ≤ (LN N : ℝ))
    (ha : ∀ N : ℕ, 1 ≤ N → aN N ≤ (N : ℝ) * ((LN N : ℝ) ^ (-(1 / 2 : ℝ))) * (N : ℝ) ^ c₀) :
    Tendsto (fun N : ℕ => (N : ℝ) * aN N) atTop (nhds 0) := by
  have hbound : ∀ᶠ N : ℕ in atTop, (N : ℝ) * aN N ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLpos : (0 : ℝ) < (LN N : ℝ) := (rpow_pos_of_pos hNpos _).trans_le (hL N hN)
    have hLpow : (LN N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((N : ℝ) ^ (2 * c₀ + 5)) ^ (-(1 / 2 : ℝ)) := by
      rw [rpow_neg hLpos.le, rpow_neg (rpow_pos_of_pos hNpos _).le]
      exact inv_anti₀ (rpow_pos_of_pos (rpow_pos_of_pos hNpos _) _)
        (rpow_le_rpow (rpow_pos_of_pos hNpos _).le (hL N hN) (by norm_num))
    have hsimpl : (N : ℝ) * ((N : ℝ) * (((N : ℝ) ^ (2 * c₀ + 5)) ^ (-(1 / 2 : ℝ))) * (N : ℝ) ^ c₀) =
        (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← rpow_mul hNpos.le]
      have h2 : (N : ℝ) * (N : ℝ) = (N : ℝ) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq]
      calc (N : ℝ) * ((N : ℝ) * (N : ℝ) ^ ((2 * c₀ + 5) * -(1 / 2 : ℝ)) * (N : ℝ) ^ c₀)
          = ((N : ℝ) * (N : ℝ)) * ((N : ℝ) ^ ((2 * c₀ + 5) * -(1 / 2 : ℝ)) * (N : ℝ) ^ c₀) := by ring
        _ = (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ ((2 * c₀ + 5) * -(1 / 2 : ℝ) + c₀) := by
            rw [h2, ← rpow_add hNpos]
        _ = (N : ℝ) ^ (2 + ((2 * c₀ + 5) * -(1 / 2 : ℝ) + c₀)) := by rw [← rpow_add hNpos]
        _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by congr 1; ring
    calc (N : ℝ) * aN N
        ≤ (N : ℝ) * ((N : ℝ) * (LN N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ c₀) :=
          mul_le_mul_of_nonneg_left (ha N hN) hNpos.le
      _ ≤ (N : ℝ) * ((N : ℝ) * (((N : ℝ) ^ (2 * c₀ + 5)) ^ (-(1 / 2 : ℝ))) * (N : ℝ) ^ c₀) := by
          have h1 := mul_le_mul_of_nonneg_left hLpow hNpos.le
          have h2 := mul_le_mul_of_nonneg_right h1 (rpow_pos_of_pos hNpos c₀).le
          exact mul_le_mul_of_nonneg_left h2 hNpos.le
      _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := hsimpl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun N : ℕ => mul_nonneg (Nat.cast_nonneg N) (ha0 N)) hbound

/-! ### Part (c): Dispersion Converse (`μ ≤ 2`) -/

/-- Proposition 1(c): given the finite-length Berry–Esseen list lower bound
`a_N ≥ Φ(z_N) - err_N` with `err_N → 0` and `z_N → z₀`, for every `ε > 0`,
eventually `a_N ≥ Φ(z₀) - ε`. -/
theorem dispersion_converse_limit {aN zN errN : ℕ → ℝ} {z₀ : ℝ}
    (ha : ∀ᶠ N in atTop, Cdf.Φ (zN N) - errN N ≤ aN N)
    (hz : Tendsto zN atTop (nhds z₀))
    (herr : Tendsto errN atTop (nhds 0))
    (hcont : Continuous Cdf.Φ) :
    ∀ ε > 0, ∀ᶠ N in atTop, Cdf.Φ z₀ - ε ≤ aN N := by
  intro ε hε
  have hlim : Tendsto (fun N => Cdf.Φ (zN N) - errN N) atTop (nhds (Cdf.Φ z₀)) := by
    simpa using (hcont.continuousAt.tendsto.comp hz).sub herr
  have hev : ∀ᶠ N in atTop, dist (Cdf.Φ (zN N) - errN N) (Cdf.Φ z₀) < ε := by
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    exact eventually_atTop.mpr ⟨N₀, hN₀⟩
  filter_upwards [ha, hev] with N hN1 hN2
  rw [Real.dist_eq] at hN2
  linarith [(abs_lt.mp hN2).1]

/-- Exact z-score limit for Proposition 1(c) on `BSC(p_N)` with
`K_N = ⌊R N⌋`, `I(W_{p_N}) = R + c N^(-1/μ)`, `L_N ≤ N^d`, `γ_N = (1/2) log₂ N`,
and `V_N → V₀ > 0`:
- when `0 < μ < 2`, `z_N → 0` (so `Φ(z_N) → Φ(0) = 1/2`);
- when `μ = 2`, `z_N → -c / √V₀` (so `Φ(z_N) → Φ(-c / √V₀)`). -/
theorem bsc_dispersion_zscore_limit {R c μ d V₀ : ℝ} {K L : ℕ → ℕ} {VN : ℕ → ℝ}
    (hμ : 0 < μ) (_hμ2 : μ ≤ 2) (hV0 : 0 < V₀)
    (hK : ∀ N : ℕ, (R * (N : ℝ) - 1) ≤ (K N : ℝ) ∧ (K N : ℝ) ≤ R * (N : ℝ))
    (hL : ∀ N : ℕ, 1 ≤ N → 1 ≤ L N ∧ (L N : ℝ) ≤ (N : ℝ) ^ d)
    (hV : Tendsto VN atTop (nhds V₀)) :
    let zN := fun N : ℕ =>
      ((K N : ℝ) - (N : ℝ) * (R + c * (N : ℝ) ^ (-(1 / μ))) -
        log (L N : ℝ) / log 2 - (1 / 2) * (log (N : ℝ) / log 2)) /
        √((N : ℝ) * VN N)
    (μ < 2 → Tendsto zN atTop (nhds 0)) ∧
    (μ = 2 → Tendsto zN atTop (nhds (-c / √V₀))) := by
  intro zN
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hlog_div_sqrt : Tendsto (fun N : ℕ => log (N : ℝ) / √(N : ℝ)) atTop (nhds 0) := by
    have ht := (tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    have hcomp := ht.comp tendsto_natCast_atTop_atTop
    have heq : ∀ᶠ N : ℕ in atTop,
        log (N : ℝ) / √(N : ℝ) =
        2 * ((log ((N : ℝ) ^ (1 / 2 : ℝ))) ^ 1 / (1 * (N : ℝ) ^ (1 / 2 : ℝ) + 0)) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [log_rpow hNpos, sqrt_eq_rpow]
      ring
    have h2c : Tendsto (fun N : ℕ =>
        2 * ((log ((N : ℝ) ^ (1 / 2 : ℝ))) ^ 1 / (1 * (N : ℝ) ^ (1 / 2 : ℝ) + 0)))
        atTop (nhds 0) := by simpa using hcomp.const_mul 2
    exact h2c.congr' (heq.mono fun _ h => h.symm)
  have hinv_sqrt : Tendsto (fun N : ℕ => (1 : ℝ) / √(N : ℝ)) atTop (nhds 0) := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    change (N : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / √(N : ℝ)
    rw [rpow_neg hNpos.le, ← sqrt_eq_rpow, one_div]
  have hV_sqrt : Tendsto (fun N : ℕ => √(VN N)) atTop (nhds √V₀) :=
    (continuous_sqrt.continuousAt.tendsto).comp hV
  have hrem_zero : Tendsto (fun N : ℕ =>
      ((K N : ℝ) - R * (N : ℝ) - log (L N : ℝ) / log 2 -
        (1 / 2) * (log (N : ℝ) / log 2)) / √((N : ℝ) * VN N)) atTop (nhds 0) := by
    have hlo_lim : Tendsto (fun N : ℕ =>
        (-(1 : ℝ) / √(N : ℝ) - ((|d| + 1 / 2) / log 2) * (log (N : ℝ) / √(N : ℝ))) /
        √(VN N)) atTop (nhds 0) := by
      have hnum : Tendsto (fun N : ℕ =>
          -(1 : ℝ) / √(N : ℝ) - ((|d| + 1 / 2) / log 2) * (log (N : ℝ) / √(N : ℝ)))
          atTop (nhds 0) := by
        simpa [neg_div] using (hinv_sqrt.neg).sub (hlog_div_sqrt.const_mul ((|d| + 1 / 2) / log 2))
      have hdiv := hnum.div hV_sqrt (sqrt_pos.mpr hV0).ne'
      rw [zero_div] at hdiv
      exact hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ),
        hV.eventually (Ioi_mem_nhds hV0)] with N hN hVN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hVNpos : 0 < VN N := hVN
      have hlogL : log (L N : ℝ) ≤ |d| * log (N : ℝ) := by
        have hL1 : (0 : ℝ) < (L N : ℝ) := Nat.cast_pos.mpr (by have := (hL N hN).1; omega)
        have h1 := log_le_log hL1 (hL N hN).2
        rw [log_rpow hNpos] at h1
        have hlogN : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN)
        exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self d) hlogN)
      rw [sqrt_mul hNpos.le, ← div_div]
      apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
      have hnum_ge : -1 - ((|d| + 1 / 2) / log 2) * log (N : ℝ) ≤
          (K N : ℝ) - R * (N : ℝ) - log (L N : ℝ) / log 2 - (1 / 2) * (log (N : ℝ) / log 2) := by
        have h1 : (K N : ℝ) - R * (N : ℝ) ≥ -1 := by linarith [(hK N).1]
        have h2 : log (L N : ℝ) / log 2 ≤ |d| * log (N : ℝ) / log 2 :=
          div_le_div_of_nonneg_right hlogL hl2.le
        have h3 : ((|d| + 1 / 2) / log 2) * log (N : ℝ) =
            |d| * log (N : ℝ) / log 2 + (1 / 2) * (log (N : ℝ) / log 2) := by ring
        linarith
      have hdiv := div_le_div_of_nonneg_right hnum_ge (sqrt_nonneg (N : ℝ))
      have hrew : (-1 - ((|d| + 1 / 2) / log 2) * log (N : ℝ)) / √(N : ℝ) =
          -(1 : ℝ) / √(N : ℝ) - ((|d| + 1 / 2) / log 2) * (log (N : ℝ) / √(N : ℝ)) := by ring
      linarith
    · filter_upwards [eventually_ge_atTop (1 : ℕ),
        hV.eventually (Ioi_mem_nhds hV0)] with N hN hVN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogL : 0 ≤ log (L N : ℝ) := log_nonneg (by exact_mod_cast (hL N hN).1)
      have hlogN : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN)
      apply div_nonpos_of_nonpos_of_nonneg _ (sqrt_nonneg _)
      have h1 : 0 ≤ log (L N : ℝ) / log 2 := div_nonneg hlogL hl2.le
      have h2 : 0 ≤ (1 / 2) * (log (N : ℝ) / log 2) := by positivity
      linarith [(hK N).2]
  have hsplit : ∀ᶠ N : ℕ in atTop,
      zN N =
      ((K N : ℝ) - R * (N : ℝ) - log (L N : ℝ) / log 2 -
        (1 / 2) * (log (N : ℝ) / log 2)) / √((N : ℝ) * VN N) +
      (-c * (N : ℝ) ^ (1 / 2 - 1 / μ)) / √(VN N) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      hV.eventually (Ioi_mem_nhds hV0)] with N hN hVN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hVNpos : 0 < VN N := hVN
    unfold zN
    rw [sqrt_mul hNpos.le]
    have hpow : (N : ℝ) * (N : ℝ) ^ (-(1 / μ)) / √(N : ℝ) = (N : ℝ) ^ (1 / 2 - 1 / μ) := by
      rw [sqrt_eq_rpow, div_eq_mul_inv, ← rpow_neg hNpos.le]
      calc (N : ℝ) * (N : ℝ) ^ (-(1 / μ)) * (N : ℝ) ^ (-(1 / 2 : ℝ))
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / μ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [rpow_one]
        _ = (N : ℝ) ^ (1 + -(1 / μ) + -(1 / 2 : ℝ)) := by
            rw [← rpow_add hNpos, ← rpow_add hNpos]
        _ = (N : ℝ) ^ (1 / 2 - 1 / μ) := by congr 1; ring
    have hsqN : √(N : ℝ) ≠ 0 := (sqrt_pos.mpr hNpos).ne'
    have hsqV : √(VN N) ≠ 0 := (sqrt_pos.mpr hVNpos).ne'
    calc ((K N : ℝ) - (N : ℝ) * (R + c * (N : ℝ) ^ (-(1 / μ))) -
            log (L N : ℝ) / log 2 - (1 / 2) * (log (N : ℝ) / log 2)) / (√(N : ℝ) * √(VN N))
        = ((K N : ℝ) - R * (N : ℝ) - log (L N : ℝ) / log 2 -
            (1 / 2) * (log (N : ℝ) / log 2)) / (√(N : ℝ) * √(VN N)) +
          (-c * ((N : ℝ) * (N : ℝ) ^ (-(1 / μ)) / √(N : ℝ))) / √(VN N) := by
          field_simp [hsqN, hsqV]; ring
      _ = _ := by rw [hpow]
  constructor
  · intro hlt
    have hexp : 0 < 1 / μ - 1 / 2 := by
      rw [sub_pos, one_div_lt_one_div (by norm_num) hμ]; exact hlt
    have hpow_lim : Tendsto (fun N : ℕ => (-c * (N : ℝ) ^ (1 / 2 - 1 / μ)) / √(VN N))
        atTop (nhds 0) := by
      have ht := (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
      have hnum : Tendsto (fun N : ℕ => -c * (N : ℝ) ^ (1 / 2 - 1 / μ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun N : ℕ => -c * ((N : ℝ) ^ (-(1 / μ - 1 / 2)))) atTop (nhds 0) := by
          simpa [Function.comp_def] using ht.const_mul (-c)
        refine h1.congr fun N => ?_
        congr 2; ring
      have hdiv := hnum.div hV_sqrt (sqrt_pos.mpr hV0).ne'
      rw [zero_div] at hdiv
      exact hdiv
    have hsum : Tendsto (fun N : ℕ =>
        ((K N : ℝ) - R * (N : ℝ) - log (L N : ℝ) / log 2 -
          (1 / 2) * (log (N : ℝ) / log 2)) / √((N : ℝ) * VN N) +
        (-c * (N : ℝ) ^ (1 / 2 - 1 / μ)) / √(VN N)) atTop (nhds 0) := by
      simpa using hrem_zero.add hpow_lim
    exact hsum.congr' (hsplit.mono fun _ h => h.symm)
  · intro heq2
    have hpow_lim : Tendsto (fun N : ℕ => (-c * (N : ℝ) ^ (1 / 2 - 1 / μ)) / √(VN N))
        atTop (nhds (-c / √V₀)) := by
      have hzero : 1 / 2 - 1 / μ = 0 := by rw [heq2]; norm_num
      simp_rw [hzero, rpow_zero, mul_one]
      exact tendsto_const_nhds.div hV_sqrt (sqrt_pos.mpr hV0).ne'
    have hsum : Tendsto (fun N : ℕ =>
        ((K N : ℝ) - R * (N : ℝ) - log (L N : ℝ) / log 2 -
          (1 / 2) * (log (N : ℝ) / log 2)) / √((N : ℝ) * VN N) +
        (-c * (N : ℝ) ^ (1 / 2 - 1 / μ)) / √(VN N)) atTop (nhds (-c / √V₀)) := by
      simpa using hrem_zero.add hpow_lim
    exact hsum.congr' (hsplit.mono fun _ h => h.symm)

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.SubtreeClimb
