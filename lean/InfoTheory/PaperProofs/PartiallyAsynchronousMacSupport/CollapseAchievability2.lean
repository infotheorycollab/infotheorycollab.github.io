import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollapseAchievability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Theorem 3(1) Part 2: McDiarmid Shift Selection and `C_async(W) ⊆ C_α(W)`

Completes the operational achievability proof of Theorem 3(1) using `CollapseAchievability.lean`,
`FarkasKoi2014Input`, and `McDiarmid1989Input`:
1. `marker_mismatch_mcDiarmid`: McDiarmid lower-tail bound on true-label mismatches for any
   false candidate start `a ≠ q_i`.
2. `exists_good_shift_code`: union bound over all `(d + 1)²` delay pairs selects a single
   deterministic shift vector `z` achieving `asyncMacBlockError ≤ ε` uniformly over all delays.
3. `theorem3_part1`: `FarkasKoi2014Input W → McDiarmid1989Input → ∀ α ∈ [0, 1), C_async(W) ⊆ C_α(W)`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-! ### 1. Marker Mismatch Concentration via McDiarmid -/

/-- For a single user with `M ≥ 2`, `h ≤ B`, a set `K_elig ⊆ Fin h`, a map `j : Fin h → Fin B`
    such that `j k ≠ k` on `K_elig` and every `r : Fin B` has at most 2 preimages in `K_elig`,
    and any fixed outer codeword `w : Fin B → Fin M`, the number of mismatches
    `#{k ∈ K_elig | shiftAdd (w (j k)) (z (j k)) ≠ z k}` under uniform `z : Fin B → Fin M`
    satisfies `Pr[mismatches ≤ t_thresh] ≤ exp(-2 * ((|K_elig|/2 - t_thresh)^2) / (9 * B))`. -/
lemma marker_mismatch_mcDiarmid (hmc : McDiarmid1989Input)
    {B h M : ℕ} (hB : 0 < B) (hhB : h ≤ B) (hM : 2 ≤ M)
    (K_elig : Finset (Fin h)) (j : Fin h → Fin B)
    (hne : ∀ k ∈ K_elig, (j k).val ≠ k.val)
    (hpre : ∀ r : Fin B, (K_elig.filter (fun k => j k = r)).card ≤ 2)
    (c : Fin h → Fin M) (t_thresh : ℝ)
    (ht : t_thresh ≤ (K_elig.card : ℝ) / 2) :
    haveI : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
    let P := piProdDist (fun _ : Fin B => (ProbDist.uniform : ProbDist (Fin M)))
    let f : (Fin B → Fin M) → ℝ := fun z =>
      ((K_elig.filter (fun k =>
        shiftAdd (by omega) (c k) (z (j k)) ≠ z ⟨k.val, by have := k.isLt; omega⟩)).card : ℝ)
    @distProb _ _ P (fun z => f z ≤ t_thresh) (Classical.decPred _) ≤
      Real.exp (-2 * ((K_elig.card : ℝ) / 2 - t_thresh) ^ 2 / (9 * (B : ℝ))) := by
  haveI : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hMpos : 0 < M := by omega
  let P := piProdDist (fun _ : Fin B => (ProbDist.uniform : ProbDist (Fin M)))
  let f : (Fin B → Fin M) → ℝ := fun z =>
    ((K_elig.filter (fun k =>
      shiftAdd hMpos (c k) (z (j k)) ≠ z ⟨k.val, by have := k.isLt; omega⟩)).card : ℝ)
  -- Step 1: Expectation `E[f] ≥ |K_elig| / 2`.
  have hP_pmf : ∀ z : Fin B → Fin M, P.pmf z = 1 / ((M : ℝ) ^ B) := fun z => by
    simp [P, piProdDist, ProbDist.uniform, Finset.prod_const]
  have hE : (K_elig.card : ℝ) / 2 ≤ distExpect P f := by
    have hf_sum : ∀ z : Fin B → Fin M,
        f z = ∑ k ∈ K_elig,
          if shiftAdd hMpos (c k) (z (j k)) ≠ z ⟨k.val, by have := k.isLt; omega⟩ then (1 : ℝ) else 0 :=
      fun z => by dsimp only [f]; rw [Finset.sum_boole]
    unfold distExpect
    simp_rw [hf_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ k ∈ K_elig, (1 / 2 : ℝ) ≤
        ∑ z : Fin B → Fin M, P.pmf z *
          (if shiftAdd hMpos (c k) (z (j k)) ≠ z ⟨k.val, by have := k.isLt; omega⟩ then (1 : ℝ) else 0) := by
      intro k hk
      let p₁ : Fin B := j k
      let p₂ : Fin B := ⟨k.val, by have := k.isLt; omega⟩
      have hpne : p₁ ≠ p₂ := fun h => hne k hk (congrArg Fin.val h)
      let Compl := {r : Fin B // r ≠ p₁ ∧ r ≠ p₂}
      let e : (Fin B → Fin M) ≃ (Fin M × Fin M) × (Compl → Fin M) :=
        { toFun := fun z => ((z p₁, z p₂), fun c => z c.val)
          invFun := fun q r =>
            if h1 : r = p₁ then q.1.1
            else if h2 : r = p₂ then q.1.2
            else q.2 ⟨r, ⟨h1, h2⟩⟩
          left_inv := fun z => by
            funext r; dsimp only; split_ifs with h1 h2
            · subst h1; rfl
            · subst h2; rfl
            · rfl
          right_inv := fun ⟨⟨a, b⟩, r⟩ => by
            apply Prod.ext
            · apply Prod.ext
              · simp
              · simp [hpne.symm]
            · funext c; simp [c.property.1, c.property.2] }
      have hcardC : Fintype.card Compl = B - 2 := by
        have h1 := Fintype.card_subtype_compl (fun r : Fin B => r ≠ p₁ ∧ r ≠ p₂)
        have hle := Fintype.card_subtype_le (fun r : Fin B => r ≠ p₁ ∧ r ≠ p₂)
        rw [Fintype.card_fin] at h1 hle
        have h2 : Fintype.card {r : Fin B // ¬ (r ≠ p₁ ∧ r ≠ p₂)} = 2 := by
          let e2 : Bool ≃ {r : Fin B // ¬ (r ≠ p₁ ∧ r ≠ p₂)} :=
            { toFun := fun b => if b then ⟨p₁, by simp⟩ else ⟨p₂, by simp⟩
              invFun := fun r => decide (r.val = p₁)
              left_inv := fun b => by cases b <;> simp [hpne.symm]
              right_inv := fun ⟨r, hr⟩ => by
                apply Subtype.ext; dsimp only
                by_cases h : r = p₁
                · simp [h]
                · have h2 : r = p₂ := by tauto
                  simp [h2, hpne.symm] }
          rw [← Fintype.card_congr e2]; simp
        change Fintype.card {r : Fin B // r ≠ p₁ ∧ r ≠ p₂} = B - 2
        omega
      have hB2 : 2 ≤ B := by
        have hlt1 := p₁.isLt; have hlt2 := p₂.isLt
        have hval : p₁.val ≠ p₂.val := hne k hk
        omega
      simp_rw [hP_pmf]
      rw [← Finset.mul_sum]
      rw [Fintype.sum_equiv e
          (fun z => if shiftAdd hMpos (c k) (z (j k)) ≠ z ⟨k.val, by have := k.isLt; omega⟩ then (1 : ℝ) else 0)
          (fun q => if shiftAdd hMpos (c k) q.1.1 ≠ q.1.2 then (1 : ℝ) else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ x : Fin M × Fin M,
          (∑ _ : Compl → Fin M, if shiftAdd hMpos (c k) x.1 ≠ x.2 then (1 : ℝ) else 0) =
            (if shiftAdd hMpos (c k) x.1 ≠ x.2 then (1 : ℝ) else 0) * (M : ℝ) ^ (B - 2) := fun x => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardC, nsmul_eq_mul, mul_comm]
        push_cast; rfl
      simp_rw [hinner]
      rw [← Finset.sum_mul, Finset.sum_boole]
      have hcnt : ((Finset.univ : Finset (Fin M × Fin M)).filter
          (fun p => shiftAdd hMpos (c k) p.1 ≠ p.2)).card = M * (M - 1) :=
        markerMismatch_count hM (c k)
      rw [hcnt]
      have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
      have hpow : (M : ℝ) ^ (B - 2) * (M : ℝ) ^ 2 = (M : ℝ) ^ B := by
        rw [← pow_add, Nat.sub_add_cancel hB2]
      have hMsub : ((M * (M - 1) : ℕ) : ℝ) = (M : ℝ) * ((M : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hMsub]
      have hval_eq : 1 / (M : ℝ) ^ B * ((M : ℝ) * ((M : ℝ) - 1) * (M : ℝ) ^ (B - 2)) =
          ((M : ℝ) - 1) / (M : ℝ) := by
        rw [← hpow]; field_simp
      rw [hval_eq]
      have hM2 : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
      rw [div_le_div_iff₀ (by norm_num) hM_pos_r]
      linarith
    calc (K_elig.card : ℝ) / 2 = ∑ _k ∈ K_elig, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  -- Step 2: Bounded differences `|f z - f z'| ≤ 3` when `z, z'` differ only at `r`.
  have hdiff : ∀ (r : Fin B) (z z' : Fin B → Fin M), (∀ s ≠ r, z s = z' s) → |f z - f z'| ≤ 3 := by
    intro r z z' hagree
    have hsym : ∀ (u v : Fin B → Fin M), (∀ s ≠ r, u s = v s) → f u - f v ≤ 3 := by
      intro u v huv
      let S1 := K_elig.filter (fun k => shiftAdd hMpos (c k) (u (j k)) ≠ u ⟨k.val, by have := k.isLt; omega⟩)
      let S2 := K_elig.filter (fun k => shiftAdd hMpos (c k) (v (j k)) ≠ v ⟨k.val, by have := k.isLt; omega⟩)
      have hsub : S1 \ S2 ⊆ K_elig.filter (fun k => j k = r) ∪ K_elig.filter (fun k => k.val = r.val) := by
        intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union, S1, S2] at hk ⊢
        by_contra h
        push_neg at h
        have hjne : j k ≠ r := h.1 hk.1.1
        have hkne : (⟨k.val, by have := k.isLt; omega⟩ : Fin B) ≠ r :=
          fun heq => h.2 hk.1.1 (congrArg Fin.val heq)
        have hu1 := huv (j k) hjne
        have hu2 := huv ⟨k.val, by have := k.isLt; omega⟩ hkne
        exact hk.2 ⟨hk.1.1, by rw [← hu1, ← hu2]; exact hk.1.2⟩
      have hcard_k : (K_elig.filter (fun k : Fin h => k.val = r.val)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => Fin.ext ?_
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        omega
      have hdiff_nat : S1.card ≤ S2.card + 3 := by
        have h1 : S1.card ≤ S2.card + (S1 \ S2).card := by
          have := Finset.card_sdiff_add_card_inter S1 S2
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S1) (s₂ := S2))
          omega
        have h2 : (S1 \ S2).card ≤ 3 := by
          calc (S1 \ S2).card
              ≤ (K_elig.filter (fun k => j k = r) ∪ K_elig.filter (fun k => k.val = r.val)).card :=
                Finset.card_le_card hsub
            _ ≤ (K_elig.filter (fun k => j k = r)).card + (K_elig.filter (fun k => k.val = r.val)).card :=
                Finset.card_union_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add (hpre r) hcard_k
            _ = 3 := rfl
        omega
      have hcast : (S1.card : ℝ) ≤ (S2.card : ℝ) + 3 := by exact_mod_cast hdiff_nat
      dsimp only [f]; linarith
    exact abs_sub_le_iff.mpr ⟨hsym z z' hagree, hsym z' z (fun s hs => (hagree s hs).symm)⟩
  -- Step 3: Apply McDiarmid lower tail!
  have hS_pos : (0 : ℝ) < ∑ _i : Fin B, (3 : ℝ) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    positivity
  have hmc_res := hmc.lower_tail (fun _ : Fin B => (ProbDist.uniform : ProbDist (Fin M))) f
    (fun _ => (3 : ℝ)) (fun _ => by norm_num) hdiff
    ((K_elig.card : ℝ) / 2 - t_thresh) (by linarith) hS_pos
  have hS_eq : (∑ _i : Fin B, (3 : ℝ) ^ 2) = 9 * (B : ℝ) := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  rw [hS_eq] at hmc_res
  refine le_trans ?_ hmc_res
  unfold distProb
  refine Finset.sum_le_sum fun z _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2; linarith
  · exact P.nonneg z
  · exact le_rfl

/-! ### 2. Long-Block Decoder & Deterministic Shift Selection -/

/-- For a given shift vector `z`, short decoder `dec`, and outer codebooks `C₁, C₂`,
    decode the current long message `(m₁, m₂)` by:
    1. Running `dec` at every nominal index `a` whose window `[(a-L)*m, (a+L+1)*m) ⊆ [0, n + d)`.
    2. For each user `i` with `M_i' ≥ 2` (`M_i ≥ 2`), finding a candidate start `a ∈ [0, d/m]`
       whose `h` decoded symbols `[a, a + h)` disagree with `z_i[0..h-1]` in fewer than `h/6`
       positions (defaulting to `0` if none).
    3. Subtracting `z_i` from the `B` decoded symbols `[a_i, a_i + B)` and picking the unique
       outer codeword in `C_i` within Hamming distance `t_err` (defaulting to `0` if none). -/
noncomputable def longBlockDec {B m n d L M₁ M₂ M₁' M₂' h t_err : ℕ}
    (hm : 0 < m) (hhB : h ≤ B) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₁' : 0 < M₁') (hM₂' : 0 < M₂')
    (dec : (Fin ((2 * L + 1) * m) → Y) → Fin M₁ × Fin M₂)
    (C₁ : Fin M₁' → Fin B → Fin M₁) (C₂ : Fin M₂' → Fin B → Fin M₂)
    (z₁ : Fin B → Fin M₁) (z₂ : Fin B → Fin M₂)
    (y : Fin (n + d) → Y) : Fin M₁' × Fin M₂' :=
  let hat : ℕ → Fin M₁ × Fin M₂ := fun a =>
    if ha : L ≤ a ∧ (a + L + 1) * m ≤ n + d then
      dec (fun t : Fin ((2 * L + 1) * m) =>
        y ⟨(a - L) * m + t.val, by
          have := ha.1; have := ha.2; have := t.isLt
          have h1 : (a - L) * m + (2 * L + 1) * m = (a + L + 1) * m := by
            rw [← add_mul]; congr 1; omega
          omega⟩)
    else (⟨0, hM₁⟩, ⟨0, hM₂⟩)
  let m₁ : Fin M₁' :=
    if h1 : M₁' = 1 then ⟨0, hM₁'⟩
    else
      let cand : ℕ :=
        if hex : ∃ a : Fin (d / m + 1),
            6 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
              (hat (a.val + k.val)).1 ≠ z₁ ⟨k.val, by have := k.isLt; omega⟩)).card < h
        then (Classical.choose hex).val else 0
      let word : Fin B → Fin M₁ := fun k => shiftSub hM₁ (hat (cand + k.val)).1 (z₁ k)
      if hex2 : ∃ m : Fin M₁', hammingDist (C₁ m) word ≤ t_err then
        Classical.choose hex2
      else ⟨0, hM₁'⟩
  let m₂ : Fin M₂' :=
    if h2 : M₂' = 1 then ⟨0, hM₂'⟩
    else
      let cand : ℕ :=
        if hex : ∃ a : Fin (d / m + 1),
            6 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
              (hat (a.val + k.val)).2 ≠ z₂ ⟨k.val, by have := k.isLt; omega⟩)).card < h
        then (Classical.choose hex).val else 0
      let word : Fin B → Fin M₂ := fun k => shiftSub hM₂ (hat (cand + k.val)).2 (z₂ k)
      if hex2 : ∃ m : Fin M₂', hammingDist (C₂ m) word ≤ t_err then
        Classical.choose hex2
      else ⟨0, hM₂'⟩
  (m₁, m₂)

/-- Deterministic single-user decoding correctness: if `q₀ = d₁ / m`, `E_actual` short-decoder
    errors occur on eligible positions, `12 * L + 36 + E_actual < h / 6` and `≤ t_err`, and
    every false candidate `a ≠ q₀` has `> h / 3` true-label mismatches on its eligible marker
    positions, then `longBlockDec` recovers the exact current message `m₁c`. -/
lemma longBlockDec_fst_eq {B m n d L M₁ M₂ M₁' M₂' h t_err : ℕ}
    (hm : 0 < m) (hhB : h ≤ B) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₁' : 0 < M₁') (hM₂' : 0 < M₂')
    (dec : (Fin ((2 * L + 1) * m) → Y) → Fin M₁ × Fin M₂)
    (C₁ : Fin M₁' → Fin B → Fin M₁) (C₂ : Fin M₂' → Fin B → Fin M₂)
    (z₁ : Fin B → Fin M₁) (z₂ : Fin B → Fin M₂)
    (y : Fin (n + d) → Y)
    (m₁c : Fin M₁') (q₀ : ℕ) (hq₀ : q₀ ≤ d / m)
    -- Prefix zero & GV packing for `C₁` when `M₁' ≠ 1`
    (hpref₁ : M₁' ≠ 1 → ∀ k : Fin B, k.val < h → C₁ m₁c k = ⟨0, hM₁⟩)
    (hpack₁ : M₁' ≠ 1 → ∀ m m' : Fin M₁', m ≠ m' → 2 * t_err < hammingDist (C₁ m) (C₁ m'))
    -- True labels and eligible set `Elig ⊆ Fin ((n + d) / m + 1)`
    (Elig : Finset ℕ) (trueLab₁ : ℕ → Fin M₁)
    (htrue_curr : ∀ k : Fin B, q₀ + k.val ∈ Elig →
      trueLab₁ (q₀ + k.val) = shiftAdd hM₁ (C₁ m₁c k) (z₁ k))
    (hinelig_curr : ((Finset.univ : Finset (Fin B)).filter (fun k => q₀ + k.val ∉ Elig)).card ≤ 12 * L + 36)
    -- Short-decoder error count on `Elig`
    (E_cnt : ℕ)
    (hE_def : (Elig.filter (fun a =>
      (if ha : L ≤ a ∧ (a + L + 1) * m ≤ n + d then
        dec (fun t : Fin ((2 * L + 1) * m) =>
          y ⟨(a - L) * m + t.val, by
            have := ha.1; have := ha.2; have := t.isLt
            have h1 : (a - L) * m + (2 * L + 1) * m = (a + L + 1) * m := by
              rw [← add_mul]; congr 1; omega
            omega⟩)
       else (⟨0, hM₁⟩, ⟨0, hM₂⟩)).1 ≠ trueLab₁ a)).card ≤ E_cnt)
    (hEh : 6 * (12 * L + 36 + E_cnt) < h)
    (hEt : 12 * L + 36 + E_cnt ≤ t_err)
    -- False-marker condition for all `a ≤ d / m` with `a ≠ q₀`
    (hfalse : M₁' ≠ 1 → ∀ a : Fin (d / m + 1), a.val ≠ q₀ →
      h < 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
        a.val + k.val ∈ Elig ∧ trueLab₁ (a.val + k.val) ≠ z₁ ⟨k.val, by have := k.isLt; omega⟩)).card) :
    (longBlockDec (t_err := t_err) hm hhB hM₁ hM₂ hM₁' hM₂' dec C₁ C₂ z₁ z₂ y).1 = m₁c := by
  unfold longBlockDec; dsimp only
  by_cases h1 : M₁' = 1
  · rw [dif_pos h1]; exact Fin.ext (by have := m₁c.isLt; omega)
  · rw [dif_neg h1]
    -- Non-trivial case `M₁' ≠ 1`
    let hat₁ : ℕ → Fin M₁ := fun a =>
      (if ha : L ≤ a ∧ (a + L + 1) * m ≤ n + d then
        dec (fun t : Fin ((2 * L + 1) * m) =>
          y ⟨(a - L) * m + t.val, by
            have := ha.1; have := ha.2; have := t.isLt
            have h1 : (a - L) * m + (2 * L + 1) * m = (a + L + 1) * m := by
              rw [← add_mul]; congr 1; omega
            omega⟩)
       else (⟨0, hM₁⟩, ⟨0, hM₂⟩)).1
    -- Step 1: True candidate `q₀` passes the `< h / 6` test!
    have hq₀_pass : 6 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
        hat₁ (q₀ + k.val) ≠ z₁ ⟨k.val, by have := k.isLt; omega⟩)).card < h := by
      have hsub : (Finset.univ : Finset (Fin h)).filter (fun k =>
            hat₁ (q₀ + k.val) ≠ z₁ ⟨k.val, by have := k.isLt; omega⟩) ⊆
          (Finset.univ : Finset (Fin h)).filter (fun k => q₀ + k.val ∉ Elig) ∪
          (Finset.univ : Finset (Fin h)).filter (fun k => q₀ + k.val ∈ Elig ∧ hat₁ (q₀ + k.val) ≠ trueLab₁ (q₀ + k.val)) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hk ⊢
        by_cases he : q₀ + k.val ∈ Elig
        · right; refine ⟨he, ?_⟩
          have ht := htrue_curr ⟨k.val, by have := k.isLt; omega⟩ he
          have hp := hpref₁ h1 ⟨k.val, by have := k.isLt; omega⟩ k.isLt
          rw [ht, hp]
          have h0 : shiftAdd hM₁ ⟨0, hM₁⟩ (z₁ ⟨k.val, by have := k.isLt; omega⟩) = z₁ ⟨k.val, by have := k.isLt; omega⟩ := by
            apply Fin.ext; simp [shiftAdd, Nat.mod_eq_of_lt (z₁ _).isLt]
          rw [h0]; exact hk
        · left; exact he
      have hc1 : ((Finset.univ : Finset (Fin h)).filter (fun k => q₀ + k.val ∉ Elig)).card ≤ 12 * L + 36 := by
        have hinj := Finset.card_le_card_of_injOn (f := fun k : Fin h => (⟨k.val, by have := k.isLt; omega⟩ : Fin B))
          (s := Finset.univ.filter (fun k : Fin h => q₀ + k.val ∉ Elig))
          (t := Finset.univ.filter (fun k : Fin B => q₀ + k.val ∉ Elig))
          (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
          (fun a _ b _ hab => Fin.ext (by dsimp only at hab; exact congrArg (Fin.val (n := B)) hab))
        exact le_trans hinj hinelig_curr
      have hc2 : ((Finset.univ : Finset (Fin h)).filter (fun k =>
          q₀ + k.val ∈ Elig ∧ hat₁ (q₀ + k.val) ≠ trueLab₁ (q₀ + k.val))).card ≤ E_cnt := by
        have hinj := Finset.card_le_card_of_injOn (f := fun k : Fin h => q₀ + k.val)
          (s := Finset.univ.filter (fun k : Fin h => q₀ + k.val ∈ Elig ∧ hat₁ (q₀ + k.val) ≠ trueLab₁ (q₀ + k.val)))
          (t := Elig.filter (fun a => hat₁ a ≠ trueLab₁ a))
          (fun k hk => by
            have := (Finset.mem_filter.mp hk).2
            exact Finset.mem_filter.mpr ⟨this.1, this.2⟩)
          (fun a _ b _ hab => Fin.ext (by dsimp only at hab; omega))
        exact le_trans hinj hE_def
      have htot := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      omega
    -- Step 2: Every false candidate `a ≠ q₀` fails the `< h / 6` test!
    have hfalse_fail : ∀ a : Fin (d / m + 1), a.val ≠ q₀ →
        ¬ (6 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
          hat₁ (a.val + k.val) ≠ z₁ ⟨k.val, by have := k.isLt; omega⟩)).card < h) := by
      intro a hne
      have hgt := hfalse h1 a hne
      have hsub : (Finset.univ : Finset (Fin h)).filter (fun k =>
            a.val + k.val ∈ Elig ∧ trueLab₁ (a.val + k.val) ≠ z₁ ⟨k.val, by have := k.isLt; omega⟩) ⊆
          (Finset.univ : Finset (Fin h)).filter (fun k =>
            hat₁ (a.val + k.val) ≠ z₁ ⟨k.val, by have := k.isLt; omega⟩) ∪
          (Finset.univ : Finset (Fin h)).filter (fun k =>
            a.val + k.val ∈ Elig ∧ hat₁ (a.val + k.val) ≠ trueLab₁ (a.val + k.val)) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hk ⊢
        by_cases heq : hat₁ (a.val + k.val) = trueLab₁ (a.val + k.val)
        · left; rw [heq]; exact hk.2
        · right; exact ⟨hk.1, heq⟩
      have hc2 : ((Finset.univ : Finset (Fin h)).filter (fun k =>
          a.val + k.val ∈ Elig ∧ hat₁ (a.val + k.val) ≠ trueLab₁ (a.val + k.val))).card ≤ E_cnt := by
        have hinj := Finset.card_le_card_of_injOn (f := fun k : Fin h => a.val + k.val)
          (s := Finset.univ.filter (fun k : Fin h => a.val + k.val ∈ Elig ∧ hat₁ (a.val + k.val) ≠ trueLab₁ (a.val + k.val)))
          (t := Elig.filter (fun b => hat₁ b ≠ trueLab₁ b))
          (fun k hk => by
            have := (Finset.mem_filter.mp hk).2
            exact Finset.mem_filter.mpr ⟨this.1, this.2⟩)
          (fun x _ y _ hxy => Fin.ext (by dsimp only at hxy; omega))
        exact le_trans hinj hE_def
      have htot := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      omega
    -- Therefore `cand = q₀`!
    have hex : ∃ a : Fin (d / m + 1),
        6 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
          hat₁ (a.val + k.val) ≠ z₁ ⟨k.val, by have := k.isLt; omega⟩)).card < h :=
      ⟨⟨q₀, by omega⟩, hq₀_pass⟩
    have hcand : (if hex' : ∃ a : Fin (d / m + 1),
        6 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
          hat₁ (a.val + k.val) ≠ z₁ ⟨k.val, by have := k.isLt; omega⟩)).card < h
      then (Classical.choose hex').val else 0) = q₀ := by
      rw [dif_pos hex]
      by_contra hne
      exact hfalse_fail (Classical.choose hex) hne (Classical.choose_spec hex)
    -- Step 3: At `cand = q₀`, `hammingDist (C₁ m₁c) word ≤ t_err`, so `m₁c` is uniquely decoded!
    let word : Fin B → Fin M₁ := fun k => shiftSub hM₁ (hat₁ (q₀ + k.val)) (z₁ k)
    have hdist : hammingDist (C₁ m₁c) word ≤ t_err := by
      unfold hammingDist
      have hsub : (Finset.univ : Finset (Fin B)).filter (fun k => C₁ m₁c k ≠ word k) ⊆
          (Finset.univ : Finset (Fin B)).filter (fun k => q₀ + k.val ∉ Elig) ∪
          (Finset.univ : Finset (Fin B)).filter (fun k =>
            q₀ + k.val ∈ Elig ∧ hat₁ (q₀ + k.val) ≠ trueLab₁ (q₀ + k.val)) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hk ⊢
        by_cases he : q₀ + k.val ∈ Elig
        · right; refine ⟨he, fun heq => hk ?_⟩
          dsimp only [word]; rw [heq, htrue_curr k he, shiftSub_shiftAdd]
        · left; exact he
      have hc2 : ((Finset.univ : Finset (Fin B)).filter (fun k =>
          q₀ + k.val ∈ Elig ∧ hat₁ (q₀ + k.val) ≠ trueLab₁ (q₀ + k.val))).card ≤ E_cnt := by
        have hinj := Finset.card_le_card_of_injOn (f := fun k : Fin B => q₀ + k.val)
          (s := Finset.univ.filter (fun k : Fin B => q₀ + k.val ∈ Elig ∧ hat₁ (q₀ + k.val) ≠ trueLab₁ (q₀ + k.val)))
          (t := Elig.filter (fun a => hat₁ a ≠ trueLab₁ a))
          (fun k hk => by
            have := (Finset.mem_filter.mp hk).2
            exact Finset.mem_filter.mpr ⟨this.1, this.2⟩)
          (fun a _ b _ hab => Fin.ext (by dsimp only at hab; omega))
        exact le_trans hinj hE_def
      have htot := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      omega
    have hex2 : ∃ m : Fin M₁', hammingDist (C₁ m) word ≤ t_err := ⟨m₁c, hdist⟩
    have hcand' : (if hex' : ∃ a : Fin (d / m + 1),
        6 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
          (if ha : L ≤ a.val + k.val ∧ (a.val + k.val + L + 1) * m ≤ n + d then
            dec (fun t : Fin ((2 * L + 1) * m) =>
              y ⟨(a.val + k.val - L) * m + t.val, by
                have := ha.1; have := ha.2; have := t.isLt
                have h1 : (a.val + k.val - L) * m + (2 * L + 1) * m = (a.val + k.val + L + 1) * m := by
                  rw [← add_mul]; congr 1; omega
                omega⟩)
           else (⟨0, hM₁⟩, ⟨0, hM₂⟩)).1 ≠ z₁ ⟨k.val, by have := k.isLt; omega⟩)).card < h
      then (Classical.choose hex').val else 0) = q₀ := hcand
    simp_rw [hcand']
    rw [dif_pos hex2]
    -- Uniqueness via triangle inequality (`hpack₁`)
    by_contra hne
    have hgt := hpack₁ h1 (Classical.choose hex2) m₁c hne
    have htri := hammingDist_triangle (C₁ (Classical.choose hex2)) word (C₁ m₁c)
    have h1' := Classical.choose_spec hex2
    rw [hammingDist_comm word (C₁ m₁c)] at htri
    omega

/-- Symmetric deterministic decoding correctness for user 2. -/
lemma longBlockDec_snd_eq {B m n d L M₁ M₂ M₁' M₂' h t_err : ℕ}
    (hm : 0 < m) (hhB : h ≤ B) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₁' : 0 < M₁') (hM₂' : 0 < M₂')
    (dec : (Fin ((2 * L + 1) * m) → Y) → Fin M₁ × Fin M₂)
    (C₁ : Fin M₁' → Fin B → Fin M₁) (C₂ : Fin M₂' → Fin B → Fin M₂)
    (z₁ : Fin B → Fin M₁) (z₂ : Fin B → Fin M₂)
    (y : Fin (n + d) → Y)
    (m₂c : Fin M₂') (q₀ : ℕ) (hq₀ : q₀ ≤ d / m)
    (hpref₂ : M₂' ≠ 1 → ∀ k : Fin B, k.val < h → C₂ m₂c k = ⟨0, hM₂⟩)
    (hpack₂ : M₂' ≠ 1 → ∀ m m' : Fin M₂', m ≠ m' → 2 * t_err < hammingDist (C₂ m) (C₂ m'))
    (Elig : Finset ℕ) (trueLab₂ : ℕ → Fin M₂)
    (htrue_curr : ∀ k : Fin B, q₀ + k.val ∈ Elig →
      trueLab₂ (q₀ + k.val) = shiftAdd hM₂ (C₂ m₂c k) (z₂ k))
    (hinelig_curr : ((Finset.univ : Finset (Fin B)).filter (fun k => q₀ + k.val ∉ Elig)).card ≤ 12 * L + 36)
    (E_cnt : ℕ)
    (hE_def : (Elig.filter (fun a =>
      (if ha : L ≤ a ∧ (a + L + 1) * m ≤ n + d then
        dec (fun t : Fin ((2 * L + 1) * m) =>
          y ⟨(a - L) * m + t.val, by
            have := ha.1; have := ha.2; have := t.isLt
            have h1 : (a - L) * m + (2 * L + 1) * m = (a + L + 1) * m := by
              rw [← add_mul]; congr 1; omega
            omega⟩)
       else (⟨0, hM₁⟩, ⟨0, hM₂⟩)).2 ≠ trueLab₂ a)).card ≤ E_cnt)
    (hEh : 6 * (12 * L + 36 + E_cnt) < h)
    (hEt : 12 * L + 36 + E_cnt ≤ t_err)
    (hfalse : M₂' ≠ 1 → ∀ a : Fin (d / m + 1), a.val ≠ q₀ →
      h < 3 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
        a.val + k.val ∈ Elig ∧ trueLab₂ (a.val + k.val) ≠ z₂ ⟨k.val, by have := k.isLt; omega⟩)).card) :
    (longBlockDec (t_err := t_err) hm hhB hM₁ hM₂ hM₁' hM₂' dec C₁ C₂ z₁ z₂ y).2 = m₂c := by
  unfold longBlockDec; dsimp only
  by_cases h2 : M₂' = 1
  · rw [dif_pos h2]; exact Fin.ext (by have := m₂c.isLt; omega)
  · rw [dif_neg h2]
    let hat₂ : ℕ → Fin M₂ := fun a =>
      (if ha : L ≤ a ∧ (a + L + 1) * m ≤ n + d then
        dec (fun t : Fin ((2 * L + 1) * m) =>
          y ⟨(a - L) * m + t.val, by
            have := ha.1; have := ha.2; have := t.isLt
            have h1 : (a - L) * m + (2 * L + 1) * m = (a + L + 1) * m := by
              rw [← add_mul]; congr 1; omega
            omega⟩)
       else (⟨0, hM₁⟩, ⟨0, hM₂⟩)).2
    have hq₀_pass : 6 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
        hat₂ (q₀ + k.val) ≠ z₂ ⟨k.val, by have := k.isLt; omega⟩)).card < h := by
      have hsub : (Finset.univ : Finset (Fin h)).filter (fun k =>
            hat₂ (q₀ + k.val) ≠ z₂ ⟨k.val, by have := k.isLt; omega⟩) ⊆
          (Finset.univ : Finset (Fin h)).filter (fun k => q₀ + k.val ∉ Elig) ∪
          (Finset.univ : Finset (Fin h)).filter (fun k => q₀ + k.val ∈ Elig ∧ hat₂ (q₀ + k.val) ≠ trueLab₂ (q₀ + k.val)) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hk ⊢
        by_cases he : q₀ + k.val ∈ Elig
        · right; refine ⟨he, ?_⟩
          have ht := htrue_curr ⟨k.val, by have := k.isLt; omega⟩ he
          have hp := hpref₂ h2 ⟨k.val, by have := k.isLt; omega⟩ k.isLt
          rw [ht, hp]
          have h0 : shiftAdd hM₂ ⟨0, hM₂⟩ (z₂ ⟨k.val, by have := k.isLt; omega⟩) = z₂ ⟨k.val, by have := k.isLt; omega⟩ := by
            apply Fin.ext; simp [shiftAdd, Nat.mod_eq_of_lt (z₂ _).isLt]
          rw [h0]; exact hk
        · left; exact he
      have hc1 : ((Finset.univ : Finset (Fin h)).filter (fun k => q₀ + k.val ∉ Elig)).card ≤ 12 * L + 36 := by
        have hinj := Finset.card_le_card_of_injOn (f := fun k : Fin h => (⟨k.val, by have := k.isLt; omega⟩ : Fin B))
          (s := Finset.univ.filter (fun k : Fin h => q₀ + k.val ∉ Elig))
          (t := Finset.univ.filter (fun k : Fin B => q₀ + k.val ∉ Elig))
          (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
          (fun a _ b _ hab => Fin.ext (by dsimp only at hab; exact congrArg (Fin.val (n := B)) hab))
        exact le_trans hinj hinelig_curr
      have hc2 : ((Finset.univ : Finset (Fin h)).filter (fun k =>
          q₀ + k.val ∈ Elig ∧ hat₂ (q₀ + k.val) ≠ trueLab₂ (q₀ + k.val))).card ≤ E_cnt := by
        have hinj := Finset.card_le_card_of_injOn (f := fun k : Fin h => q₀ + k.val)
          (s := Finset.univ.filter (fun k : Fin h => q₀ + k.val ∈ Elig ∧ hat₂ (q₀ + k.val) ≠ trueLab₂ (q₀ + k.val)))
          (t := Elig.filter (fun a => hat₂ a ≠ trueLab₂ a))
          (fun k hk => by
            have := (Finset.mem_filter.mp hk).2
            exact Finset.mem_filter.mpr ⟨this.1, this.2⟩)
          (fun a _ b _ hab => Fin.ext (by dsimp only at hab; omega))
        exact le_trans hinj hE_def
      have htot := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      omega
    have hfalse_fail : ∀ a : Fin (d / m + 1), a.val ≠ q₀ →
        ¬ (6 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
          hat₂ (a.val + k.val) ≠ z₂ ⟨k.val, by have := k.isLt; omega⟩)).card < h) := by
      intro a hne
      have hgt := hfalse h2 a hne
      have hsub : (Finset.univ : Finset (Fin h)).filter (fun k =>
            a.val + k.val ∈ Elig ∧ trueLab₂ (a.val + k.val) ≠ z₂ ⟨k.val, by have := k.isLt; omega⟩) ⊆
          (Finset.univ : Finset (Fin h)).filter (fun k =>
            hat₂ (a.val + k.val) ≠ z₂ ⟨k.val, by have := k.isLt; omega⟩) ∪
          (Finset.univ : Finset (Fin h)).filter (fun k =>
            a.val + k.val ∈ Elig ∧ hat₂ (a.val + k.val) ≠ trueLab₂ (a.val + k.val)) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hk ⊢
        by_cases heq : hat₂ (a.val + k.val) = trueLab₂ (a.val + k.val)
        · left; rw [heq]; exact hk.2
        · right; exact ⟨hk.1, heq⟩
      have hc2 : ((Finset.univ : Finset (Fin h)).filter (fun k =>
          a.val + k.val ∈ Elig ∧ hat₂ (a.val + k.val) ≠ trueLab₂ (a.val + k.val))).card ≤ E_cnt := by
        have hinj := Finset.card_le_card_of_injOn (f := fun k : Fin h => a.val + k.val)
          (s := Finset.univ.filter (fun k : Fin h => a.val + k.val ∈ Elig ∧ hat₂ (a.val + k.val) ≠ trueLab₂ (a.val + k.val)))
          (t := Elig.filter (fun b => hat₂ b ≠ trueLab₂ b))
          (fun k hk => by
            have := (Finset.mem_filter.mp hk).2
            exact Finset.mem_filter.mpr ⟨this.1, this.2⟩)
          (fun x _ y _ hxy => Fin.ext (by dsimp only at hxy; omega))
        exact le_trans hinj hE_def
      have htot := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      omega
    have hex : ∃ a : Fin (d / m + 1),
        6 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
          hat₂ (a.val + k.val) ≠ z₂ ⟨k.val, by have := k.isLt; omega⟩)).card < h :=
      ⟨⟨q₀, by omega⟩, hq₀_pass⟩
    have hcand : (if hex' : ∃ a : Fin (d / m + 1),
        6 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
          hat₂ (a.val + k.val) ≠ z₂ ⟨k.val, by have := k.isLt; omega⟩)).card < h
      then (Classical.choose hex').val else 0) = q₀ := by
      rw [dif_pos hex]
      by_contra hne
      exact hfalse_fail (Classical.choose hex) hne (Classical.choose_spec hex)
    let word : Fin B → Fin M₂ := fun k => shiftSub hM₂ (hat₂ (q₀ + k.val)) (z₂ k)
    have hdist : hammingDist (C₂ m₂c) word ≤ t_err := by
      unfold hammingDist
      have hsub : (Finset.univ : Finset (Fin B)).filter (fun k => C₂ m₂c k ≠ word k) ⊆
          (Finset.univ : Finset (Fin B)).filter (fun k => q₀ + k.val ∉ Elig) ∪
          (Finset.univ : Finset (Fin B)).filter (fun k =>
            q₀ + k.val ∈ Elig ∧ hat₂ (q₀ + k.val) ≠ trueLab₂ (q₀ + k.val)) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hk ⊢
        by_cases he : q₀ + k.val ∈ Elig
        · right; refine ⟨he, fun heq => hk ?_⟩
          dsimp only [word]; rw [heq, htrue_curr k he, shiftSub_shiftAdd]
        · left; exact he
      have hc2 : ((Finset.univ : Finset (Fin B)).filter (fun k =>
          q₀ + k.val ∈ Elig ∧ hat₂ (q₀ + k.val) ≠ trueLab₂ (q₀ + k.val))).card ≤ E_cnt := by
        have hinj := Finset.card_le_card_of_injOn (f := fun k : Fin B => q₀ + k.val)
          (s := Finset.univ.filter (fun k : Fin B => q₀ + k.val ∈ Elig ∧ hat₂ (q₀ + k.val) ≠ trueLab₂ (q₀ + k.val)))
          (t := Elig.filter (fun a => hat₂ a ≠ trueLab₂ a))
          (fun k hk => by
            have := (Finset.mem_filter.mp hk).2
            exact Finset.mem_filter.mpr ⟨this.1, this.2⟩)
          (fun a _ b _ hab => Fin.ext (by dsimp only at hab; omega))
        exact le_trans hinj hE_def
      have htot := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      omega
    have hex2 : ∃ m : Fin M₂', hammingDist (C₂ m) word ≤ t_err := ⟨m₂c, hdist⟩
    have hcand' : (if hex' : ∃ a : Fin (d / m + 1),
        6 * ((Finset.univ : Finset (Fin h)).filter (fun k =>
          (if ha : L ≤ a.val + k.val ∧ (a.val + k.val + L + 1) * m ≤ n + d then
            dec (fun t : Fin ((2 * L + 1) * m) =>
              y ⟨(a.val + k.val - L) * m + t.val, by
                have := ha.1; have := ha.2; have := t.isLt
                have h1 : (a.val + k.val - L) * m + (2 * L + 1) * m = (a.val + k.val + L + 1) * m := by
                  rw [← add_mul]; congr 1; omega
                omega⟩)
           else (⟨0, hM₁⟩, ⟨0, hM₂⟩)).2 ≠ z₂ ⟨k.val, by have := k.isLt; omega⟩)).card < h
      then (Classical.choose hex').val else 0) = q₀ := hcand
    simp_rw [hcand']
    rw [dif_pos hex2]
    by_contra hne
    have hgt := hpack₂ h2 (Classical.choose hex2) m₂c hne
    have htri := hammingDist_triangle (C₂ (Classical.choose hex2)) word (C₂ m₂c)
    have h1' := Classical.choose_spec hex2
    rw [hammingDist_comm word (C₂ m₂c)] at htri
    omega

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
