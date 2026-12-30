import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.StochRealize
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Non-Asymptotic `d`-Hash Parallel Binning Collision Lemma (`HashBinning`)

Proves the self-contained `O(n^{-1/2})` random-hash collision bound over all `2^d` agreement
subsets used in both Theorem 2(a) (`clconv RparStoch P ⊆ E(P)`) and Theorem 1(a) (universal
binning-closure `B_t(v) ∈ E(P)` via `d = 1`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### Uniform random `d`-hash collision probability -/

/-- Space of `d`-tuples of hash functions `B_l : A l → Fin (K l)`. -/
abbrev HashSpace {d : ℕ} (A : Fin d → Type) (K : Fin d → ℕ) :=
  ∀ l : Fin d, A l → Fin (K l)

/-- Exact single-coordinate collision count: for `a ≠ a'`, exactly `|Fin K|^(|A| - 1)` of the
    `|Fin K|^|A|` functions `b : A → Fin K` satisfy `b a' = b a`. -/
lemma single_hash_collision_avg {α : Type*} [Fintype α] [DecidableEq α]
    {K : ℕ} (hK : 1 ≤ K) (a a' : α) :
    (∑ b : α → Fin K, if b a' = b a then (1 : ℝ) else 0) /
        (Fintype.card (α → Fin K) : ℝ) =
      if a' = a then 1 else (K : ℝ)⁻¹ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcard_pos : (0 : ℝ) < (Fintype.card (α → Fin K) : ℝ) := by
    have : 0 < Fintype.card (α → Fin K) := by
      rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_pos hK
    exact_mod_cast this
  by_cases ha : a' = a
  · subst ha
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self hcard_pos.ne'
  · rw [if_neg ha]
    -- Partition `α → Fin K` into `K` equal-size fibers by `b a' - b a` (using `Fin K` addition!).
    -- Specifically, shifting `b` at `a'` by `c : Fin K` (leaving all other inputs fixed)
    -- is a bijection sending `{b | b a' = b a}` to `{b | b a' = b a + c}`.
    have hK_ne : NeZero K := ⟨by omega⟩
    let shift : Fin K → (α → Fin K) ≃ (α → Fin K) := fun c =>
      { toFun := fun b x => if x = a' then b x + c else b x
        invFun := fun b x => if x = a' then b x - c else b x
        left_inv := fun b => by funext x; by_cases h : x = a' <;> simp [h]
        right_inv := fun b => by funext x; by_cases h : x = a' <;> simp [h] }
    have hfiber_eq : ∀ c : Fin K,
        (∑ b : α → Fin K, if b a' = b a + c then (1 : ℝ) else 0) =
        ∑ b : α → Fin K, if b a' = b a then (1 : ℝ) else 0 := by
      intro c
      refine (Fintype.sum_equiv (shift c) _ _ fun b => ?_).symm
      simp only [shift, Equiv.coe_fn_mk, ↓reduceIte, if_neg (Ne.symm ha)]
      by_cases h : b a' = b a
      · rw [if_pos h, if_pos (by rw [h])]
      · have h' : b a' + c ≠ b a + c := fun heq => h (add_right_cancel heq)
        rw [if_neg h, if_neg h']
    have hsum_all : (K : ℝ) * (∑ b : α → Fin K, if b a' = b a then (1 : ℝ) else 0) =
        (Fintype.card (α → Fin K) : ℝ) := by
      calc (K : ℝ) * (∑ b : α → Fin K, if b a' = b a then (1 : ℝ) else 0)
          = ∑ _c : Fin K, (∑ b : α → Fin K, if b a' = b a then (1 : ℝ) else 0) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ c : Fin K, (∑ b : α → Fin K, if b a' = b a + c then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun c _ => (hfiber_eq c).symm
        _ = ∑ b : α → Fin K, ∑ c : Fin K, if b a' = b a + c then (1 : ℝ) else 0 :=
            Finset.sum_comm
        _ = ∑ _b : α → Fin K, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single (b a' - b a)]
            · simp
            · intro c _ hne
              have : b a' ≠ b a + c := fun h => hne (by rw [h]; abel)
              rw [if_neg this]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = (Fintype.card (α → Fin K) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [div_eq_iff hcard_pos.ne']
    field_simp [hKpos.ne']
    linarith

/-- Product collision probability over independent uniform hash tuples `B : HashSpace A K`. -/
lemma parallel_hash_collision_avg {d : ℕ} {A : Fin d → Type}
    [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    {K : Fin d → ℕ} (hK : ∀ l, 1 ≤ K l) (a a' : ∀ l : Fin d, A l) :
    (∑ B : HashSpace A K, if (fun l => B l (a' l)) = (fun l => B l (a l)) then (1 : ℝ) else 0) /
        (Fintype.card (HashSpace A K) : ℝ) =
      ∏ l : Fin d, (if a' l = a l then (1 : ℝ) else (K l : ℝ)⁻¹) := by
  have hprod_ind : ∀ B : HashSpace A K,
      (if (fun l => B l (a' l)) = (fun l => B l (a l)) then (1 : ℝ) else 0) =
      ∏ l : Fin d, (if B l (a' l) = B l (a l) then (1 : ℝ) else 0) := by
    intro B
    by_cases h : (fun l => B l (a' l)) = (fun l => B l (a l))
    · rw [if_pos h]
      symm
      exact Finset.prod_eq_one fun l _ => if_pos (congrFun h l)
    · rw [if_neg h]
      have hex : ∃ l : Fin d, B l (a' l) ≠ B l (a l) := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨l₀, hl₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ l₀) (if_neg hl₀)
  simp_rw [hprod_ind]
  have hcard_eq : (Fintype.card (HashSpace A K) : ℝ) =
      ∏ l : Fin d, (Fintype.card (A l → Fin (K l)) : ℝ) := by
    unfold HashSpace
    rw [Fintype.card_pi, Nat.cast_prod]
  rw [hcard_eq]
  rw [← Fintype.prod_sum (fun (l : Fin d) (b : A l → Fin (K l)) => if b (a' l) = b (a l) then (1 : ℝ) else 0),
    ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun l _ => single_hash_collision_avg (hK l) (a l) (a' l)

/-! ### Expected hashed entropy lower bound via Jensen for `-log₂` -/

/-- Exact bin-mass rewrite of hashed entropy:
    `H(B(V)) = ∑ a, if Q(a) ≤ 0 then 0 else Q(a) * (-log₂ (∑_{a': B(a') = B(a)} Q(a')))`. -/
lemma shannonEntropy_map_eq_sum_binMass {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (Q : ProbDist α) (g : α → β) :
    shannonEntropy (Q.map g) =
      ∑ a : α, if Q.pmf a ≤ 0 then 0
        else Q.pmf a * (-log2 (∑ a' : α, if g a' = g a then Q.pmf a' else 0)) := by
  unfold shannonEntropy
  have hterm : ∀ b : β, negPLogP ((Q.map g).pmf b) =
      ∑ a : α, if g a = b then
        (if Q.pmf a ≤ 0 then 0 else Q.pmf a * (-log2 (∑ a' : α, if g a' = g a then Q.pmf a' else 0)))
      else 0 := by
    intro b
    unfold negPLogP
    by_cases hb : (Q.map g).pmf b ≤ 0
    · rw [if_pos hb]
      have hb0 : (Q.map g).pmf b = 0 := le_antisymm hb ((Q.map g).nonneg b)
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hga : g a = b
      · rw [if_pos hga]
        have ha0 : Q.pmf a = 0 := by
          have hle : Q.pmf a ≤ (Q.map g).pmf b := by
            simp only [ProbDist.map]
            have := Finset.single_le_sum (f := fun a' => if g a' = b then Q.pmf a' else 0)
              (fun a' _ => by split_ifs; exact Q.nonneg a'; exact le_rfl) (Finset.mem_univ a)
            convert (by simpa [hga] using this) using 1
            refine Finset.sum_congr rfl fun a' _ => by split_ifs <;> rfl
          exact le_antisymm (by linarith) (Q.nonneg a)
        simp [ha0]
      · rw [if_neg hga]
    · rw [if_neg hb]
      have hsum_eq : -(Q.map g).pmf b * log2 ((Q.map g).pmf b) =
          ∑ a : α, if g a = b then Q.pmf a * (-log2 ((Q.map g).pmf b)) else 0 := by
        have : -(Q.map g).pmf b * log2 ((Q.map g).pmf b) =
            (Q.map g).pmf b * (-log2 ((Q.map g).pmf b)) := by ring
        rw [this]
        simp only [ProbDist.map]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hga : g a = b <;> simp [hga]
      rw [hsum_eq]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hga : g a = b
      · rw [if_pos hga, if_pos hga]
        by_cases ha : Q.pmf a ≤ 0
        · have ha0 : Q.pmf a = 0 := le_antisymm ha (Q.nonneg a)
          simp [ha0]
        · rw [if_neg ha]
          have hpmf : (Q.map g).pmf b = ∑ a' : α, if g a' = g a then Q.pmf a' else 0 := by
            rw [hga]; dsimp only [ProbDist.map]
            exact Finset.sum_congr rfl fun a' _ => by split_ifs <;> rfl
          rw [hpmf]
      · rw [if_neg hga, if_neg hga]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (g a)]
  · simp
  · intro b _ hne
    have : g a ≠ b := hne.symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Finite Jensen's inequality for `-log₂` on `(0, ∞)`. -/
lemma neg_log2_avg_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    -log2 ((∑ i : ι, f i) / (Fintype.card ι : ℝ)) ≤
      (∑ i : ι, (-log2 (f i))) / (Fintype.card ι : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set μ : ℝ := (∑ i : ι, f i) / (Fintype.card ι : ℝ)
  have hsum_pos : 0 < ∑ i : ι, f i := Finset.sum_pos (fun i _ => hf i) Finset.univ_nonempty
  have hμ_pos : 0 < μ := div_pos hsum_pos hcard_pos
  have hsum_le : ∑ i : ι, Real.log (f i / μ) ≤ 0 := by
    calc ∑ i : ι, Real.log (f i / μ)
        ≤ ∑ i : ι, (f i / μ - 1) := Finset.sum_le_sum fun i _ =>
            Real.log_le_sub_one_of_pos (div_pos (hf i) hμ_pos)
      _ = (∑ i : ι, f i) / μ - (Fintype.card ι : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      _ = 0 := by dsimp only [μ]; field_simp [hcard_pos.ne', hsum_pos.ne']; ring
  have hlog_sub : ∑ i : ι, Real.log (f i / μ) = (∑ i : ι, Real.log (f i)) - (Fintype.card ι : ℝ) * Real.log μ := by
    have h1 : ∑ i : ι, Real.log (f i / μ) = ∑ i : ι, (Real.log (f i) - Real.log μ) :=
      Finset.sum_congr rfl fun i _ => Real.log_div (hf i).ne' hμ_pos.ne'
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hj : -Real.log μ ≤ (∑ i : ι, (-Real.log (f i))) / (Fintype.card ι : ℝ) := by
    rw [le_div_iff₀ hcard_pos, Finset.sum_neg_distrib]
    linarith
  unfold log2
  have hL : -(Real.log μ / Real.log 2) = (-Real.log μ) / Real.log 2 := by ring
  have hR : (∑ i : ι, -(Real.log (f i) / Real.log 2)) / (Fintype.card ι : ℝ) =
      ((∑ i : ι, (-Real.log (f i))) / (Fintype.card ι : ℝ)) / Real.log 2 := by
    simp_rw [← neg_div, ← Finset.sum_div, div_div, mul_comm (Real.log 2)]
  rw [hL, hR]
  exact div_le_div_of_nonneg_right hj hlog2_pos.le

set_option maxHeartbeats 600000 in
/-- **Single-slice expected parallel-hash entropy lower bound**:
    For any distribution `Q` on `∀ l : Fin d, A l` and bin counts `K l ≥ 1`,
    the uniform average of `H(B(V))` over `B : HashSpace A K` is at least
    `∑ a, Q(a) * (inf'_{S ⊆ [d]} (-log₂ Q_S(a_S) + ∑_{l ∉ S} log₂ K l) - d)`. -/
lemma expected_parallel_hash_entropy_ge {d : ℕ} {A : Fin d → Type}
    [∀ l, Fintype (A l)] [∀ l, DecidableEq (A l)]
    (Q : ProbDist (∀ l : Fin d, A l)) {K : Fin d → ℕ} (hK : ∀ l, 1 ≤ K l) :
    (∑ B : HashSpace A K, shannonEntropy (Q.map (fun a l => B l (a l)))) /
        (Fintype.card (HashSpace A K) : ℝ) ≥
      (∑ a : ∀ l : Fin d, A l, if Q.pmf a ≤ 0 then 0 else
        Q.pmf a * Finset.univ.inf' Finset.univ_nonempty (fun S : Finset (Fin d) =>
          -log2 ((Q.map (fun v (l : S) => v l.1)).pmf (fun l : S => a l.1)) +
            ∑ l ∈ Sᶜ, log2 (K l : ℝ))) - (d : ℝ) := by
  classical
  have hneH : Nonempty (HashSpace A K) :=
    ⟨fun l _ => ⟨0, hK l⟩⟩
  have hcardH_pos : (0 : ℝ) < (Fintype.card (HashSpace A K) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Rewrite each H(B(V)) via shannonEntropy_map_eq_sum_binMass and swap sums
  simp_rw [shannonEntropy_map_eq_sum_binMass]
  rw [Finset.sum_comm, Finset.sum_div]
  have hsub_d : (∑ a : ∀ l : Fin d, A l, if Q.pmf a ≤ 0 then 0 else
        Q.pmf a * Finset.univ.inf' Finset.univ_nonempty (fun S : Finset (Fin d) =>
          -log2 ((Q.map (fun v (l : S) => v l.1)).pmf (fun l : S => a l.1)) +
            ∑ l ∈ Sᶜ, log2 (K l : ℝ))) - (d : ℝ) =
      ∑ a : ∀ l : Fin d, A l, if Q.pmf a ≤ 0 then 0 else
        Q.pmf a * (Finset.univ.inf' Finset.univ_nonempty (fun S : Finset (Fin d) =>
          -log2 ((Q.map (fun v (l : S) => v l.1)).pmf (fun l : S => a l.1)) +
            ∑ l ∈ Sᶜ, log2 (K l : ℝ)) - (d : ℝ)) := by
    have hd_sum : (d : ℝ) = ∑ a : ∀ l : Fin d, A l, if Q.pmf a ≤ 0 then 0 else Q.pmf a * (d : ℝ) := by
      have h1 : (∑ a : ∀ l : Fin d, A l, if Q.pmf a ≤ 0 then 0 else Q.pmf a * (d : ℝ)) =
          ∑ a : ∀ l : Fin d, A l, Q.pmf a * (d : ℝ) :=
        Finset.sum_congr rfl fun a _ => by
          by_cases h : Q.pmf a ≤ 0
          · have h0 : Q.pmf a = 0 := le_antisymm h (Q.nonneg a); simp [h, h0]
          · simp [h]
      rw [h1, ← Finset.sum_mul, Q.sum_one, one_mul]
    conv_lhs => rw [hd_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  rw [hsub_d]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : Q.pmf a ≤ 0
  · simp [ha]
  · rw [if_neg ha]
    have hapos : 0 < Q.pmf a := lt_of_not_ge ha
    have hpull : (∑ B : HashSpace A K,
          if Q.pmf a ≤ 0 then 0 else Q.pmf a * (-log2 (∑ a', if (fun l => B l (a' l)) = (fun l => B l (a l)) then Q.pmf a' else 0))) /
          (Fintype.card (HashSpace A K) : ℝ) =
        Q.pmf a * ((∑ B : HashSpace A K,
          (-log2 (∑ a', if (fun l => B l (a' l)) = (fun l => B l (a l)) then Q.pmf a' else 0))) /
          (Fintype.card (HashSpace A K) : ℝ)) := by
      simp only [ha, ↓reduceIte, ← Finset.mul_sum, mul_div_assoc]
    rw [hpull]
    refine mul_le_mul_of_nonneg_left ?_ hapos.le
    -- Apply Jensen for -log₂ over B
    have hMpos : ∀ B : HashSpace A K,
        0 < ∑ a' : ∀ l : Fin d, A l, if (fun l => B l (a' l)) = (fun l => B l (a l)) then Q.pmf a' else 0 := by
      intro B
      have hle : Q.pmf a ≤ ∑ a' : ∀ l : Fin d, A l,
          if (fun l => B l (a' l)) = (fun l => B l (a l)) then Q.pmf a' else 0 := by
        have := Finset.single_le_sum
          (f := fun a' => if (fun l => B l (a' l)) = (fun l => B l (a l)) then Q.pmf a' else 0)
          (fun a' _ => by split_ifs; exact Q.nonneg a'; exact le_rfl) (Finset.mem_univ a)
        simpa using this
      linarith
    have hj := neg_log2_avg_le
      (fun B : HashSpace A K => ∑ a' : ∀ l : Fin d, A l,
        if (fun l => B l (a' l)) = (fun l => B l (a l)) then Q.pmf a' else 0) hMpos
    refine le_trans ?_ hj
    -- Compute E_B[M(B, a)] via parallel_hash_collision_avg and bound by 2^d * sup'_S (Q_S(a_S) / K_{S^c})
    have hE_eq : (∑ B : HashSpace A K, ∑ a' : ∀ l : Fin d, A l,
          if (fun l => B l (a' l)) = (fun l => B l (a l)) then Q.pmf a' else 0) /
          (Fintype.card (HashSpace A K) : ℝ) =
        ∑ a' : ∀ l : Fin d, A l, Q.pmf a' *
          ∏ l : Fin d, (if a' l = a l then (1 : ℝ) else (K l : ℝ)⁻¹) := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun a' _ => ?_
      have hfactor : (∑ B : HashSpace A K,
            if (fun l => B l (a' l)) = (fun l => B l (a l)) then Q.pmf a' else 0) =
          Q.pmf a' * ∑ B : HashSpace A K,
            if (fun l => B l (a' l)) = (fun l => B l (a l)) then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
      rw [hfactor, mul_div_assoc, parallel_hash_collision_avg hK a a']
    have hE_pos : 0 < ∑ a' : ∀ l : Fin d, A l, Q.pmf a' *
        ∏ l : Fin d, (if a' l = a l then (1 : ℝ) else (K l : ℝ)⁻¹) := by
      rw [← hE_eq]
      exact div_pos (Finset.sum_pos (fun B _ => hMpos B) Finset.univ_nonempty) hcardH_pos
    -- Partition a' by agreement set S(a') := Finset.univ.filter (fun l => a' l = a l)
    let agree : (∀ l : Fin d, A l) → Finset (Fin d) := fun a' =>
      Finset.univ.filter fun l : Fin d => a' l = a l
    have hpart : (∑ a' : ∀ l : Fin d, A l, Q.pmf a' *
          ∏ l : Fin d, (if a' l = a l then (1 : ℝ) else (K l : ℝ)⁻¹)) =
        ∑ S : Finset (Fin d), (∏ l ∈ Sᶜ, (K l : ℝ)⁻¹) *
          (∑ a' : ∀ l : Fin d, A l, if agree a' = S then Q.pmf a' else 0) := by
      have hrew : ∀ a' : ∀ l : Fin d, A l,
          Q.pmf a' * ∏ l : Fin d, (if a' l = a l then (1 : ℝ) else (K l : ℝ)⁻¹) =
          ∑ S : Finset (Fin d), (∏ l ∈ Sᶜ, (K l : ℝ)⁻¹) * (if agree a' = S then Q.pmf a' else 0) := by
        intro a'
        rw [Finset.sum_eq_single (agree a')]
        · simp only [↓reduceIte, mul_comm (Q.pmf a')]
          congr 1
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l : Fin d => a' l = a l)]
          have h1 : ∏ l ∈ Finset.univ.filter (fun l : Fin d => a' l = a l),
              (if a' l = a l then (1 : ℝ) else (K l : ℝ)⁻¹) = 1 :=
            Finset.prod_eq_one fun l hl => if_pos (Finset.mem_filter.mp hl).2
          have h2 : Finset.univ.filter (fun l : Fin d => ¬ a' l = a l) = (agree a')ᶜ := by
            ext l; simp [agree]
          rw [h1, one_mul, h2]
          exact Finset.prod_congr rfl fun l hl => if_neg (by simpa [agree] using hl)
        · intro S _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
    have hE_le : (∑ a' : ∀ l : Fin d, A l, Q.pmf a' *
          ∏ l : Fin d, (if a' l = a l then (1 : ℝ) else (K l : ℝ)⁻¹)) ≤
        (2 : ℝ) ^ d * Finset.univ.sup' Finset.univ_nonempty (fun S : Finset (Fin d) =>
          (Q.map (fun v (l : S) => v l.1)).pmf (fun l : S => a l.1) * ∏ l ∈ Sᶜ, (K l : ℝ)⁻¹) := by
      rw [hpart]
      have hterm_le : ∀ S : Finset (Fin d),
          (∏ l ∈ Sᶜ, (K l : ℝ)⁻¹) * (∑ a' : ∀ l : Fin d, A l, if agree a' = S then Q.pmf a' else 0) ≤
          (Q.map (fun v (l : S) => v l.1)).pmf (fun l : S => a l.1) * ∏ l ∈ Sᶜ, (K l : ℝ)⁻¹ := by
        intro S
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun l _ => inv_nonneg.mpr (Nat.cast_nonneg _))
        simp only [ProbDist.map]
        refine Finset.sum_le_sum fun a' _ => ?_
        by_cases hS : agree a' = S
        · have hproj : (fun l : S => a' l.1) = (fun l : S => a l.1) := by
            funext ⟨l, hl⟩
            have : l ∈ agree a' := hS.symm ▸ hl
            exact (Finset.mem_filter.mp this).2
          rw [if_pos hS, if_pos hproj]
        · rw [if_neg hS]
          split_ifs; exact Q.nonneg a'; exact le_rfl
      calc ∑ S : Finset (Fin d), (∏ l ∈ Sᶜ, (K l : ℝ)⁻¹) *
              (∑ a' : ∀ l : Fin d, A l, if agree a' = S then Q.pmf a' else 0)
          ≤ ∑ S : Finset (Fin d),
              (Q.map (fun v (l : S) => v l.1)).pmf (fun l : S => a l.1) * ∏ l ∈ Sᶜ, (K l : ℝ)⁻¹ :=
            Finset.sum_le_sum fun S _ => hterm_le S
        _ ≤ ∑ _S : Finset (Fin d), Finset.univ.sup' Finset.univ_nonempty (fun S : Finset (Fin d) =>
              (Q.map (fun v (l : S) => v l.1)).pmf (fun l : S => a l.1) * ∏ l ∈ Sᶜ, (K l : ℝ)⁻¹) :=
            Finset.sum_le_sum fun S _ => Finset.le_sup' (fun S : Finset (Fin d) =>
              (Q.map (fun v (l : S) => v l.1)).pmf (fun l : S => a l.1) * ∏ l ∈ Sᶜ, (K l : ℝ)⁻¹) (Finset.mem_univ S)
        _ = (2 : ℝ) ^ d * _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    -- Apply -log₂ to hE_le
    rw [hE_eq]
    obtain ⟨S₀, _, hS₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun S : Finset (Fin d) =>
      (Q.map (fun v (l : S) => v l.1)).pmf (fun l : S => a l.1) * ∏ l ∈ Sᶜ, (K l : ℝ)⁻¹)
    have hQS₀_pos : 0 < (Q.map (fun v (l : S₀) => v l.1)).pmf (fun l : S₀ => a l.1) := by
      have hle : Q.pmf a ≤ (Q.map (fun v (l : S₀) => v l.1)).pmf (fun l : S₀ => a l.1) := by
        simp only [ProbDist.map]
        have := Finset.single_le_sum
          (f := fun a' => if (fun l : S₀ => a' l.1) = (fun l : S₀ => a l.1) then Q.pmf a' else 0)
          (fun a' _ => by split_ifs; exact Q.nonneg a'; exact le_rfl) (Finset.mem_univ a)
        convert (by simpa using this) using 1
        exact Finset.sum_congr rfl fun a' _ => by split_ifs <;> rfl
      linarith
    have hKS₀_pos : 0 < ∏ l ∈ S₀ᶜ, (K l : ℝ)⁻¹ :=
      Finset.prod_pos fun l _ => inv_pos.mpr (by exact_mod_cast hK l)
    have hlog_le : log2 (∑ a' : ∀ l : Fin d, A l, Q.pmf a' *
          ∏ l : Fin d, (if a' l = a l then (1 : ℝ) else (K l : ℝ)⁻¹)) ≤
        (d : ℝ) + log2 ((Q.map (fun v (l : S₀) => v l.1)).pmf (fun l : S₀ => a l.1)) -
          ∑ l ∈ S₀ᶜ, log2 (K l : ℝ) := by
      have h1 : log2 (∑ a' : ∀ l : Fin d, A l, Q.pmf a' *
            ∏ l : Fin d, (if a' l = a l then (1 : ℝ) else (K l : ℝ)⁻¹)) ≤
          log2 ((2 : ℝ) ^ d * ((Q.map (fun v (l : S₀) => v l.1)).pmf (fun l : S₀ => a l.1) *
            ∏ l ∈ S₀ᶜ, (K l : ℝ)⁻¹)) := by
        unfold log2
        refine div_le_div_of_nonneg_right (Real.log_le_log hE_pos ?_) hlog2_pos.le
        rw [← hS₀_eq]; exact hE_le
      have h2 : log2 ((2 : ℝ) ^ d * ((Q.map (fun v (l : S₀) => v l.1)).pmf (fun l : S₀ => a l.1) *
            ∏ l ∈ S₀ᶜ, (K l : ℝ)⁻¹)) =
          (d : ℝ) + log2 ((Q.map (fun v (l : S₀) => v l.1)).pmf (fun l : S₀ => a l.1)) -
            ∑ l ∈ S₀ᶜ, log2 (K l : ℝ) := by
        unfold log2
        rw [Real.log_mul (by positivity) (mul_pos hQS₀_pos hKS₀_pos).ne',
          Real.log_mul hQS₀_pos.ne' hKS₀_pos.ne',
          Real.log_pow, Real.log_prod (fun l _ => (inv_pos.mpr (by exact_mod_cast hK l)).ne')]
        simp_rw [Real.log_inv, Finset.sum_neg_distrib]
        rw [add_div, add_div, mul_div_cancel_right₀ _ hlog2_pos.ne', neg_div, Finset.sum_div]
        ring
      linarith
    have hinf_le : Finset.univ.inf' Finset.univ_nonempty (fun S : Finset (Fin d) =>
          -log2 ((Q.map (fun v (l : S) => v l.1)).pmf (fun l : S => a l.1)) +
            ∑ l ∈ Sᶜ, log2 (K l : ℝ)) ≤
        -log2 ((Q.map (fun v (l : S₀) => v l.1)).pmf (fun l : S₀ => a l.1)) +
          ∑ l ∈ S₀ᶜ, log2 (K l : ℝ) :=
      Finset.inf'_le (f := fun S : Finset (Fin d) =>
        -log2 ((Q.map (fun v (l : S) => v l.1)).pmf (fun l : S => a l.1)) +
          ∑ l ∈ Sᶜ, log2 (K l : ℝ)) (Finset.mem_univ S₀)
    linarith

/-! ### Deterministic upper bound & i.i.d. `O(√n)` simultaneous hash existence -/

/-- Deterministic upper bound: for EVERY hash tuple `B` and `K l ≤ 2^(n R l)`,
    `H(B(V^n) | Z^n) ≤ n * parallelPhi P R`. -/
lemma hash_condEntropy_le_n_parallelPhi {d : ℕ} {V : Fin d → Type} {Z : Type}
    [∀ l, Fintype (V l)] [Fintype Z]
    (P : ProbDist ((∀ l : Fin d, V l) × Z))
    (R : Fin d → ℝ) (n : ℕ) {K : Fin d → ℕ}
    (hK_ge : ∀ l, 1 ≤ K l) (hK_le : ∀ l, (K l : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R l))
    (B : HashSpace (fun l => Fin n → V l) K) :
    condEntropy ((prodDist P n).map (fun w =>
      ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2))) ≤
      (n : ℝ) * parallelPhi P R := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold parallelPhi
  obtain ⟨S, _, hSeq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun S : Finset (Fin d) =>
    condEntropy (P.map (fun t => ((fun l : S => t.1 l.1), t.2))) + ∑ l ∈ Sᶜ, R l)
  rw [hSeq, mul_add]
  -- Split B(V^n) into (B_S(V_S^n), B_{S^c}(V_{S^c}^n))
  let Pn := prodDist P n
  let eSplit : (∀ l : Fin d, Fin (K l)) ≃
      ((∀ l : S, Fin (K l.1)) × (∀ l : (Sᶜ : Finset (Fin d)), Fin (K l.1))) :=
    { toFun := fun b => (fun l => b l.1, fun l => b l.1)
      invFun := fun p l => if h : l ∈ S then p.1 ⟨l, h⟩ else p.2 ⟨l, Finset.mem_compl.mpr h⟩
      left_inv := fun b => by funext l; by_cases h : l ∈ S <;> simp [h]
      right_inv := fun ⟨p₁, p₂⟩ => by
        refine Prod.ext (funext fun ⟨l, hl⟩ => by simp [hl]) (funext fun ⟨l, hl⟩ => by
          have hnot : l ∉ S := Finset.mem_compl.mp hl
          simp [hnot]) }
  have h1 : condEntropy (Pn.map (fun w => ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2))) =
      condEntropy (Pn.map (fun w =>
        (((fun l : S => B l.1 (fun i => (w i).1 l.1)),
          (fun l : (Sᶜ : Finset (Fin d)) => B l.1 (fun i => (w i).1 l.1))), fun i => (w i).2))) := by
    have h := condEntropy_map_prodCongr
      (Pn.map (fun w => ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2)))
      eSplit (Equiv.refl (Fin n → Z))
    rw [InfoTheory.Bridge.map_comp_eq] at h
    exact h.symm
  rw [h1, condEntropy_chain_rule]
  -- Term 1: H(B_S(V_S^n) | Z^n) ≤ H(V_S^n | Z^n) = n * H(V_S | Z)
  have ht1 : condEntropy (Pn.map (fun w => ((fun l : S => B l.1 (fun i => (w i).1 l.1)), fun i => (w i).2))) ≤
      (n : ℝ) * condEntropy (P.map (fun t => ((fun l : S => t.1 l.1), t.2))) := by
    have hmap_le : condEntropy (Pn.map (fun w => ((fun l : S => B l.1 (fun i => (w i).1 l.1)), fun i => (w i).2))) ≤
        condEntropy (Pn.map (fun w => ((fun i (l : S) => (w i).1 l.1), fun i => (w i).2))) := by
      unfold condEntropy
      rw [map_pair_snd, map_pair_snd]
      have hsh : shannonEntropy (Pn.map (fun w => ((fun l : S => B l.1 (fun i => (w i).1 l.1)), fun i => (w i).2))) ≤
          shannonEntropy (Pn.map (fun w => ((fun i (l : S) => (w i).1 l.1), fun i => (w i).2))) := by
        have hc : Pn.map (fun w => ((fun l : S => B l.1 (fun i => (w i).1 l.1)), fun i => (w i).2)) =
            (Pn.map (fun w => ((fun i (l : S) => (w i).1 l.1), fun i => (w i).2))).map
              (fun wz => ((fun l : S => B l.1 (fun i => wz.1 i l)), wz.2)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hc]
        exact InfoTheory.Bridge.shannonEntropy_map_le _ _
      linarith
    have hid : condEntropy (Pn.map (fun w => ((fun i (l : S) => (w i).1 l.1), fun i => (w i).2))) =
        (n : ℝ) * condEntropy (P.map (fun t => ((fun l : S => t.1 l.1), t.2))) := by
      have hc : Pn.map (fun w => ((fun i (l : S) => (w i).1 l.1), fun i => (w i).2)) =
          (prodDist (P.map (fun t => ((fun l : S => t.1 l.1), t.2))) n).map
            (fun u => (fun i => (u i).1, fun i => (u i).2)) := by
        dsimp only [Pn]
        rw [← prodDist_map_coord P (fun t => ((fun l : S => t.1 l.1), t.2)) n,
          InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hc, condEntropy_prodDist_pair]
    linarith
  -- Term 2: H(B_{S^c}(V_{S^c}^n) | B_S, Z^n) ≤ log₂ |∀ l : Sᶜ, Fin (K l.1)| ≤ n * ∑ l ∈ Sᶜ, R l
  have ht2 : condEntropy (Pn.map (fun w =>
        ((fun l : (Sᶜ : Finset (Fin d)) => B l.1 (fun i => (w i).1 l.1)),
         ((fun l : S => B l.1 (fun i => (w i).1 l.1)), fun i => (w i).2)))) ≤
      (n : ℝ) * ∑ l ∈ Sᶜ, R l := by
    have hne : Nonempty (∀ l : (Sᶜ : Finset (Fin d)), Fin (K l.1)) := ⟨fun l => ⟨0, hK_ge l.1⟩⟩
    have hle := InfoTheory.Bridge.condEntropy_le_log2_card
      (Pn.map (fun w => ((fun l : (Sᶜ : Finset (Fin d)) => B l.1 (fun i => (w i).1 l.1)),
        ((fun l : S => B l.1 (fun i => (w i).1 l.1)), fun i => (w i).2))))
    have hcard : (Fintype.card (∀ l : (Sᶜ : Finset (Fin d)), Fin (K l.1)) : ℝ) = ∏ l ∈ Sᶜ, (K l : ℝ) := by
      rw [Fintype.card_pi, Finset.prod_coe_sort Sᶜ (fun l => Fintype.card (Fin (K l))),
        Nat.cast_prod]
      exact Finset.prod_congr rfl fun l _ => by simp
    rw [hcard] at hle
    have hlog_prod : log2 (∏ l ∈ Sᶜ, (K l : ℝ)) = ∑ l ∈ Sᶜ, log2 (K l : ℝ) := by
      unfold log2
      rw [Real.log_prod (fun l _ => (Nat.cast_pos.mpr (hK_ge l)).ne'), Finset.sum_div]
    rw [hlog_prod] at hle
    have hsum_le : ∑ l ∈ Sᶜ, log2 (K l : ℝ) ≤ (n : ℝ) * ∑ l ∈ Sᶜ, R l := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      have hKpos : (0 : ℝ) < (K l : ℝ) := by exact_mod_cast hK_ge l
      calc log2 (K l : ℝ) ≤ log2 ((2 : ℝ) ^ ((n : ℝ) * R l)) := by
            unfold log2; exact div_le_div_of_nonneg_right (Real.log_le_log hKpos (hK_le l)) hlog2_pos.le
        _ = (n : ℝ) * R l := by
            unfold log2
            rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), mul_div_cancel_right₀ _ hlog2_pos.ne']
    linarith
  linarith

/-- i.i.d. L1 concentration bound via Cauchy–Schwarz:
    for any `f : α → ℝ` and `n ≥ 1`,
    `E_{X^n}[|∑_i f(X_i) - n E[f]|] ≤ √n * √(E[(f(X) - E[f])²])`. -/
lemma iid_sum_abs_dev_le_sqrt {α : Type*} [Fintype α]
    (P : ProbDist α) (f : α → ℝ) (n : ℕ) :
    let μ := ∑ a : α, P.pmf a * f a
    let σsq := ∑ a : α, P.pmf a * (f a - μ) ^ 2
    (∑ x : Fin n → α, (prodDist P n).pmf x * |∑ i : Fin n, f (x i) - (n : ℝ) * μ|) ≤
      Real.sqrt ((n : ℝ) * σsq) := by
  intro μ σsq
  let g : α → ℝ := fun a => f a - μ
  have hg_mean : ∑ a : α, P.pmf a * g a = 0 := by
    dsimp only [g]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
    exact sub_self μ
  have hdev_eq : ∀ x : Fin n → α, (∑ i : Fin n, f (x i)) - (n : ℝ) * μ = ∑ i : Fin n, g (x i) := by
    intro x
    dsimp only [g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Variance of ∑_i g(X_i) under prodDist P n equals n * σsq
  have hvar : ∑ x : Fin n → α, (prodDist P n).pmf x * (∑ i : Fin n, g (x i)) ^ 2 = (n : ℝ) * σsq := by
    have hsq : ∀ x : Fin n → α, (∑ i : Fin n, g (x i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, g (x i) * g (x j) := fun x => by
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n,
        (∑ x : Fin n → α, ∑ j : Fin n, (prodDist P n).pmf x * (g (x i) * g (x j))) = σsq := by
      intro i
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · -- Diagonal i = j: E[g(X_i)^2] = σsq
        have hmarg : ∑ x : Fin n → α, (prodDist P n).pmf x * (g (x i) * g (x i)) =
            ∑ a : α, ((prodDist P n).map (fun x => x i)).pmf a * (g a * g a) := by
          simp only [ProbDist.map, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (x i)]
          · simp
          · intro a _ hne
            have : x i ≠ a := hne.symm
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hcoord : (prodDist P n).map (fun x => x i) = P := by
          classical
          apply ProbDist.ext_pmf; funext a
          simp only [ProbDist.map, prodDist]
          have h1 : (∑ x : Fin n → α, if x i = a then ∏ k : Fin n, P.pmf (x k) else 0) =
              ∑ x : Fin n → α, ∏ k : Fin n, (if k = i then (if x k = a then P.pmf (x k) else 0) else P.pmf (x k)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x i = a
            · rw [if_pos hx]
              refine Finset.prod_congr rfl fun k _ => ?_
              by_cases hk : k = i
              · subst hk; simp [hx]
              · simp [hk]
            · rw [if_neg hx]
              symm
              exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hx])
          rw [h1, ← Fintype.prod_sum (fun k y => if k = i then (if y = a then P.pmf y else 0) else P.pmf y)]
          rw [Finset.prod_eq_single i]
          · simp only [↓reduceIte]
            rw [Finset.sum_eq_single a]
            · simp
            · intro a' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro k _ hne; simp [hne, P.sum_one]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hmarg, hcoord]
        refine Finset.sum_congr rfl fun a _ => by dsimp only [g]; ring
      · -- Off-diagonal j ≠ i: E[g(X_i) g(X_j)] = E[g(X_i)] * E[g(X_j)] = 0
        intro j _ hne
        have hfac : (∑ x : Fin n → α, (prodDist P n).pmf x * (g (x i) * g (x j))) =
            ∑ x : Fin n → α, ∏ k : Fin n,
              (if k = i then P.pmf (x k) * g (x k)
               else if k = j then P.pmf (x k) * g (x k)
               else P.pmf (x k)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [prodDist]
          have hsplit : ∀ k : Fin n,
              (if k = i then P.pmf (x k) * g (x k)
               else if k = j then P.pmf (x k) * g (x k)
               else P.pmf (x k)) =
              P.pmf (x k) * (if k = i then g (x k) else if k = j then g (x k) else 1) := by
            intro k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj]
          simp_rw [hsplit, Finset.prod_mul_distrib]
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          rw [if_pos rfl]
          rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)]
          rw [if_neg hne, if_pos rfl]
          have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
              (if k = i then g (x k) else if k = j then g (x k) else 1) = 1 :=
            Finset.prod_eq_one fun k hk => by
              have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
              have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp [hki, hkj]
          rw [hrest, mul_one]
        rw [hfac, ← Fintype.prod_sum (fun k y => if k = i then P.pmf y * g y
            else if k = j then P.pmf y * g y else P.pmf y)]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hg_mean])
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Cauchy–Schwarz: (∑ p_x |y_x|)² ≤ (∑ p_x) * (∑ p_x y_x²) = n * σsq
  have hcs : (∑ x : Fin n → α, (prodDist P n).pmf x * |∑ i : Fin n, g (x i)|) ^ 2 ≤
      (n : ℝ) * σsq := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → α))
      (fun x => Real.sqrt ((prodDist P n).pmf x))
      (fun x => Real.sqrt ((prodDist P n).pmf x) * |∑ i : Fin n, g (x i)|)
    have hlhs : ∑ x : Fin n → α, Real.sqrt ((prodDist P n).pmf x) *
        (Real.sqrt ((prodDist P n).pmf x) * |∑ i : Fin n, g (x i)|) =
        ∑ x : Fin n → α, (prodDist P n).pmf x * |∑ i : Fin n, g (x i)| := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt ((prodDist P n).nonneg x)]
    have hrhs1 : ∑ x : Fin n → α, (Real.sqrt ((prodDist P n).pmf x)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt ((prodDist P n).nonneg _)]
      exact (prodDist P n).sum_one
    have hrhs2 : ∑ x : Fin n → α, (Real.sqrt ((prodDist P n).pmf x) * |∑ i : Fin n, g (x i)|) ^ 2 =
        (n : ℝ) * σsq := by
      rw [← hvar]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_pow, Real.sq_sqrt ((prodDist P n).nonneg x), sq_abs]
    rw [hlhs, hrhs1, hrhs2, one_mul] at h1
    exact h1
  simp_rw [hdev_eq]
  exact Real.le_sqrt_of_sq_le hcs

/-- **Expected `O(√n)` parallel-hash deficit bound for a single side observation `Z`**:
    For any `P : ProbDist ((∀ l : Fin d, V l) × Z)` and rates `R l ≥ 0`, there exists a constant
    `C ≥ 0` (independent of `n`) such that for every `n ≥ 1` and `K l := max 1 ⌊2^(n R l)⌋`,
    `E_B[n * parallelPhi P R - H(B(V^n) | Z^n)] ≤ 2 d + C * √n`. -/
theorem expected_parallel_hash_deficit_le {d : ℕ} {V : Fin d → Type} {Z : Type}
    [∀ l, Fintype (V l)] [∀ l, DecidableEq (V l)] [Fintype Z] [DecidableEq Z]
    (P : ProbDist ((∀ l : Fin d, V l) × Z)) (R : Fin d → ℝ) (hR : ∀ l, 0 ≤ R l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n →
      let K : Fin d → ℕ := fun l => Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R l)))
      (n : ℝ) * parallelPhi P R -
        (∑ B : HashSpace (fun l => Fin n → V l) K,
          condEntropy ((prodDist P n).map (fun w =>
            ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2)))) /
          (Fintype.card (HashSpace (fun l => Fin n → V l) K) : ℝ) ≤
        2 * (d : ℝ) + C * Real.sqrt (n : ℝ) := by
  classical
  have ⟨t₀⟩ := probDist_nonempty P
  have _ : ∀ l : Fin d, Nonempty (V l) := fun l => ⟨t₀.1 l⟩
  have _ : Nonempty Z := ⟨t₀.2⟩
  -- For each subset S, define the single-letter conditional self-information f_S(v, z) = -log₂ P(v_S | z)
  let PS : ∀ S : Finset (Fin d), ProbDist ((∀ l : S, V l.1) × Z) :=
    fun S => P.map (fun t => ((fun l : S => t.1 l.1), t.2))
  let fS : ∀ S : Finset (Fin d), ((∀ l : Fin d, V l) × Z) → ℝ := fun S t =>
    if (PS S).pmf ((fun l : S => t.1 l.1), t.2) ≤ 0 then 0
    else -log2 ((PS S).pmf ((fun l : S => t.1 l.1), t.2) / (PS S).snd.pmf t.2)
  let σsq : Finset (Fin d) → ℝ := fun S =>
    let μ := ∑ t, P.pmf t * fS S t
    ∑ t, P.pmf t * (fS S t - μ) ^ 2
  refine ⟨∑ S : Finset (Fin d), Real.sqrt (σsq S),
    Finset.sum_nonneg fun S _ => Real.sqrt_nonneg _, fun n hn => ?_⟩
  intro K
  have hK_ge1 : ∀ l, 1 ≤ K l := fun l => Nat.le_max_left _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hneH : Nonempty (HashSpace (fun l => Fin n → V l) K) :=
    ⟨fun l _ => ⟨0, hK_ge1 l⟩⟩
  have hcardH_pos : (0 : ℝ) < (Fintype.card (HashSpace (fun l => Fin n → V l) K) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  -- Step 1: log₂ (K l) ≥ n * R l - 1 for every l
  have hlogK_ge : ∀ l : Fin d, (n : ℝ) * R l - 1 ≤ log2 (K l : ℝ) := by
    intro l
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R l) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) (hR l))
    have hK_gt : (2 : ℝ) ^ ((n : ℝ) * R l) / 2 ≤ (K l : ℝ) := by
      have hfl : (2 : ℝ) ^ ((n : ℝ) * R l) - 1 < (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R l)) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hK_ge_fl : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R l)) : ℝ) ≤ (K l : ℝ) :=
        Nat.cast_le.mpr (Nat.le_max_right _ _)
      have hK_ge_1 : (1 : ℝ) ≤ (K l : ℝ) := by exact_mod_cast hK_ge1 l
      by_cases h2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R l)
      · linarith
      · linarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R l) / 2 := by positivity
    calc (n : ℝ) * R l - 1
        = log2 ((2 : ℝ) ^ ((n : ℝ) * R l) / 2) := by
          unfold log2
          rw [Real.log_div (Real.rpow_pos_of_pos (by norm_num) _).ne' (by norm_num),
            Real.log_rpow (by norm_num : (0 : ℝ) < 2), sub_div,
            mul_div_cancel_right₀ _ hlog2_pos.ne', div_self hlog2_pos.ne']
      _ ≤ log2 (K l : ℝ) := by
          unfold log2; exact div_le_div_of_nonneg_right (Real.log_le_log hpos hK_gt) hlog2_pos.le
  -- Step 2: Mean of fS S under P equals condEntropy (PS S)
  have hfS_mean : ∀ S : Finset (Fin d), ∑ t, P.pmf t * fS S t = condEntropy (PS S) := by
    intro S
    have hpush : ∑ t, P.pmf t * fS S t =
        ∑ uz : (∀ l : S, V l.1) × Z,
          if (PS S).pmf uz ≤ 0 then 0 else (PS S).pmf uz * (-log2 ((PS S).pmf uz / (PS S).snd.pmf uz.2)) := by
      have hstep : ∀ uz : (∀ l : S, V l.1) × Z,
          (if (PS S).pmf uz ≤ 0 then 0
           else (PS S).pmf uz * (-log2 ((PS S).pmf uz / (PS S).snd.pmf uz.2))) =
          ∑ t, if ((fun l : S => t.1 l.1), t.2) = uz then P.pmf t * fS S t else 0 := by
        intro uz
        by_cases huz : (PS S).pmf uz ≤ 0
        · rw [if_pos huz]
          symm
          refine Finset.sum_eq_zero fun t _ => ?_
          by_cases hteq : ((fun l : S => t.1 l.1), t.2) = uz
          · rw [if_pos hteq]; dsimp only [fS]; rw [hteq, if_pos huz, mul_zero]
          · rw [if_neg hteq]
        · rw [if_neg huz]
          have hpmf : (PS S).pmf uz = ∑ t, if ((fun l : S => t.1 l.1), t.2) = uz then P.pmf t else 0 := by
            dsimp only [PS, ProbDist.map]
            refine Finset.sum_congr rfl fun t _ => by split_ifs <;> rfl
          have hmul : (PS S).pmf uz * (-log2 ((PS S).pmf uz / (PS S).snd.pmf uz.2)) =
              (∑ t, if ((fun l : S => t.1 l.1), t.2) = uz then P.pmf t else 0) *
                (-log2 ((PS S).pmf uz / (PS S).snd.pmf uz.2)) := by rw [hpmf]
          rw [hmul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hteq : ((fun l : S => t.1 l.1), t.2) = uz
          · have htz : t.2 = uz.2 := (Prod.mk.inj hteq).2
            rw [if_pos hteq, if_pos hteq]; dsimp only [fS]; rw [hteq, htz, if_neg huz]
          · rw [if_neg hteq, if_neg hteq, zero_mul]
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single ((fun l : S => t.1 l.1), t.2)]
      · simp
      · intro uz _ hne
        have : ((fun l : S => t.1 l.1), t.2) ≠ uz := hne.symm
        rw [if_neg this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpush]
    obtain ⟨slice, hslice, hce⟩ := condEntropy_eq_sum_slice (PS S)
    rw [hce, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : 0 < (PS S).snd.pmf z
    · unfold shannonEntropy
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hslice z u hz]
      by_cases hu : (PS S).pmf (u, z) ≤ 0
      · have hu0 : (PS S).pmf (u, z) = 0 := le_antisymm hu ((PS S).nonneg _)
        simp [hu0, negPLogP]
      · have hupos : 0 < (PS S).pmf (u, z) := lt_of_not_ge hu
        have hdivpos : 0 < (PS S).pmf (u, z) / (PS S).snd.pmf z := div_pos hupos hz
        simp only [hu, ↓reduceIte, negPLogP, not_le.mpr hdivpos]
        field_simp [hz.ne']
    · have hz0 : (PS S).snd.pmf z = 0 := le_antisymm (not_lt.mp hz) ((PS S).snd.nonneg z)
      rw [hz0, zero_mul]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hu0 : (PS S).pmf (u, z) = 0 := by
        have hle : (PS S).pmf (u, z) ≤ (PS S).snd.pmf z :=
          Finset.single_le_sum (fun u' _ => (PS S).nonneg (u', z)) (Finset.mem_univ u)
        exact le_antisymm (by linarith) ((PS S).nonneg _)
      simp [hu0]
  -- Step 3: Slice (prodDist P n) by z : Fin n → Z and apply expected_parallel_hash_entropy_ge!
  let Pn := prodDist P n
  let Qpair : ProbDist ((∀ l : Fin d, Fin n → V l) × (Fin n → Z)) :=
    Pn.map (fun w => ((fun l i => (w i).1 l), fun i => (w i).2))
  obtain ⟨sliceZ, hsliceZ, hce_Qpair⟩ := condEntropy_eq_sum_slice Qpair
  -- For each B, condEntropy of hashed pair equals ∑ z, Qpair.snd(z) * H(B(sliceZ z))!
  have hB_slice : ∀ B : HashSpace (fun l => Fin n → V l) K,
      condEntropy (Pn.map (fun w => ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2))) =
      ∑ z : Fin n → Z, Qpair.snd.pmf z *
        shannonEntropy ((sliceZ z).map (fun a l => B l (a l))) := by
    intro B
    let QB := Qpair.map (fun az => ((fun l => B l (az.1 l)), az.2))
    have hQBeq : Pn.map (fun w => ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2)) = QB := by
      dsimp only [QB, Qpair]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hQBeq]
    have _ : Nonempty (∀ l : Fin d, Fin (K l)) := ⟨fun l => ⟨0, hK_ge1 l⟩⟩
    obtain ⟨sliceB, hsliceB, hceB⟩ := condEntropy_eq_sum_slice QB
    rw [hceB]
    have hQBsnd : QB.snd = Qpair.snd := by
      dsimp only [QB]; rw [map_pair_snd, snd_eq_map]
    rw [hQBsnd]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : 0 < Qpair.snd.pmf z
    · congr 1
      have hmap_slice : sliceB z = (sliceZ z).map (fun a l => B l (a l)) := by
        apply ProbDist.ext_pmf
        funext b
        rw [hsliceB z b (by rwa [hQBsnd]), hQBsnd]
        have hsum : QB.pmf (b, z) =
            ∑ a : ∀ l : Fin d, Fin n → V l,
              if (fun l => B l (a l)) = b then Qpair.pmf (a, z) else 0 := by
          simp only [QB, ProbDist.map]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single z]
          · by_cases h : (fun l => B l (a l)) = b <;> simp [h]
          · intro z' _ hne
            have : ((fun l => B l (a l)), z') ≠ (b, z) := fun h => hne (Prod.mk.inj h).2
            rw [if_neg this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, Finset.sum_div]
        simp only [ProbDist.map]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : (fun l => B l (a l)) = b
        · rw [if_pos h, if_pos h, hsliceZ z a hz]
        · rw [if_neg h, if_neg h, zero_div]
      rw [hmap_slice]
    · have hz0 : Qpair.snd.pmf z = 0 := le_antisymm (not_lt.mp hz) (Qpair.snd.nonneg z)
      simp [hz0]
  -- Average hB_slice over B and apply expected_parallel_hash_entropy_ge on each sliceZ z!
  have havg_ge : (∑ B : HashSpace (fun l => Fin n → V l) K,
        condEntropy (Pn.map (fun w => ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2)))) /
        (Fintype.card (HashSpace (fun l => Fin n → V l) K) : ℝ) ≥
      (∑ z : Fin n → Z, Qpair.snd.pmf z *
        (∑ a : ∀ l : Fin d, Fin n → V l, if (sliceZ z).pmf a ≤ 0 then 0 else
          (sliceZ z).pmf a * Finset.univ.inf' Finset.univ_nonempty (fun S : Finset (Fin d) =>
            -log2 (((sliceZ z).map (fun v (l : S) => v l.1)).pmf (fun l : S => a l.1)) +
              ∑ l ∈ Sᶜ, log2 (K l : ℝ)))) - (d : ℝ) := by
    simp_rw [hB_slice]
    rw [Finset.sum_comm, Finset.sum_div]
    have hsub_d : (∑ z : Fin n → Z, Qpair.snd.pmf z *
          (∑ a : ∀ l : Fin d, Fin n → V l, if (sliceZ z).pmf a ≤ 0 then 0 else
            (sliceZ z).pmf a * Finset.univ.inf' Finset.univ_nonempty (fun S : Finset (Fin d) =>
              -log2 (((sliceZ z).map (fun v (l : S) => v l.1)).pmf (fun l : S => a l.1)) +
                ∑ l ∈ Sᶜ, log2 (K l : ℝ)))) - (d : ℝ) =
        ∑ z : Fin n → Z, Qpair.snd.pmf z *
          ((∑ a : ∀ l : Fin d, Fin n → V l, if (sliceZ z).pmf a ≤ 0 then 0 else
            (sliceZ z).pmf a * Finset.univ.inf' Finset.univ_nonempty (fun S : Finset (Fin d) =>
              -log2 (((sliceZ z).map (fun v (l : S) => v l.1)).pmf (fun l : S => a l.1)) +
                ∑ l ∈ Sᶜ, log2 (K l : ℝ))) - (d : ℝ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Qpair.snd.sum_one, one_mul]
    rw [hsub_d]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (expected_parallel_hash_entropy_ge (sliceZ z) hK_ge1)
      (Qpair.snd.nonneg z)
  -- Step 4: Identify `-log₂ ((sliceZ z)_S (a_S))` with `∑ i : Fin n, fS S (w i)` on positive-mass w!
  have hQpair_pmf : ∀ (w : Fin n → (∀ l : Fin d, V l) × Z),
      Qpair.pmf ((fun l i => (w i).1 l), fun i => (w i).2) = Pn.pmf w := by
    intro w
    dsimp only [Qpair]; simp only [ProbDist.map]
    rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hne
      have : ((fun l i => (w' i).1 l), fun i => (w' i).2) ≠ ((fun l i => (w i).1 l), fun i => (w i).2) := by
        intro h; apply hne; funext i
        refine Prod.ext (funext fun l => ?_) (congrFun (Prod.mk.inj h).2 i)
        exact congrFun (congrFun (Prod.mk.inj h).1 l) i
      rw [if_neg this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQpair_snd_pmf : ∀ z : Fin n → Z, Qpair.snd.pmf z = ∏ i : Fin n, P.snd.pmf (z i) := by
    intro z
    have h1 : Qpair.snd = prodDist P.snd n := by
      dsimp only [Qpair]; rw [map_pair_snd, prodDist_map_coord, snd_eq_map]
    rw [h1]; rfl
  have hslice_S_pmf : ∀ (w : Fin n → (∀ l : Fin d, V l) × Z) (S : Finset (Fin d)),
      0 < Pn.pmf w →
      ((sliceZ (fun i => (w i).2)).map (fun v (l : S) => v l.1)).pmf (fun (l : S) (i : Fin n) => (w i).1 l.1) =
        ∏ i : Fin n, ((PS S).pmf ((fun l : S => (w i).1 l.1), (w i).2) / (PS S).snd.pmf (w i).2) := by
    intro w S hwpos
    have hzpos : 0 < Qpair.snd.pmf (fun i => (w i).2) := by
      have hle : Qpair.pmf ((fun l i => (w i).1 l), fun i => (w i).2) ≤ Qpair.snd.pmf (fun i => (w i).2) :=
        Finset.single_le_sum (fun a _ => Qpair.nonneg _) (Finset.mem_univ _)
      rw [hQpair_pmf w] at hle; linarith
    simp only [ProbDist.map]
    -- Push sum through sliceZ via hsliceZ
    have hsum_eq : (∑ a : ∀ l : Fin d, Fin n → V l,
          if (fun l : S => a l.1) = (fun (l : S) (i : Fin n) => (w i).1 l.1) then (sliceZ (fun i => (w i).2)).pmf a else 0) =
        (∑ a : ∀ l : Fin d, Fin n → V l,
          if (fun l : S => a l.1) = (fun (l : S) (i : Fin n) => (w i).1 l.1) then Qpair.pmf (a, fun i => (w i).2) else 0) /
          Qpair.snd.pmf (fun i => (w i).2) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : (fun l : S => a l.1) = (fun (l : S) (i : Fin n) => (w i).1 l.1)
      · rw [if_pos h, if_pos h, hsliceZ _ a hzpos]
      · rw [if_neg h, if_neg h, zero_div]
    trans (∑ a : ∀ l : Fin d, Fin n → V l,
        if (fun l : S => a l.1) = (fun (l : S) (i : Fin n) => (w i).1 l.1) then (sliceZ fun i => (w i).2).pmf a else 0)
    · refine Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl
    rw [hsum_eq, hQpair_snd_pmf]
    have hnum : (∑ a : ∀ l : Fin d, Fin n → V l,
          if (fun l : S => a l.1) = (fun (l : S) (i : Fin n) => (w i).1 l.1) then Qpair.pmf (a, fun i => (w i).2) else 0) =
        ∏ i : Fin n, (PS S).pmf ((fun l : S => (w i).1 l.1), (w i).2) := by
      -- Re-index Qpair on (a, z) as prodDist P n
      have h1 : (∑ a : ∀ l : Fin d, Fin n → V l,
            if (fun l : S => a l.1) = (fun (l : S) (i : Fin n) => (w i).1 l.1) then Qpair.pmf (a, fun i => (w i).2) else 0) =
          (Qpair.map (fun az => ((fun l : S => az.1 l.1), az.2))).pmf ((fun (l : S) (i : Fin n) => (w i).1 l.1), fun i => (w i).2) := by
        simp only [ProbDist.map, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single (fun i => (w i).2)]
        · by_cases h : (fun l : S => a l.1) = (fun (l : S) (i : Fin n) => (w i).1 l.1) <;> simp [h]
        · intro z' _ hne
          have : ((fun l : S => a l.1), z') ≠ ((fun (l : S) (i : Fin n) => (w i).1 l.1), fun i => (w i).2) :=
            fun h => hne (Prod.mk.inj h).2
          rw [if_neg this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]
      have h2 : Qpair.map (fun az => ((fun l : S => az.1 l.1), az.2)) =
          (prodDist (PS S) n).map (fun u => ((fun l i => (u i).1 l), fun i => (u i).2)) := by
        dsimp only [Qpair, PS, Pn]
        rw [← prodDist_map_coord, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [h2]
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (fun i => ((fun l : S => (w i).1 l.1), (w i).2))]
      · simp [prodDist]
      · intro u _ hne
        have : ((fun l i => (u i).1 l), fun i => (u i).2) ≠ ((fun (l : S) (i : Fin n) => (w i).1 l.1), fun i => (w i).2) := by
          intro h; apply hne; funext i
          refine Prod.ext (funext fun l => ?_) (congrFun (Prod.mk.inj h).2 i)
          exact congrFun (congrFun (Prod.mk.inj h).1 l) i
        rw [if_neg this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPS_snd : (PS S).snd = P.snd := by
      dsimp only [PS]; rw [map_pair_snd, snd_eq_map]
    rw [hnum, hPS_snd, ← Finset.prod_div_distrib]
  -- Step 5: Rewrite the double sum over (z, a) in havg_ge as a sum over w : Fin n → (∀ l, V l) × Z
  have hsum_w : (∑ z : Fin n → Z, Qpair.snd.pmf z *
        (∑ a : ∀ l : Fin d, Fin n → V l, if (sliceZ z).pmf a ≤ 0 then 0 else
          (sliceZ z).pmf a * Finset.univ.inf' Finset.univ_nonempty (fun S : Finset (Fin d) =>
            -log2 (((sliceZ z).map (fun v (l : S) => v l.1)).pmf (fun l : S => a l.1)) +
              ∑ l ∈ Sᶜ, log2 (K l : ℝ)))) =
      ∑ w : Fin n → (∀ l : Fin d, V l) × Z, Pn.pmf w *
        Finset.univ.inf' Finset.univ_nonempty (fun S : Finset (Fin d) =>
          (∑ i : Fin n, fS S (w i)) + ∑ l ∈ Sᶜ, log2 (K l : ℝ)) := by
    let eW : (Fin n → (∀ l : Fin d, V l) × Z) ≃ ((∀ l : Fin d, Fin n → V l) × (Fin n → Z)) :=
      { toFun := fun w => ((fun l i => (w i).1 l), fun i => (w i).2)
        invFun := fun az i => (fun l => az.1 l i, az.2 i)
        left_inv := fun w => rfl
        right_inv := fun az => rfl }
    simp_rw [Finset.mul_sum]
    trans (∑ az : ((∀ l : Fin d, Fin n → V l) × (Fin n → Z)),
      Qpair.snd.pmf az.2 *
        (if (sliceZ az.2).pmf az.1 ≤ 0 then 0 else
          (sliceZ az.2).pmf az.1 * Finset.univ.inf' Finset.univ_nonempty (fun S : Finset (Fin d) =>
            -log2 (((sliceZ az.2).map (fun v (l : S) => v l.1)).pmf (fun l : S => az.1 l.1)) +
              ∑ l ∈ Sᶜ, log2 (K l : ℝ))))
    · exact (Fintype.sum_prod_type_right (fun az : ((∀ l : Fin d, Fin n → V l) × (Fin n → Z)) =>
        Qpair.snd.pmf az.2 *
          (if (sliceZ az.2).pmf az.1 ≤ 0 then 0 else
            (sliceZ az.2).pmf az.1 * Finset.univ.inf' Finset.univ_nonempty (fun S : Finset (Fin d) =>
              -log2 (((sliceZ az.2).map (fun v (l : S) => v l.1)).pmf (fun l : S => az.1 l.1)) +
                ∑ l ∈ Sᶜ, log2 (K l : ℝ))))).symm
    · refine Fintype.sum_equiv eW.symm _ _ fun ⟨a, z⟩ => ?_
      set w := eW.symm (a, z)
      have hw_eq : ((fun l i => (w i).1 l), fun i => (w i).2) = (a, z) := eW.apply_symm_apply (a, z)
      have hPnw : Pn.pmf w = Qpair.pmf (a, z) := by
        rw [← hQpair_pmf w, hw_eq]
      by_cases hpos : 0 < Pn.pmf w
      · have hzpos : 0 < Qpair.snd.pmf z := by
          have hle : Qpair.pmf (a, z) ≤ Qpair.snd.pmf z :=
            Finset.single_le_sum (fun a' _ => Qpair.nonneg _) (Finset.mem_univ a)
          linarith
        have hsl : (sliceZ z).pmf a = Qpair.pmf (a, z) / Qpair.snd.pmf z := hsliceZ z a hzpos
        have hsl_pos : 0 < (sliceZ z).pmf a := by rw [hsl]; exact div_pos (by linarith) hzpos
        rw [if_neg (not_le.mpr hsl_pos), ← mul_assoc, hsl, mul_div_cancel₀ _ hzpos.ne', ← hPnw]
        congr 1
        congr 1; funext S; congr 1
        have hS := hslice_S_pmf w S hpos
        have hproj_eq : (fun l : S => a l.1) = (fun (l : S) (i : Fin n) => (w i).1 l.1) := by
          funext l i; rfl
        have hz_eq : z = (fun i => (w i).2) := rfl
        rw [hz_eq, hproj_eq, hS]
        have hcoord_pos : ∀ i : Fin n, 0 < (PS S).pmf ((fun l : S => (w i).1 l.1), (w i).2) := by
          intro i
          have hwi_pos : 0 < P.pmf (w i) := by
            by_contra hle
            have h0 : P.pmf (w i) = 0 := le_antisymm (not_lt.mp hle) (P.nonneg _)
            have hprod0 : Pn.pmf w = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
            linarith
          have hle : P.pmf (w i) ≤ (PS S).pmf ((fun l : S => (w i).1 l.1), (w i).2) := by
            dsimp only [PS]; simp only [ProbDist.map]
            have := Finset.single_le_sum
              (f := fun t => if ((fun l : S => t.1 l.1), t.2) = ((fun l : S => (w i).1 l.1), (w i).2) then P.pmf t else 0)
              (fun t _ => by split_ifs; exact P.nonneg t; exact le_rfl) (Finset.mem_univ (w i))
            simpa using this
          linarith
        have hzsnd_pos : ∀ i : Fin n, 0 < (PS S).snd.pmf (w i).2 := by
          intro i
          have hle : (PS S).pmf ((fun l : S => (w i).1 l.1), (w i).2) ≤ (PS S).snd.pmf (w i).2 :=
            Finset.single_le_sum (fun u _ => (PS S).nonneg _) (Finset.mem_univ _)
          linarith [hcoord_pos i]
        unfold log2
        rw [Real.log_prod (fun i _ => (div_pos (hcoord_pos i) (hzsnd_pos i)).ne'),
          Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [fS]
        rw [if_neg (not_le.mpr (hcoord_pos i))]
        unfold log2; ring
      · have hw0 : Pn.pmf w = 0 := le_antisymm (not_lt.mp hpos) (Pn.nonneg w)
        have hQ0 : Qpair.pmf (a, z) = 0 := by linarith
        by_cases hz : 0 < Qpair.snd.pmf z
        · have hsl : (sliceZ z).pmf a = 0 := by rw [hsliceZ z a hz, hQ0, zero_div]
          simp [hsl, hw0]
        · have hz0 : Qpair.snd.pmf z = 0 := le_antisymm (not_lt.mp hz) (Qpair.snd.nonneg z)
          simp [hz0, hw0]
  -- Step 6: Pointwise inf'_S L_S ≥ inf'_S μ_S - ∑_S |L_S - μ_S| and apply iid_sum_abs_dev_le_sqrt!
  let μS : Finset (Fin d) → ℝ := fun S => (n : ℝ) * condEntropy (PS S) + ∑ l ∈ Sᶜ, log2 (K l : ℝ)
  have hinf_dev : ∀ w : Fin n → (∀ l : Fin d, V l) × Z,
      Finset.univ.inf' Finset.univ_nonempty μS -
        ∑ S : Finset (Fin d), |(∑ i : Fin n, fS S (w i)) - (n : ℝ) * condEntropy (PS S)| ≤
      Finset.univ.inf' Finset.univ_nonempty (fun S : Finset (Fin d) =>
        (∑ i : Fin n, fS S (w i)) + ∑ l ∈ Sᶜ, log2 (K l : ℝ)) := by
    intro w
    rw [Finset.le_inf'_iff]
    intro S _
    have h1 : Finset.univ.inf' Finset.univ_nonempty μS ≤ μS S := Finset.inf'_le μS (Finset.mem_univ S)
    have h2 : |(∑ i : Fin n, fS S (w i)) - (n : ℝ) * condEntropy (PS S)| ≤
        ∑ S' : Finset (Fin d), |(∑ i : Fin n, fS S' (w i)) - (n : ℝ) * condEntropy (PS S')| :=
      Finset.single_le_sum
        (f := fun S' => |(∑ i : Fin n, fS S' (w i)) - (n : ℝ) * condEntropy (PS S')|)
        (fun S' _ => abs_nonneg _) (Finset.mem_univ S)
    have h3 : -|(∑ i : Fin n, fS S (w i)) - (n : ℝ) * condEntropy (PS S)| ≤
        (∑ i : Fin n, fS S (w i)) - (n : ℝ) * condEntropy (PS S) := neg_abs_le _
    dsimp only [μS] at h1
    linarith
  have hmu_ge : (n : ℝ) * parallelPhi P R - (d : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty μS := by
    rw [Finset.le_inf'_iff]
    intro S _
    have hphi : parallelPhi P R ≤ condEntropy (PS S) + ∑ l ∈ Sᶜ, R l :=
      Finset.inf'_le _ (Finset.mem_univ S)
    have hsumK : (n : ℝ) * (∑ l ∈ Sᶜ, R l) - (d : ℝ) ≤ ∑ l ∈ Sᶜ, log2 (K l : ℝ) := by
      have h1 : (n : ℝ) * (∑ l ∈ Sᶜ, R l) - (Sᶜ.card : ℝ) ≤ ∑ l ∈ Sᶜ, log2 (K l : ℝ) := by
        rw [Finset.mul_sum]
        have h2 : ∑ l ∈ Sᶜ, ((n : ℝ) * R l - 1) ≤ ∑ l ∈ Sᶜ, log2 (K l : ℝ) :=
          Finset.sum_le_sum fun l _ => hlogK_ge l
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
        exact h2
      have hcard_le : (Sᶜ.card : ℝ) ≤ (d : ℝ) := by
        have := Finset.card_le_univ Sᶜ
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      linarith
    dsimp only [μS]
    nlinarith
  -- Combine Steps 3, 5, 6 and iid_sum_abs_dev_le_sqrt
  have hE_inf : Finset.univ.inf' Finset.univ_nonempty μS -
      (∑ S : Finset (Fin d), Real.sqrt (σsq S)) * Real.sqrt (n : ℝ) ≤
      ∑ w : Fin n → (∀ l : Fin d, V l) × Z, Pn.pmf w *
        Finset.univ.inf' Finset.univ_nonempty (fun S : Finset (Fin d) =>
          (∑ i : Fin n, fS S (w i)) + ∑ l ∈ Sᶜ, log2 (K l : ℝ)) := by
    have h1 : ∑ w : Fin n → (∀ l : Fin d, V l) × Z, Pn.pmf w *
        (Finset.univ.inf' Finset.univ_nonempty μS -
          ∑ S : Finset (Fin d), |(∑ i : Fin n, fS S (w i)) - (n : ℝ) * condEntropy (PS S)|) ≤
        ∑ w : Fin n → (∀ l : Fin d, V l) × Z, Pn.pmf w *
          Finset.univ.inf' Finset.univ_nonempty (fun S : Finset (Fin d) =>
            (∑ i : Fin n, fS S (w i)) + ∑ l ∈ Sᶜ, log2 (K l : ℝ)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hinf_dev w) (Pn.nonneg w)
    have h2 : ∑ w : Fin n → (∀ l : Fin d, V l) × Z, Pn.pmf w *
        (Finset.univ.inf' Finset.univ_nonempty μS -
          ∑ S : Finset (Fin d), |(∑ i : Fin n, fS S (w i)) - (n : ℝ) * condEntropy (PS S)|) =
        Finset.univ.inf' Finset.univ_nonempty μS -
          ∑ S : Finset (Fin d), ∑ w : Fin n → (∀ l : Fin d, V l) × Z,
            Pn.pmf w * |(∑ i : Fin n, fS S (w i)) - (n : ℝ) * condEntropy (PS S)| := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Pn.sum_one, one_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have h3 : ∑ S : Finset (Fin d), ∑ w : Fin n → (∀ l : Fin d, V l) × Z,
          Pn.pmf w * |(∑ i : Fin n, fS S (w i)) - (n : ℝ) * condEntropy (PS S)| ≤
        (∑ S : Finset (Fin d), Real.sqrt (σsq S)) * Real.sqrt (n : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun S _ => ?_
      have hcs := iid_sum_abs_dev_le_sqrt P (fS S) n
      rw [hfS_mean S] at hcs
      have hsq : Real.sqrt ((n : ℝ) * σsq S) = Real.sqrt (σsq S) * Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), mul_comm]
      rw [← hsq]
      dsimp only [σsq]
      rw [hfS_mean S]
      exact hcs
    linarith
  rw [hsum_w] at havg_ge
  linarith

set_option maxHeartbeats 600000 in
/-- **Simultaneous deterministic parallel hash existence**:
    Given `s` side observations `Z : Fin s → Type` coupled with `V = (V_1, ..., V_d)` via a joint
    distribution `P`, and rates `R l ≥ 0`, there exists a constant `C ≥ 0` such that for every
    `n ≥ 1`, there exists a SINGLE deterministic hash tuple `B*` (`K l = max 1 ⌊2^(n R l)⌋`)
    achieving simultaneously for ALL `r : Fin s`:
    `0 ≤ n * Φ(Z_r) - H(B*(V^n) | Z_r^n) ≤ 2 * s * d + C * √n`. -/
theorem exists_good_parallel_hash {d s : ℕ} {V : Fin d → Type} {Z : Fin s → Type}
    [∀ l, Fintype (V l)] [∀ l, DecidableEq (V l)] [∀ r, Fintype (Z r)] [∀ r, DecidableEq (Z r)]
    (P : ProbDist ((∀ l : Fin d, V l) × (∀ r : Fin s, Z r)))
    (R : Fin d → ℝ) (hR : ∀ l, 0 ≤ R l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n →
      let K : Fin d → ℕ := fun l => Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R l)))
      ∃ B : HashSpace (fun l => Fin n → V l) K,
        ∀ r : Fin s,
          let Pr := P.map (fun t => (t.1, t.2 r))
          let H_B := condEntropy ((prodDist P n).map (fun w =>
            ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2 r)))
          0 ≤ (n : ℝ) * parallelPhi Pr R - H_B ∧
          (n : ℝ) * parallelPhi Pr R - H_B ≤ 2 * (s : ℝ) * (d : ℝ) + C * Real.sqrt (n : ℝ) := by
  have hdef := fun r : Fin s => expected_parallel_hash_deficit_le (P.map (fun t => (t.1, t.2 r))) R hR
  choose C hCnn hC using hdef
  refine ⟨∑ r : Fin s, C r, Finset.sum_nonneg fun r _ => hCnn r, fun n hn => ?_⟩
  intro K
  have hK_ge1 : ∀ l, 1 ≤ K l := fun l => Nat.le_max_left _ _
  have hK_le : ∀ l, (K l : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R l) := by
    intro l
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R l) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) (hR l))
    dsimp only [K]
    change ((max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R l))) : ℕ) : ℝ) ≤ _
    rcases le_total 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R l))) with h | h
    · rw [max_eq_right h]; exact Nat.floor_le (by positivity)
    · rw [max_eq_left h]; norm_num; exact hpow
  have hneH : Nonempty (HashSpace (fun l => Fin n → V l) K) := ⟨fun l _ => ⟨0, hK_ge1 l⟩⟩
  have hcardH_pos : (0 : ℝ) < (Fintype.card (HashSpace (fun l => Fin n → V l) K) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  -- Match condEntropy on prodDist P n with condEntropy on prodDist Pr n
  have hPr_ce : ∀ (r : Fin s) (B : HashSpace (fun l => Fin n → V l) K),
      condEntropy ((prodDist P n).map (fun w =>
        ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2 r))) =
      condEntropy ((prodDist (P.map (fun t => (t.1, t.2 r))) n).map (fun w =>
        ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2))) := by
    intro r B
    rw [← prodDist_map_coord, InfoTheory.Bridge.map_comp_eq]; rfl
  -- Define total deficit D(B) = ∑_r (n * Φ(Pr) - H_B(r))
  let defR : Fin s → HashSpace (fun l => Fin n → V l) K → ℝ := fun r B =>
    (n : ℝ) * parallelPhi (P.map (fun t => (t.1, t.2 r))) R -
      condEntropy ((prodDist P n).map (fun w =>
        ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2 r)))
  have hdefR_nn : ∀ r B, 0 ≤ defR r B := fun r B => by
    dsimp only [defR]
    rw [hPr_ce r B]
    linarith [hash_condEntropy_le_n_parallelPhi (P.map (fun t => (t.1, t.2 r))) R n hK_ge1 hK_le B]
  -- Average of ∑_r defR r B is ≤ 2 s d + (∑_r C r) √n
  have havg : (∑ B : HashSpace (fun l => Fin n → V l) K, ∑ r : Fin s, defR r B) /
      (Fintype.card (HashSpace (fun l => Fin n → V l) K) : ℝ) ≤
      2 * (s : ℝ) * (d : ℝ) + (∑ r : Fin s, C r) * Real.sqrt (n : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_div]
    have hsum_bound : ∑ r : Fin s, (2 * (d : ℝ) + C r * Real.sqrt (n : ℝ)) =
        2 * (s : ℝ) * (d : ℝ) + (∑ r : Fin s, C r) * Real.sqrt (n : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul]; ring
    rw [← hsum_bound]
    refine Finset.sum_le_sum fun r _ => ?_
    have hr := hC r n hn
    dsimp only [defR]
    simp_rw [hPr_ce r]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ hcardH_pos.ne']
    exact hr
  -- Pick B* minimizing ∑_r defR r B
  obtain ⟨B, _, hBmin⟩ := Finset.exists_min_image Finset.univ
    (fun B : HashSpace (fun l => Fin n → V l) K => ∑ r : Fin s, defR r B) Finset.univ_nonempty
  have hBsum : (∑ r : Fin s, defR r B) ≤
      2 * (s : ℝ) * (d : ℝ) + (∑ r : Fin s, C r) * Real.sqrt (n : ℝ) := by
    have hle : (∑ r : Fin s, defR r B) ≤
        (∑ B' : HashSpace (fun l => Fin n → V l) K, ∑ r : Fin s, defR r B') /
        (Fintype.card (HashSpace (fun l => Fin n → V l) K) : ℝ) := by
      rw [le_div_iff₀ hcardH_pos]
      calc (∑ r : Fin s, defR r B) * (Fintype.card (HashSpace (fun l => Fin n → V l) K) : ℝ)
          = ∑ _B' : HashSpace (fun l => Fin n → V l) K, ∑ r : Fin s, defR r B := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ B' : HashSpace (fun l => Fin n → V l) K, ∑ r : Fin s, defR r B' :=
            Finset.sum_le_sum fun B' _ => hBmin B' (Finset.mem_univ B')
    linarith
  refine ⟨B, fun r => ⟨hdefR_nn r B, ?_⟩⟩
  have hle_sum : defR r B ≤ ∑ r' : Fin s, defR r' B :=
    Finset.single_le_sum (fun r' _ => hdefR_nn r' B) (Finset.mem_univ r)
  linarith

end InfoTheory.PaperProofs.FourSourceEntropyBinning
