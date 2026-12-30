import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Decoder
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

/- Adapted from Ldc3QueryBlocklengthBoundsSupport/LinearHash. -/
/-! #### Elementary binary entropy inequality `h_2(t) ≥ 2 min(t, 1 - t)` -/

/-- Binary entropy in bits: `h_2(p) = -p log_2 p - (1-p) log_2 (1-p)` (with `0 log 0 = 0`). -/
noncomputable def binEntBit (p : ℝ) : ℝ :=
  -(p * Real.logb 2 p) - (1 - p) * Real.logb 2 (1 - p)

/-- Concavity lower bound `h_2(t) ≥ 2 min(t, 1 - t)` for `t ∈ [0, 1]`. -/
lemma binEntBit_ge_two_min {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 * min t (1 - t) ≤ binEntBit t := by
  -- By symmetry h_2(t) = h_2(1 - t), assume t ≤ 1/2
  have hsym : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → 2 * u ≤ binEntBit u := by
    intro u hu0 hu1
    by_cases hu0eq : u = 0
    · subst hu0eq; unfold binEntBit; simp
    · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0eq)
      -- Interpolate the binary entropy between 0 and 1/2.
      have hconc1 : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => -(x * Real.log x)) :=
        Real.convexOn_mul_log.neg
      have h1 := hconc1.2 (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (by linarith : 0 ≤ 1 - 2 * u) (by linarith : 0 ≤ 2 * u) (by ring)
      have h2 := hconc1.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1)) (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (by linarith : 0 ≤ 1 - 2 * u) (by linarith : 0 ≤ 2 * u) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.log_zero, Real.log_one, neg_zero] at h1 h2
      have hmid1 : 2 * u * (1 / 2 : ℝ) = u := by ring
      have hmid2 : (1 - 2 * u) * (1 : ℝ) + 2 * u * (1 / 2 : ℝ) = 1 - u := by ring
      rw [hmid1] at h1; rw [hmid2] at h2
      have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [hloghalf] at h1 h2
      have hsum : 2 * u * Real.log 2 ≤ -(u * Real.log u) - (1 - u) * Real.log (1 - u) := by linarith
      unfold binEntBit Real.logb
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hrhs : -(u * (Real.log u / Real.log 2)) - (1 - u) * (Real.log (1 - u) / Real.log 2) =
          (-(u * Real.log u) - (1 - u) * Real.log (1 - u)) / Real.log 2 := by ring
      rw [hrhs, le_div_iff₀ hlog2]
      exact hsum
  by_cases ht : t ≤ 1 / 2
  · rw [min_eq_left (by linarith)]; exact hsym t ht0 ht
  · push Not at ht
    rw [min_eq_right (by linarith)]
    have h1 := hsym (1 - t) (by linarith) (by linarith)
    unfold binEntBit at h1 ⊢
    have hsub : 1 - (1 - t) = t := by ring
    rw [hsub] at h1
    linarith

/-! #### Lemma 9: Heavy-Coset Quotient and Augmented-Entropy Pair Cover -/

/-- Shannon entropy in bits of a finite random variable `X : α → β` under uniform law on `α`. -/
noncomputable def unifEntropyBit {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (X : α → β) : ℝ :=
  -∑ b : β,
    let p : ℝ := ((Finset.univ.filter fun a : α => X a = b).card : ℝ) / (Fintype.card α : ℝ)
    p * Real.logb 2 p

/-- Conditional Shannon entropy `H_2(X | Y) = H_2(X, Y) - H_2(Y)` under uniform law on `α`. -/
noncomputable def unifCondEntropyBit {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (X : α → β) (Y : α → γ) : ℝ :=
  unifEntropyBit (fun a => (X a, Y a)) - unifEntropyBit Y

/-- Entropy of any random variable on a nonempty `α` is at most `log_2 |α|`. -/
lemma unifEntropyBit_le_logb_card {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (hα : 0 < Fintype.card α) (X : α → β) :
    unifEntropyBit X ≤ Real.logb 2 (Fintype.card α : ℝ) := by
  unfold unifEntropyBit
  have hN : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hα
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- For each b with count c_b ≥ 1, -p_b log_2 p_b = p_b log_2(N / c_b) ≤ p_b log_2 N!
  have hsum_p : ∑ b : β, ((Finset.univ.filter fun a : α => X a = b).card : ℝ) / (Fintype.card α : ℝ) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter,
        Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _), Finset.card_univ, div_self hN.ne']
  calc -∑ b : β,
          (((Finset.univ.filter fun a : α => X a = b).card : ℝ) / (Fintype.card α : ℝ)) *
          Real.logb 2 (((Finset.univ.filter fun a : α => X a = b).card : ℝ) / (Fintype.card α : ℝ))
      = ∑ b : β,
          -((((Finset.univ.filter fun a : α => X a = b).card : ℝ) / (Fintype.card α : ℝ)) *
          Real.logb 2 (((Finset.univ.filter fun a : α => X a = b).card : ℝ) / (Fintype.card α : ℝ))) := by
        rw [Finset.sum_neg_distrib]
    _ ≤ ∑ b : β,
          (((Finset.univ.filter fun a : α => X a = b).card : ℝ) / (Fintype.card α : ℝ)) *
          Real.logb 2 (Fintype.card α : ℝ) := by
        apply Finset.sum_le_sum; intro b _
        set c := (Finset.univ.filter fun a : α => X a = b).card
        by_cases hc : c = 0
        · simp [hc]
        · have hc1 : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hc)
          have hcp : (0 : ℝ) < (c : ℝ) := by linarith
          rw [Real.logb_div hcp.ne' hN.ne']
          have hlogc : 0 ≤ Real.logb 2 (c : ℝ) := Real.logb_nonneg (by norm_num) hc1
          have hpnn : 0 ≤ (c : ℝ) / (Fintype.card α : ℝ) := div_nonneg hcp.le hN.le
          nlinarith
    _ = Real.logb 2 (Fintype.card α : ℝ) := by rw [← Finset.sum_mul, hsum_p, one_mul]

/-- Explicit formula for conditional entropy `H_2(X | W)` in terms of joint/marginal counts. -/
lemma unifCondEntropyBit_eq {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq β] [DecidableEq ι] (hα : 0 < Fintype.card α) (X : α → β) (W : α → ι) :
    unifCondEntropyBit X W =
      -(∑ x : β, ∑ w : ι,
        (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (Fintype.card α : ℝ)) *
        Real.logb 2 (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) /
          ((Finset.univ.filter fun a : α => W a = w).card : ℝ))) := by
  have hN : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hα
  unfold unifCondEntropyBit unifEntropyBit
  dsimp only
  rw [Fintype.sum_prod_type]
  have heq_f : ∀ x w, (Finset.univ.filter fun a : α => (X a, W a) = (x, w)) =
      (Finset.univ.filter fun a : α => X a = x ∧ W a = w) := by
    intro x w; ext a; simp [Prod.mk.injEq]
  simp_rw [heq_f]
  have hsum_w : ∀ w : ι,
      ∑ x : β, ((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) =
      ((Finset.univ.filter fun a : α => W a = w).card : ℝ) := by
    classical
    intro w
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp
    · intro x1 _ x2 _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.1.symm.trans h2.1)
  rw [sub_neg_eq_add, neg_add_eq_sub, ← neg_sub]
  congr 1
  conv_lhs => arg 1; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro w _
  set c2 := (Finset.univ.filter fun a : α => W a = w).card
  by_cases hc2 : c2 = 0
  · have hc1 : ∀ x : β, (Finset.univ.filter fun a : α => X a = x ∧ W a = w).card = 0 := by
      intro x
      have hsub : (Finset.univ.filter fun a : α => X a = x ∧ W a = w) ⊆
          (Finset.univ.filter fun a : α => W a = w) := fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.2
      have := Finset.card_le_card hsub; omega
    simp [hc2, hc1]
  · have hc2p : (0 : ℝ) < (c2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc2)
    have hterm : ∑ x : β,
        (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (Fintype.card α : ℝ)) *
        Real.logb 2 (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (c2 : ℝ)) =
        (∑ x : β,
          (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (Fintype.card α : ℝ)) *
          Real.logb 2 (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (Fintype.card α : ℝ))) -
        ((c2 : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((c2 : ℝ) / (Fintype.card α : ℝ)) := by
      have h1 : ∀ x : β,
          (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (Fintype.card α : ℝ)) *
          Real.logb 2 (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (c2 : ℝ)) =
          (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (Fintype.card α : ℝ)) *
          Real.logb 2 (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (Fintype.card α : ℝ)) -
          (((Finset.univ.filter fun a : α => X a = x ∧ W a = w).card : ℝ) / (Fintype.card α : ℝ)) *
          Real.logb 2 ((c2 : ℝ) / (Fintype.card α : ℝ)) := by
        intro x
        set c1 := (Finset.univ.filter fun a : α => X a = x ∧ W a = w).card
        by_cases hc1 : c1 = 0
        · simp [hc1]
        · have hc1p : (0 : ℝ) < (c1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc1)
          rw [Real.logb_div hc1p.ne' hc2p.ne', Real.logb_div hc1p.ne' hN.ne', Real.logb_div hc2p.ne' hN.ne']
          ring
      rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.sum_div, hsum_w w]
    rw [hterm]

/-- Conditioning reduces entropy (Gibbs / log-sum inequality):
    if `Z = f ∘ Y`, then `H_2(X | Y) ≤ H_2(X | Z)` (specifically `H_2(X | Y, W) ≤ H_2(X | Y)`). -/
lemma unifCondEntropyBit_mono {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq β] [DecidableEq γ] [DecidableEq δ] (hα : 0 < Fintype.card α)
    (X : α → β) (Y : α → γ) (f : γ → δ) :
    unifCondEntropyBit X Y ≤ unifCondEntropyBit X (fun a => f (Y a)) := by
  have hN : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hα
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let cXY (x : β) (y : γ) : ℕ := (Finset.univ.filter fun a : α => X a = x ∧ Y a = y).card
  let cY (y : γ) : ℕ := (Finset.univ.filter fun a : α => Y a = y).card
  let cXZ (x : β) (z : δ) : ℕ := (Finset.univ.filter fun a : α => X a = x ∧ f (Y a) = z).card
  let cZ (z : δ) : ℕ := (Finset.univ.filter fun a : α => f (Y a) = z).card
  have hsum_cXY_x : ∀ y : γ, ∑ x : β, cXY x y = cY y := by
    classical
    intro y
    simp only [cXY, cY]
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp
    · intro x1 _ x2 _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.1.symm.trans h2.1)
  have hsum_cXY_y : ∀ x : β, ∀ z : δ, ∑ y ∈ Finset.univ.filter (fun y => f y = z), cXY x y = cXZ x z := by
    classical
    intro x z
    simp only [cXY, cXZ]
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨y, hy, hx, hya⟩ => ⟨hx, hya ▸ hy⟩, fun ⟨hx, hfz⟩ => ⟨Y a, hfz, hx, rfl⟩⟩
    · intro y1 _ y2 _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.2.symm.trans h2.2)
  have hsum_cY_z : ∀ z : δ, ∑ y ∈ Finset.univ.filter (fun y => f y = z), cY y = cZ z := by
    classical
    intro z
    simp only [cY, cZ]
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨y, hy, hya⟩ => hya ▸ hy, fun hfz => ⟨Y a, hfz, rfl⟩⟩
    · intro y1 _ y2 _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  rw [unifCondEntropyBit_eq hα X Y, unifCondEntropyBit_eq hα X (fun a => f (Y a))]
  change -(∑ x : β, ∑ y : γ, ((cXY x y : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((cXY x y : ℝ) / (cY y : ℝ))) ≤
      -(∑ x : β, ∑ z : δ, ((cXZ x z : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((cXZ x z : ℝ) / (cZ z : ℝ)))
  -- Now prove ∑_{x,y} (cXY/N) log_2(cXY/cY) ≥ ∑_{x,z} (cXZ/N) log_2(cXZ/cZ) via ln t ≤ t - 1!
  suffices hdiff : 0 ≤ ∑ x : β, ∑ y : γ,
      ((cXY x y : ℝ) / (Fintype.card α : ℝ)) *
      (Real.logb 2 ((cXY x y : ℝ) / (cY y : ℝ)) - Real.logb 2 ((cXZ x (f y) : ℝ) / (cZ (f y) : ℝ))) by
    have hsplit_z : ∑ x : β, ∑ y : γ,
        ((cXY x y : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((cXZ x (f y) : ℝ) / (cZ (f y) : ℝ)) =
        ∑ x : β, ∑ z : δ,
        ((cXZ x z : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((cXZ x z : ℝ) / (cZ z : ℝ)) := by
      apply Finset.sum_congr rfl; intro x _
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro z _
      have hconst : ∀ y ∈ Finset.univ.filter (fun y => f y = z),
          ((cXY x y : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((cXZ x (f y) : ℝ) / (cZ (f y) : ℝ)) =
          ((cXY x y : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((cXZ x z : ℝ) / (cZ z : ℝ)) := by
        intro y hy; rw [(Finset.mem_filter.mp hy).2]
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum, hsum_cXY_y x z]
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hdiff
    rw [hsplit_z] at hdiff
    change -(∑ x : β, ∑ y : γ, ((cXY x y : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((cXY x y : ℝ) / (cY y : ℝ))) ≤
      -(∑ x : β, ∑ z : δ, ((cXZ x z : ℝ) / (Fintype.card α : ℝ)) * Real.logb 2 ((cXZ x z : ℝ) / (cZ z : ℝ)))
    linarith
  -- Apply -ln(q/p) ≥ 1 - q/p to q/p = (cXZ/cZ) / (cXY/cY) = (cXZ * cY) / (cXY * cZ)
  have hterm : ∀ x : β, ∀ y : γ,
      ((cXY x y : ℝ) - (cXZ x (f y) : ℝ) * (cY y : ℝ) / (cZ (f y) : ℝ)) / ((Fintype.card α : ℝ) * Real.log 2) ≤
      ((cXY x y : ℝ) / (Fintype.card α : ℝ)) *
        (Real.logb 2 ((cXY x y : ℝ) / (cY y : ℝ)) - Real.logb 2 ((cXZ x (f y) : ℝ) / (cZ (f y) : ℝ))) := by
    intro x y
    by_cases h0 : cXY x y = 0
    · simp only [h0, Nat.cast_zero, zero_div, zero_mul, zero_sub]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have : 0 ≤ (cXZ x (f y) : ℝ) * (cY y : ℝ) / (cZ (f y) : ℝ) := by positivity
      linarith
    · have hcXYp : (0 : ℝ) < (cXY x y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hcYp : (0 : ℝ) < (cY y : ℝ) := by
        have hle : cXY x y ≤ cY y := by
          rw [← hsum_cXY_x y]; exact Finset.single_le_sum (f := fun x => cXY x y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        exact_mod_cast lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hle
      have hcXZp : (0 : ℝ) < (cXZ x (f y) : ℝ) := by
        have hle : cXY x y ≤ cXZ x (f y) := by
          rw [← hsum_cXY_y x (f y)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        exact_mod_cast lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hle
      have hcZp : (0 : ℝ) < (cZ (f y) : ℝ) := by
        have hle : cY y ≤ cZ (f y) := by
          rw [← hsum_cY_z (f y)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        exact lt_of_lt_of_le hcYp (by exact_mod_cast hle)
      set r : ℝ := ((cXZ x (f y) : ℝ) / (cZ (f y) : ℝ)) / ((cXY x y : ℝ) / (cY y : ℝ))
      have hrp : 0 < r := by positivity
      have hlog := Real.log_le_sub_one_of_pos hrp
      have hlog_eq : Real.logb 2 ((cXY x y : ℝ) / (cY y : ℝ)) - Real.logb 2 ((cXZ x (f y) : ℝ) / (cZ (f y) : ℝ)) =
          -Real.log r / Real.log 2 := by
        unfold Real.logb
        rw [← sub_div, ← Real.log_div (div_pos hcXYp hcYp).ne' (div_pos hcXZp hcZp).ne',
            ← Real.log_inv, inv_div]
      rw [hlog_eq]
      have h1 : (1 - r) * ((cXY x y : ℝ) / ((Fintype.card α : ℝ) * Real.log 2)) ≤
          ((cXY x y : ℝ) / (Fintype.card α : ℝ)) * (-Real.log r / Real.log 2) := by
        have hnn : 0 ≤ (cXY x y : ℝ) / ((Fintype.card α : ℝ) * Real.log 2) := by positivity
        have hmul := mul_le_mul_of_nonneg_right (by linarith : 1 - r ≤ -Real.log r) hnn
        have hrhs : -Real.log r * ((cXY x y : ℝ) / ((Fintype.card α : ℝ) * Real.log 2)) =
            ((cXY x y : ℝ) / (Fintype.card α : ℝ)) * (-Real.log r / Real.log 2) := by ring
        linarith
      have hlhs : (1 - r) * ((cXY x y : ℝ) / ((Fintype.card α : ℝ) * Real.log 2)) =
          ((cXY x y : ℝ) - (cXZ x (f y) : ℝ) * (cY y : ℝ) / (cZ (f y) : ℝ)) /
          ((Fintype.card α : ℝ) * Real.log 2) := by
        simp only [r]; field_simp [hcXYp.ne', hcYp.ne', hcZp.ne', hN.ne', hlog2.ne']
      linarith
  have hsum_zero : ∑ x : β, ∑ y : γ,
      ((cXY x y : ℝ) - (cXZ x (f y) : ℝ) * (cY y : ℝ) / (cZ (f y) : ℝ)) / ((Fintype.card α : ℝ) * Real.log 2) = 0 := by
    simp_rw [← Finset.sum_div]
    suffices h0 : ∑ x : β, ∑ y : γ, ((cXY x y : ℝ) - (cXZ x (f y) : ℝ) * (cY y : ℝ) / (cZ (f y) : ℝ)) = 0 by
      rw [h0, zero_div]
    apply Finset.sum_eq_zero; intro x _
    rw [Finset.sum_sub_distrib,
        ← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
        ← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
        ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro z _
    have h1 : ∑ y ∈ Finset.univ.filter (fun y => f y = z), (cXY x y : ℝ) = (cXZ x z : ℝ) := by
      rw [← Nat.cast_sum, hsum_cXY_y x z]
    have h2 : ∑ y ∈ Finset.univ.filter (fun y => f y = z), (cXZ x (f y) : ℝ) * (cY y : ℝ) / (cZ (f y) : ℝ) =
        (cXZ x z : ℝ) := by
      have hc : ∀ y ∈ Finset.univ.filter (fun y => f y = z),
          (cXZ x (f y) : ℝ) * (cY y : ℝ) / (cZ (f y) : ℝ) = ((cXZ x z : ℝ) / (cZ z : ℝ)) * (cY y : ℝ) := by
        intro y hy; rw [(Finset.mem_filter.mp hy).2]; ring
      rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, ← Nat.cast_sum, hsum_cY_z z]
      by_cases hz : cZ z = 0
      · have hxz : cXZ x z = 0 := by
          have hsub : (Finset.univ.filter fun a : α => X a = x ∧ f (Y a) = z) ⊆
              (Finset.univ.filter fun a : α => f (Y a) = z) := fun a ha => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.2
          have hle : cXZ x z ≤ cZ z := Finset.card_le_card hsub
          omega
        simp [hz, hxz]
      · exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hz)
    rw [h1, h2, sub_self]
  calc (0 : ℝ) = ∑ x : β, ∑ y : γ,
          ((cXY x y : ℝ) - (cXZ x (f y) : ℝ) * (cY y : ℝ) / (cZ (f y) : ℝ)) / ((Fintype.card α : ℝ) * Real.log 2) :=
        hsum_zero.symm
    _ ≤ ∑ x : β, ∑ y : γ,
          ((cXY x y : ℝ) / (Fintype.card α : ℝ)) *
          (Real.logb 2 ((cXY x y : ℝ) / (cY y : ℝ)) - Real.logb 2 ((cXZ x (f y) : ℝ) / (cZ (f y) : ℝ))) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y


open Lean in
run_cmd do
  for nm in #[``binEntBit_ge_two_min, ``unifEntropyBit_le_logb_card, ``unifCondEntropyBit_eq, ``unifCondEntropyBit_mono] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
