import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Criterion
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! The exact union coupling of signal and background hyperedges, data processing in both
directions, and degradation in the signal strength. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

section General

variable {α : Type*} [DecidableEq α]

theorem edgeExp_single {E G : Finset α} (p : α → ℝ) (hG : G ⊆ E) :
    edgeExp E p (fun H => if H = G then 1 else 0) = edgeWeight E p G := by
  unfold edgeExp
  rw [Finset.sum_eq_single_of_mem G (Finset.mem_powerset.mpr hG)
    (fun H _ hH => by simp [hH])]
  simp

/-- Passing every edge independently through a binary channel. -/
theorem edgeExp_channel (E : Finset α) (p α₁ α₀ : α → ℝ) (F : Finset α → ℝ) :
    edgeExp E p (fun G' => edgeExp E (fun e => if e ∈ G' then α₁ e else α₀ e) F) =
      edgeExp E (fun e => p e * α₁ e + (1 - p e) * α₀ e) F := by
  induction E using Finset.induction_on generalizing F with
  | empty => simp [edgeExp_empty]
  | insert e E he ih =>
    have h1 : edgeExp E p (fun G' => edgeExp (insert e E)
        (fun e => if e ∈ G' then α₁ e else α₀ e) F) =
        edgeExp E p (fun G' => (1 - α₀ e) * edgeExp E (fun e => if e ∈ G' then α₁ e else α₀ e) F +
          α₀ e * edgeExp E (fun e => if e ∈ G' then α₁ e else α₀ e) fun G => F (insert e G)) := by
      refine edgeExp_congr (fun _ _ => rfl) fun G' hG' => ?_
      rw [edgeExp_insert he, if_neg fun h => he (hG' h)]
    have h2 : edgeExp E p (fun G' => edgeExp (insert e E)
        (fun e' => if e' ∈ insert e G' then α₁ e' else α₀ e') F) =
        edgeExp E p (fun G' => (1 - α₁ e) * edgeExp E (fun e => if e ∈ G' then α₁ e else α₀ e) F +
          α₁ e * edgeExp E (fun e => if e ∈ G' then α₁ e else α₀ e) fun G => F (insert e G)) := by
      refine edgeExp_congr (fun _ _ => rfl) fun G' hG' => ?_
      rw [edgeExp_insert he, if_pos (mem_insert_self _ _)]
      have h3 : ∀ e' ∈ E, (if e' ∈ insert e G' then α₁ e' else α₀ e') =
          if e' ∈ G' then α₁ e' else α₀ e' := by
        intro e' he'
        have : e' ≠ e := fun h => he (h ▸ he')
        simp [this]
      rw [edgeExp_congr h3 fun _ _ => rfl, edgeExp_congr h3 fun _ _ => rfl]
    rw [edgeExp_insert he, h1, h2, edgeExp_insert he, edgeExp_add, edgeExp_add, edgeExp_const_mul,
      edgeExp_const_mul, edgeExp_const_mul, edgeExp_const_mul, ih F, ih fun G => F (insert e G)]
    ring

/-- Mixture upper bound: the entropy of a mixture is at most the average entropy plus the
description length of the component under any sub-probability code. -/
theorem weightEntropy_sum_le {B S : Type*} [Fintype S] (T : Finset B) {a : B → S → ℝ}
    (ha : ∀ b ∈ T, ∀ s, 0 ≤ a b s) (R : B → ℝ) (hR : ∀ b ∈ T, 0 ≤ R b) (hR1 : ∑ b ∈ T, R b ≤ 1)
    (hpos : ∀ b ∈ T, R b = 0 → ∀ s, a b s = 0) :
    weightEntropy (fun s => ∑ b ∈ T, a b s) ≤
      ∑ b ∈ T, weightEntropy (a b) + ∑ b ∈ T, (∑ s, a b s) * (-Real.log (R b)) := by
  set A : B → ℝ := fun b => ∑ s, a b s with hA
  set M := ∑ b ∈ T, A b with hM
  have hA0 : ∀ b ∈ T, 0 ≤ A b := fun b hb => Finset.sum_nonneg fun s _ => ha b hb s
  have hM0 : 0 ≤ M := Finset.sum_nonneg hA0
  have hsum : ∑ s, ∑ b ∈ T, a b s = M := by rw [Finset.sum_comm]
  have h1 : ∑ s, Real.negMulLog (∑ b ∈ T, a b s) ≤ ∑ b ∈ T, ∑ s, Real.negMulLog (a b s) := by
    rw [Finset.sum_comm (s := T)]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Real.negMulLog, neg_mul, ← mul_neg, Finset.sum_mul]
    refine Finset.sum_le_sum fun b hb => ?_
    rcases (ha b hb s).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.negMulLog, neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log h
        (Finset.single_le_sum (fun b' hb' => ha b' hb' s) hb))) h.le
  have h2 : ∑ b ∈ T, Real.negMulLog (A b) - Real.negMulLog M ≤ ∑ b ∈ T, A b * (-Real.log (R b)) := by
    have h3 : ∀ b ∈ T, Real.negMulLog (A b) + A b * Real.log M + A b - M * R b ≤
        A b * (-Real.log (R b)) := by
      intro b hb
      rcases (hA0 b hb).eq_or_lt with h | h
      · rw [← h]
        have := mul_nonneg hM0 (hR b hb)
        simp only [Real.negMulLog_zero, zero_mul, add_zero, zero_sub]
        linarith
      · have hRb : 0 < R b := by
          refine lt_of_le_of_ne (hR b hb) fun h0 => h.ne' ?_
          exact Finset.sum_eq_zero fun s _ => hpos b hb h0.symm s
        have hMpos : 0 < M := h.trans_le (Finset.single_le_sum hA0 hb)
        have h4 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hMpos hRb) h)
        rw [Real.log_div (mul_pos hMpos hRb).ne' h.ne', Real.log_mul hMpos.ne' hRb.ne'] at h4
        have h5 := mul_le_mul_of_nonneg_left h4 h.le
        have h6 : A b * (M * R b / A b - 1) = M * R b - A b := by field_simp
        rw [h6] at h5
        rw [Real.negMulLog]
        linarith
    have h7 := Finset.sum_le_sum h3
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← hM] at h7
    have h8 := mul_le_mul_of_nonneg_left hR1 hM0
    rw [Real.negMulLog]
    linarith
  unfold weightEntropy
  rw [hsum, Finset.sum_sub_distrib]
  change _ ≤ ∑ b ∈ T, ∑ s, Real.negMulLog (a b s) - ∑ b ∈ T, Real.negMulLog (A b) +
    ∑ b ∈ T, A b * (-Real.log (R b))
  linarith

end General

variable {n q d : ℕ}

/-- Probability of a signal hyperedge in the union coupling. -/
noncomputable def signalProb (x y : ℝ) : ℝ := (x - y) / (1 - y)

theorem signalProb_mem {x y : ℝ} (hxy : y ≤ x) (hx1 : x < 1) :
    0 ≤ signalProb x y ∧ signalProb x y < 1 := by
  have : 0 < 1 - y := by linarith
  unfold signalProb
  exact ⟨div_nonneg (by linarith) this.le, by rw [div_lt_one this]; linarith⟩

theorem signalProb_union {x y : ℝ} (hy : y < 1) (σ : Fin n → Fin q) (e : Finset (Fin n)) :
    edgeProb (signalProb x y) 0 σ e + (1 - edgeProb (signalProb x y) 0 σ e) * y =
      edgeProb x y σ e := by
  have : 1 - y ≠ 0 := by linarith
  unfold edgeProb signalProb
  split_ifs
  · field_simp; ring
  · ring

/-- **Exact union coupling.** The signal hypergraph has only monochromatic edges, each with
probability `(x - y) / (1 - y)`; adding independent background edges of probability `y` gives the
block model. The identity for all test functions `F` says that the joint laws agree. -/
theorem union_coupling {x y : ℝ} (hy : y < 1) (F : (Fin n → Fin q) → Hypergraph n → ℝ) :
    modelExp q d (signalProb x y) 0
      (fun σ H => edgeExp (slots n d) (fun _ => y) fun B => F σ (H ∪ B)) = modelExp q d x y F := by
  unfold modelExp
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [edgeWeight_union]
  exact edgeExp_congr (fun e _ => signalProb_union hy σ e) fun _ _ => rfl

/-- With `x = a / N`, `y = b / N` the signal probability is `(a - b) / (N - b)`. -/
theorem signalProb_div {a b N : ℝ} (hN : 0 < N) :
    signalProb (a / N) (b / N) = (a - b) / (N - b) := by
  unfold signalProb
  rw [show a / N - b / N = (a - b) / N by ring, show 1 - b / N = (N - b) / N by field_simp]
  rw [div_div_div_cancel_right₀ hN.ne']

/-- Law of `H ∪ B` given `H`. -/
noncomputable def noiseKernel (n d : ℕ) (y : ℝ) (H G : Hypergraph n) : ℝ :=
  edgeExp (slots n d) (fun _ => y) fun B => if H ∪ B = G then 1 else 0

theorem noiseKernel_nonneg {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (H G : Hypergraph n) :
    0 ≤ noiseKernel n d y H G :=
  edgeExp_nonneg (fun _ _ => hy) (fun _ _ => hy1) fun _ _ => by split_ifs <;> norm_num

theorem noiseKernel_subset {y : ℝ} {H G : Hypergraph n} (h : ¬ H ⊆ G) :
    noiseKernel n d y H G = 0 := by
  unfold noiseKernel
  refine Eq.trans (edgeExp_congr (F' := fun _ => (0 : ℝ)) (fun _ _ => rfl)
    fun B _ => if_neg fun h1 => h ?_) (edgeExp_const _ _ _)
  rw [← h1]; exact Finset.subset_union_left

theorem noiseKernel_sum (y : ℝ) {H : Hypergraph n} (hH : H ⊆ slots n d) (f : Hypergraph n → ℝ) :
    ∑ G ∈ (slots n d).powerset, noiseKernel n d y H G * f G =
      edgeExp (slots n d) (fun _ => y) fun B => f (H ∪ B) := by
  have h1 : ∀ G ∈ (slots n d).powerset, noiseKernel n d y H G * f G =
      edgeExp (slots n d) (fun _ => y) fun B => if H ∪ B = G then f G else 0 := by
    intro G _
    unfold noiseKernel
    rw [mul_comm, ← edgeExp_const_mul]
    exact edgeExp_congr (fun _ _ => rfl) fun B _ => by split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, ← edgeExp_sum]
  refine edgeExp_congr (fun _ _ => rfl) fun B hB => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_powerset.mpr (Finset.union_subset hH hB))]

theorem jointLaw_union {x y : ℝ} (hy : y < 1) {G : Hypergraph n} (hG : G ⊆ slots n d)
    (σ : Fin n → Fin q) :
    jointLaw d x y G σ = ∑ H ∈ (slots n d).powerset,
      noiseKernel n d y H G * jointLaw d (signalProb x y) 0 H σ := by
  unfold jointLaw
  split_ifs with hb
  · unfold condLaw
    rw [← edgeExp_single _ hG, edgeExp_congr (F' := fun H => if H = G then (1 : ℝ) else 0)
      (fun e _ => (signalProb_union hy σ e).symm) fun _ _ => rfl, ← edgeWeight_union]
    unfold edgeExp
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun H _ => ?_
    unfold noiseKernel edgeExp
    ring
  · simp

theorem jointLaw_nonneg' {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (G : Hypergraph n) (σ : Fin n → Fin q) : 0 ≤ jointLaw d x y G σ := by
  have h (e) : 0 ≤ edgeProb x y σ e ∧ edgeProb x y σ e ≤ 1 := by
    unfold edgeProb; split_ifs <;> constructor <;> assumption
  unfold jointLaw condLaw edgeWeight
  split_ifs
  · exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun e _ => (h e).1)
      (Finset.prod_nonneg fun e _ => sub_nonneg.mpr (h e).2)) (Nat.cast_nonneg _)
  · exact le_rfl

/-- **Data processing.** `H(σ | G) ≥ H(σ | H)`. -/
theorem labelEntropy_ge_signal {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hx1 : x < 1) :
    labelEntropy n q d (signalProb x y) 0 ≤ labelEntropy n q d x y := by
  obtain ⟨hs0, hs1⟩ := signalProb_mem hxy hx1
  have hy1 : y < 1 := by linarith
  have hJ := fun H σ => jointLaw_nonneg' (n := n) (q := q) (d := d) hs0 hs1.le le_rfl zero_le_one H σ
  unfold labelEntropy
  calc _ = ∑ H ∈ (slots n d).powerset, ∑ G ∈ (slots n d).powerset,
        noiseKernel n d y H G * weightEntropy (jointLaw (n := n) (q := q) d (signalProb x y) 0 H) := by
        refine Finset.sum_congr rfl fun H hH => ?_
        rw [noiseKernel_sum y (Finset.mem_powerset.mp hH), edgeExp_const]
    _ = ∑ G ∈ (slots n d).powerset, ∑ H ∈ (slots n d).powerset, weightEntropy fun σ =>
        noiseKernel n d y H G * jointLaw (n := n) (q := q) d (signalProb x y) 0 H σ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun G _ => Finset.sum_congr rfl fun H _ =>
          (weightEntropy_smul _ _).symm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun G hG => ?_
        refine (sum_weightEntropy_le _ fun H σ => mul_nonneg
          (noiseKernel_nonneg hy hy1.le H G) (hJ H σ)).trans (le_of_eq ?_)
        congr 1
        funext σ
        exact (jointLaw_union hy1 (Finset.mem_powerset.mp hG) σ).symm

/-- Expected number of hyperedges. -/
theorem expected_edges (hd : 1 ≤ d) (x y : ℝ) :
    modelExp q d x y (fun (_ : Fin n → Fin q) G => (G.card : ℝ)) =
      if (balancedLabelings n q).card = 0 then 0 else
      avgMono n q d * x + ((n.choose d : ℝ) - avgMono n q d) * y := by
  split_ifs with h0
  · unfold modelExp; rw [h0]; simp
  have hΩ : ((balancedLabelings n q).card : ℝ) ≠ 0 := by exact_mod_cast h0
  have h1 (σ : Fin n → Fin q) : edgeExp (slots n d) (edgeProb x y σ) (fun G => (G.card : ℝ)) =
      (∑ r, ((classSize σ r).choose d : ℝ)) * x +
        ((n.choose d : ℝ) - ∑ r, ((classSize σ r).choose d : ℝ)) * y := by
    have e1 : edgeExp (slots n d) (edgeProb x y σ) (fun G => (G.card : ℝ)) =
        ∑ e ∈ slots n d, edgeProb x y σ e := by
      rw [show ∑ e ∈ slots n d, edgeProb x y σ e = ∑ e ∈ slots n d, edgeExp (slots n d)
        (edgeProb x y σ) (fun G => if e ∈ G then 1 else 0) from
          Finset.sum_congr rfl fun e he => (edgeExp_mem _ he).symm, ← edgeExp_sum]
      refine edgeExp_congr (fun _ _ => rfl) fun G hG => ?_
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hG]
    have h2 : (((slots n d).filter fun e => Monochromatic σ e).card : ℝ) =
        ∑ r, ((classSize σ r).choose d : ℝ) := by
      have := mono_slots_card hd σ
      unfold monoCount at this
      rw [this]; push_cast; rfl
    have h3 := Finset.card_filter_add_card_filter_not (s := slots n d) (fun e => Monochromatic σ e)
    have h4 : (slots n d).card = n.choose d := by simp [slots]
    have h5 : (((slots n d).filter fun e => ¬ Monochromatic σ e).card : ℝ) =
        (n.choose d : ℝ) - ∑ r, ((classSize σ r).choose d : ℝ) := by
      rw [← h2, ← h4, ← h3]; push_cast; ring
    rw [e1]
    unfold edgeProb
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, h2, h5]
  unfold modelExp avgMono
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- **Reverse bound.** `H(σ | G) ≤ H(σ | H) + E |H| log (1/θ) + E |G \ H| log (1/(1-θ))`. -/
theorem labelEntropy_le_signal {x y θ : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hx1 : x < 1)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    labelEntropy n q d x y ≤ labelEntropy n q d (signalProb x y) 0 +
      modelExp q d (signalProb x y) 0 (fun (_ : Fin n → Fin q) H => (H.card : ℝ)) *
        (-Real.log θ) +
      (modelExp q d x y (fun (_ : Fin n → Fin q) G => (G.card : ℝ)) -
        modelExp q d (signalProb x y) 0 (fun (_ : Fin n → Fin q) H => (H.card : ℝ))) *
        (-Real.log (1 - θ)) := by
  obtain ⟨hs0, hs1⟩ := signalProb_mem hxy hx1
  have hy1 : y < 1 := by linarith
  set x' := signalProb x y with hx'
  have hJ := fun H σ => jointLaw_nonneg' (n := n) (q := q) (d := d) hs0 hs1.le le_rfl zero_le_one H σ
  let P := (slots n d).powerset
  let m (H : Hypergraph n) : ℝ := ∑ σ : Fin n → Fin q, jointLaw d x' 0 H σ
  let R (G H : Hypergraph n) : ℝ := if H ⊆ G then edgeWeight G (fun _ => θ) H else 0
  have hθ' : 0 < 1 - θ := by linarith
  have hRpos (G H : Hypergraph n) (h : H ⊆ G) : 0 < edgeWeight G (fun _ => θ) H := by
    unfold edgeWeight; simp only [Finset.prod_const]; positivity
  have hstep : ∀ G ∈ P, weightEntropy (jointLaw (n := n) (q := q) d x y G) ≤
      ∑ H ∈ P, noiseKernel n d y H G * weightEntropy (jointLaw (n := n) (q := q) d x' 0 H) +
        ∑ H ∈ P, noiseKernel n d y H G * (m H * ((H.card : ℝ) * (-Real.log θ) +
          ((G.card : ℝ) - H.card) * (-Real.log (1 - θ)))) := by
    intro G hG
    have hG' := Finset.mem_powerset.mp hG
    have e1 : jointLaw (n := n) (q := q) d x y G = fun σ => ∑ H ∈ P,
        noiseKernel n d y H G * jointLaw d x' 0 H σ := funext fun σ => jointLaw_union hy1 hG' σ
    rw [e1]
    refine (weightEntropy_sum_le P (a := fun H σ => noiseKernel n d y H G * jointLaw d x' 0 H σ)
      (fun H _ σ => mul_nonneg (noiseKernel_nonneg hy hy1.le H G) (hJ H σ)) (R G) (fun H _ => ?_)
      ?_ fun H _ h0 σ => ?_).trans (le_of_eq ?_)
    · simp only [R]; split_ifs with h
      · exact (hRpos G H h).le
      · exact le_rfl
    · simp only [R]
      rw [← Finset.sum_filter]
      have e2 : P.filter (fun H => H ⊆ G) = G.powerset := by
        ext H; simp only [P, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h => h.2, fun h => ⟨h.trans hG', h⟩⟩
      rw [e2]
      have := edgeExp_const G (fun _ => θ) 1
      unfold edgeExp at this
      simp only [mul_one] at this
      exact this.le
    · by_cases h : H ⊆ G
      · simp only [R, if_pos h] at h0; exact absurd h0 (hRpos G H h).ne'
      · rw [noiseKernel_subset h, zero_mul]
    · congr 1
      · exact Finset.sum_congr rfl fun H _ => weightEntropy_smul _ _
      · refine Finset.sum_congr rfl fun H _ => ?_
        rw [← Finset.mul_sum, mul_assoc]
        by_cases h : H ⊆ G
        · congr 2
          simp only [R, if_pos h, edgeWeight, Finset.prod_const]
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
            Finset.card_sdiff_of_subset h, Nat.cast_sub (Finset.card_le_card h)]
          ring
        · rw [noiseKernel_subset h, zero_mul, zero_mul]
  have hexpH : modelExp q d x' 0 (fun (_ : Fin n → Fin q) H => (H.card : ℝ)) =
      ∑ H ∈ P, m H * H.card := by
    rw [modelExp_eq_sum]
    exact Finset.sum_congr rfl fun H _ => (Finset.sum_mul _ _ _).symm
  have hexpG : modelExp q d x y (fun (_ : Fin n → Fin q) G => (G.card : ℝ)) =
      ∑ H ∈ P, m H * edgeExp (slots n d) (fun _ => y) fun B => ((H ∪ B).card : ℝ) := by
    rw [← union_coupling hy1, modelExp_eq_sum]
    exact Finset.sum_congr rfl fun H _ => (Finset.sum_mul _ _ _).symm
  unfold labelEntropy
  refine (Finset.sum_le_sum hstep).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, add_assoc]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H hH => ?_
    rw [noiseKernel_sum y (Finset.mem_powerset.mp hH), edgeExp_const]
  · rw [Finset.sum_comm, hexpH, hexpG, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun H hH => ?_
    rw [noiseKernel_sum y (Finset.mem_powerset.mp hH) (fun G => m H * ((H.card : ℝ) *
      (-Real.log θ) + ((G.card : ℝ) - H.card) * (-Real.log (1 - θ))))]
    have e3 : (fun B : Hypergraph n => m H * ((H.card : ℝ) * (-Real.log θ) +
        (((H ∪ B).card : ℝ) - H.card) * (-Real.log (1 - θ)))) =
        fun B => (m H * (-Real.log (1 - θ))) * ((H ∪ B).card : ℝ) +
          m H * H.card * (-Real.log θ - -Real.log (1 - θ)) := by funext B; ring
    rw [e3, edgeExp_add _ _ (fun B => (m H * (-Real.log (1 - θ))) * ((H ∪ B).card : ℝ)) (fun _ =>
      m H * H.card * (-Real.log θ - -Real.log (1 - θ))), edgeExp_const_mul, edgeExp_const]
    ring

/-- The estimator that first degrades its input through a binary edge channel. -/
noncomputable def degrade (d : ℕ) (T : Estimator n q) (α₁ α₀ : ℝ) (h1 : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (h0 : α₀ ∈ Set.Icc (0 : ℝ) 1) : Estimator n q where
  law G' τ := edgeExp (slots n d) (fun e => if e ∈ G' then α₁ else α₀) fun G => T.law G τ
  nonneg G' τ := edgeExp_nonneg (fun e _ => by split_ifs; exacts [h1.1, h0.1])
    (fun e _ => by split_ifs; exacts [h1.2, h0.2]) fun G _ => T.nonneg G τ
  sum_one G' := by
    rw [← edgeExp_sum]
    simp only [T.sum_one]
    exact edgeExp_const _ _ _

theorem expectedOverlap_degrade (T : Estimator n q) {α₁ α₀ : ℝ} (h1 : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (h0 : α₀ ∈ Set.Icc (0 : ℝ) 1) (x' y' : ℝ) :
    expectedOverlap d x' y' (degrade d T α₁ α₀ h1 h0) =
      expectedOverlap d (x' * α₁ + (1 - x') * α₀) (y' * α₁ + (1 - y') * α₀) T := by
  unfold expectedOverlap modelExp
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e1 : (fun G' : Hypergraph n => ∑ τ, (degrade d T α₁ α₀ h1 h0).law G' τ * overlap τ σ) =
      fun G' => edgeExp (slots n d) (fun e => if e ∈ G' then α₁ else α₀)
        fun G => ∑ τ, T.law G τ * overlap τ σ := by
    funext G'
    rw [edgeExp_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have : (degrade d T α₁ α₀ h1 h0).law G' τ = edgeExp (slots n d)
        (fun e => if e ∈ G' then α₁ else α₀) fun G => T.law G τ := rfl
    rw [this, mul_comm, ← edgeExp_const_mul]
    exact edgeExp_congr (fun _ _ => rfl) fun _ _ => mul_comm _ _
  refine (congrArg (edgeExp (slots n d) (edgeProb x' y' σ)) e1).trans ?_
  rw [edgeExp_channel (slots n d) (edgeProb x' y' σ) (fun _ => α₁) (fun _ => α₀)]
  refine edgeExp_congr (fun e _ => ?_) fun _ _ => rfl
  unfold edgeProb
  split_ifs <;> rfl

/-- **Monotonicity in the signal.** Weak recovery at `(a, b)` implies weak recovery at `(a', b)`
for every `a' ≥ a`. -/
theorem weakRecovery_mono (hd : 2 ≤ d) {a a' b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a)
    (haa : a ≤ a') (h : WeakRecovery d q a b) : WeakRecovery d q a' b := by
  rcases haa.eq_or_lt with rfl | haa
  · exact h
  obtain ⟨δ, hδ, T, hT⟩ := h
  have hba : 0 < a' - b := by linarith
  set θ := (a - b) / (a' - b) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hba.le
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hba]; linarith
  have hN := slotDegree_tendsto hd
  classical
  let T' (n : ℕ) : Estimator n q :=
    if hh : (θ + (1 - θ) * (b / slotDegree n d) ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 - θ) * (b / slotDegree n d) ∈ Set.Icc (0 : ℝ) 1) then
      degrade d (T n) _ _ hh.1 hh.2 else T n
  refine ⟨δ, hδ, T', hT.trans (le_of_eq (liminf_congr ?_))⟩
  filter_upwards [hN.eventually_gt_atTop b, hN.eventually_gt_atTop 0] with n h1 h2
  have hy0 : 0 ≤ b / slotDegree n d := div_nonneg hb h2.le
  have hy1 : b / slotDegree n d ≤ 1 := by rw [div_le_one h2]; exact h1.le
  have hh : (θ + (1 - θ) * (b / slotDegree n d) ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 - θ) * (b / slotDegree n d) ∈ Set.Icc (0 : ℝ) 1) := by
    have h3 := mul_nonneg (sub_nonneg.mpr hθ1) hy0
    have h4 := mul_le_mul_of_nonneg_left hy1 (sub_nonneg.mpr hθ1)
    exact ⟨⟨by linarith, by linarith⟩, ⟨h3, by linarith⟩⟩
  simp only [T', dif_pos hh]
  rw [expectedOverlap_degrade]
  have hθm : θ * (a' - b) = a - b := by rw [hθ]; field_simp
  congr 1
  · have : a / slotDegree n d = (θ * (a' - b) + b) / slotDegree n d := by rw [hθm]; ring
    rw [this]; ring
  · ring

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
