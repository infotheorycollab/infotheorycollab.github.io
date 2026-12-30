import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.Theorem2Achievability
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.OverlapKernel
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.DiscreteTheorems

/-!
# Theorem 4(i) (DMS Block TV) and Proposition 1(b) (TV Part)

Kernel-verified operational proofs for:
1. **Theorem 4(i)** (`overlap_kernel_rate_branch`, `thm_tv_dms_full`):
   Unnormalized strong block TV tradeoff for finite-alphabet DMSs:
   `D*_TV(R, R_c, ∞, P) = (1 - min(P, 1)) D_perf(R, R_c) + min(P, 1) D_RD(R)`.
   Includes property 4 of the overlap kernel (`overlap_kernel_rate_branch`:
   `I(X^n; M, K | E = e) ≤ n R + 1 / P(E = e)`), Bolzano–Weierstrass subsequence extraction,
   single-letterization + `CitedCaratheodory` + simplex compactness for the converse, and
   mixture coding of `CitedWagnerPerfDms` and `CitedShannonRDDms` for achievability.
2. **Proposition 1(b) (TV part)** (`bss_dmsDRD_eq`, `prop_bss_tv_full`):
   Exact BSS block-TV formula
   `D*^BSS_TV(R, R_c, ∞, P) = (1 - min(P, 1)) [h₂⁻¹((1 - R)_+) ★ h₂⁻¹((1 - R - R_c)_+)] +
     min(P, 1) h₂⁻¹((1 - R)_+)`.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge Filter Topology

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

open Classical

private lemma probDist_ext_t4 {β : Type*} [Fintype β] {P Q : ProbDist β}
    (h : ∀ b, P.pmf b = Q.pmf b) : P = Q := by
  cases P; cases Q; congr; funext b; exact h b

private lemma probDist_map_pmf_t4 {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (f : α → β) (b : β) :
    (P.map f).pmf b = ∑ a : α, if f a = b then P.pmf a else 0 := by
  unfold ProbDist.map; dsimp only

private lemma probDist_map_id_t4 {α : Type*} [Fintype α] (P : ProbDist α) :
    P.map id = P := by
  apply probDist_ext_t4; intro a
  rw [probDist_map_pmf_t4, Finset.sum_eq_single a]
  · simp
  · intro b _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma probDist_fst_eq_map_t4 {α β : Type*} [Fintype α] [Fintype β]
    (Q : ProbDist (α × β)) : Q.fst = Q.map Prod.fst := by
  apply probDist_ext_t4; intro a
  rw [probDist_map_pmf_t4, Fintype.sum_prod_type]
  change ∑ b, Q.pmf (a, b) = _
  symm; rw [Finset.sum_eq_single a]
  · exact Finset.sum_congr rfl fun _ _ => by simp
  · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma probDist_snd_eq_map_t4 {α β : Type*} [Fintype α] [Fintype β]
    (Q : ProbDist (α × β)) : Q.snd = Q.map Prod.snd := by
  apply probDist_ext_t4; intro b
  rw [probDist_map_pmf_t4, Fintype.sum_prod_type]
  change ∑ a, Q.pmf (a, b) = _
  symm; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma tendsto_finset_sum_t4 {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma timeShare_markov_t4 {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    (Q0 : ProbDist ((Fin (n + 1) → α) × β × (Fin (n + 1) → α))) (hQ0_mc : IsMarkovChain Q0) :
    let Jt := (Q0.prod (ProbDist.uniform (α := Fin (n + 1)))).map
      (fun p => (p.1.1 p.2, (p.1.2.1, p.2), p.1.2.2 p.2))
    let QX := Q0.map (fun t => (t.1, t.2.1))
    let QY := Q0.map (fun t => (t.2.2, t.2.1))
    IsMarkovChain Jt ∧
    Jt.map (fun s => (s.1, s.2.1)) = timeShareDist (Nat.succ_pos n) QX ∧
    Jt.map (fun s => (s.2.2, s.2.1)) = timeShareDist (Nat.succ_pos n) QY := by
  intro Jt QX QY
  have hJtX : Jt.map (fun s => (s.1, s.2.1)) = timeShareDist (Nat.succ_pos n) QX := by
    unfold Jt timeShareDist QX; rw [map_comp_eq]
    apply probDist_ext_t4; rintro ⟨a, l, t⟩
    rw [probDist_map_pmf_t4, probDist_map_pmf_t4, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [ProbDist.prod, ProbDist.uniform, Fintype.card_fin]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    by_cases h : (x t', (l', t')) = (a, (l, t))
    · simp only [Function.comp_apply, h, ↓reduceIte]
      rw [← Finset.sum_mul]; congr 1
      rw [probDist_map_pmf_t4, Fintype.sum_prod_type]
      symm; rw [Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single l']
        · exact Finset.sum_congr rfl fun _ _ => by simp
        · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [Function.comp_apply, h]
  have hJtY : Jt.map (fun s => (s.2.2, s.2.1)) = timeShareDist (Nat.succ_pos n) QY := by
    unfold Jt timeShareDist QY; rw [map_comp_eq]
    apply probDist_ext_t4; rintro ⟨b, l, t⟩
    rw [probDist_map_pmf_t4, probDist_map_pmf_t4, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [ProbDist.prod, ProbDist.uniform, Fintype.card_fin]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hL : ∑ x : Fin (n + 1) → α, ∑ l' : β, ∑ y : Fin (n + 1) → α, ∑ t' : Fin (n + 1),
        (if (y t', (l', t')) = (b, (l, t)) then Q0.pmf (x, l', y) * (1 / ((n + 1 : ℕ) : ℝ)) else 0) =
        ∑ y : Fin (n + 1) → α, ∑ l' : β, ∑ t' : Fin (n + 1), ∑ x : Fin (n + 1) → α,
        (if (y t', (l', t')) = (b, (l, t)) then Q0.pmf (x, l', y) * (1 / ((n + 1 : ℕ) : ℝ)) else 0) := by
      rw [Finset.sum_comm]
      trans ∑ l' : β, ∑ y : Fin (n + 1) → α, ∑ t' : Fin (n + 1), ∑ x : Fin (n + 1) → α,
          (if (y t', (l', t')) = (b, (l, t)) then Q0.pmf (x, l', y) * (1 / ((n + 1 : ℕ) : ℝ)) else 0)
      · refine Finset.sum_congr rfl fun l' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
      · rw [Finset.sum_comm]
    have hL' : ∑ x : Fin (n + 1) → α, ∑ ly : β × (Fin (n + 1) → α), ∑ t' : Fin (n + 1),
        (if (((fun s : α × (β × Fin (n + 1)) × α => (s.2.2, s.2.1)) ∘
            fun p : ((Fin (n + 1) → α) × β × (Fin (n + 1) → α)) × Fin (n + 1) =>
              (p.1.1 p.2, (p.1.2.1, p.2), p.1.2.2 p.2)) ((x, ly), t')) = (b, (l, t))
         then Q0.pmf (x, ly) * (1 / ((n + 1 : ℕ) : ℝ)) else 0) =
        ∑ y : Fin (n + 1) → α, ∑ l' : β, ∑ t' : Fin (n + 1), ∑ x : Fin (n + 1) → α,
        (if (y t', (l', t')) = (b, (l, t)) then Q0.pmf (x, l', y) * (1 / ((n + 1 : ℕ) : ℝ)) else 0) := by
      rw [← hL]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]; rfl
    rw [hL']
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun l' _ =>
      Finset.sum_congr rfl fun t' _ => ?_
    by_cases h : (y t', (l', t')) = (b, (l, t))
    · simp only [h, ↓reduceIte]; rw [← Finset.sum_mul]; congr 1
      rw [probDist_map_pmf_t4, Fintype.sum_prod_type]; symm; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single l']
      · rw [Finset.sum_eq_single y]
        · simp
        · intro _ _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [h]
  refine ⟨?_, hJtX, hJtY⟩
  unfold IsMarkovChain; rw [condMutualInfo_eq_zero_iff]
  let Q := Q0.map (fun t => (t.1, t.2.2, t.2.1))
  have hci := (condMutualInfo_eq_zero_iff Q).mp hQ0_mc
  have hQ0_fact : ∀ x y l, Q0.pmf (x, l, y) = if QY.snd.pmf l = 0 then 0 else
      QX.pmf (x, l) * QY.pmf (y, l) / QY.snd.pmf l := fun x y l => by
    have hQpmf : Q.pmf (x, y, l) = Q0.pmf (x, l, y) := by
      unfold Q; rw [probDist_map_pmf_t4, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
        · rw [Finset.sum_eq_single y]
          · simp
          · intro _ _ h; simp [h]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro _ _ h; exact Finset.sum_eq_zero fun _ _ => by simp [h]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro _ _ h; exact Finset.sum_eq_zero fun _ _ => by simp [h]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hxz : Q.map (fun t => (t.1, t.2.2)) = QX := by unfold Q QX; rw [map_comp_eq]; rfl
    have hyz : Q.map (fun t => (t.2.1, t.2.2)) = QY := by unfold Q QY; rw [map_comp_eq]; rfl
    have hz : Q.map (fun t => t.2.2) = QY.snd := by rw [probDist_snd_eq_map_t4]; unfold Q QY; rw [map_comp_eq, map_comp_eq]; rfl
    have := congrArg (fun d => d.pmf (x, y, l)) hci
    rw [hQpmf] at this
    change Q0.pmf (x, l, y) = if (Q.map (fun t => t.2.2)).pmf l = 0 then 0 else
      (Q.map (fun t => (t.1, t.2.2))).pmf (x, l) * (Q.map (fun t => (t.2.1, t.2.2))).pmf (y, l) /
      (Q.map (fun t => t.2.2)).pmf l at this
    rwa [hxz, hyz, hz] at this
  apply probDist_ext_t4; rintro ⟨a, b, l, t⟩
  have hJtQ_pmf : (Jt.map (fun s => (s.1, s.2.2, s.2.1))).pmf (a, b, l, t) =
      (1 / ((n + 1 : ℕ) : ℝ)) * ∑ x, ∑ y, if x t = a ∧ y t = b then Q0.pmf (x, l, y) else 0 := by
    unfold Jt; rw [map_comp_eq, probDist_map_pmf_t4, Fintype.sum_prod_type]
    simp_rw [ProbDist.prod, ProbDist.uniform, Fintype.card_fin]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_eq_single l]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single t]
      · by_cases h : x t = a ∧ y t = b <;> simp [h] <;> ring
      · intro _ _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hJtxz : ((Jt.map (fun s => (s.1, s.2.2, s.2.1))).map (fun s => (s.1, s.2.2))).pmf (a, l, t) =
      (1 / ((n + 1 : ℕ) : ℝ)) * ∑ x, if x t = a then QX.pmf (x, l) else 0 := by
    rw [map_comp_eq]; change (Jt.map (fun s => (s.1, s.2.1))).pmf (a, l, t) = _
    rw [hJtX]; unfold timeShareDist; rw [probDist_map_pmf_t4, Fintype.sum_prod_type]
    simp_rw [ProbDist.prod, ProbDist.uniform, Fintype.card_fin]
    rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single l]
    · rw [Finset.sum_eq_single t]
      · by_cases h : x t = a <;> simp [h] <;> ring
      · intro _ _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hJtyz : ((Jt.map (fun s => (s.1, s.2.2, s.2.1))).map (fun s => (s.2.1, s.2.2))).pmf (b, l, t) =
      (1 / ((n + 1 : ℕ) : ℝ)) * ∑ y, if y t = b then QY.pmf (y, l) else 0 := by
    rw [map_comp_eq]; change (Jt.map (fun s => (s.2.2, s.2.1))).pmf (b, l, t) = _
    rw [hJtY]; unfold timeShareDist; rw [probDist_map_pmf_t4, Fintype.sum_prod_type]
    simp_rw [ProbDist.prod, ProbDist.uniform, Fintype.card_fin]
    rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single l]
    · rw [Finset.sum_eq_single t]
      · by_cases h : y t = b <;> simp [h] <;> ring
      · intro _ _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hJtz : ((Jt.map (fun s => (s.1, s.2.2, s.2.1))).map (fun s => s.2.2)).pmf (l, t) =
      (1 / ((n + 1 : ℕ) : ℝ)) * QY.snd.pmf l := by
    rw [map_comp_eq]; change (Jt.map (fun s => s.2.1)).pmf (l, t) = _
    have : Jt.map (fun s => s.2.1) = (Jt.map (fun s => (s.2.2, s.2.1))).snd := by
      symm; rw [probDist_snd_eq_map_t4, map_comp_eq]; rfl
    rw [this, hJtY]
    change ∑ b' : α, (timeShareDist (Nat.succ_pos n) QY).pmf (b', l, t) = _
    have hsub : ∀ b' : α, (timeShareDist (Nat.succ_pos n) QY).pmf (b', l, t) =
        (1 / ((n + 1 : ℕ) : ℝ)) * ∑ y, if y t = b' then QY.pmf (y, l) else 0 := fun b' => by
      unfold timeShareDist; rw [probDist_map_pmf_t4, Fintype.sum_prod_type]
      simp_rw [ProbDist.prod, ProbDist.uniform, Fintype.card_fin]
      rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single l]
      · rw [Finset.sum_eq_single t]
        · by_cases h : y t = b' <;> simp [h] <;> ring
        · intro _ _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hsub]; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
    change ∑ y, ∑ b', (if y t = b' then QY.pmf (y, l) else 0) = ∑ y, QY.pmf (y, l)
    exact Finset.sum_congr rfl fun y _ => by simp
  rw [hJtQ_pmf]
  change (1 / ((n + 1 : ℕ) : ℝ)) * ∑ x, ∑ y, (if x t = a ∧ y t = b then Q0.pmf (x, l, y) else 0) =
    if ((Jt.map (fun s => (s.1, s.2.2, s.2.1))).map (fun s => s.2.2)).pmf (l, t) = 0 then 0 else
      ((Jt.map (fun s => (s.1, s.2.2, s.2.1))).map (fun s => (s.1, s.2.2))).pmf (a, l, t) *
      ((Jt.map (fun s => (s.1, s.2.2, s.2.1))).map (fun s => (s.2.1, s.2.2))).pmf (b, l, t) /
      ((Jt.map (fun s => (s.1, s.2.2, s.2.1))).map (fun s => s.2.2)).pmf (l, t)
  rw [hJtxz, hJtyz, hJtz]
  by_cases hl : QY.snd.pmf l = 0
  · simp [hl, hQ0_fact]
  · have hne_lt : (1 / ((n + 1 : ℕ) : ℝ)) * QY.snd.pmf l ≠ 0 := mul_ne_zero (by positivity) hl
    rw [ite_eq_right hne_lt]; simp_rw [hQ0_fact, ite_eq_right hl]
    have hfac : ∑ x, ∑ y, (if x t = a ∧ y t = b then QX.pmf (x, l) * QY.pmf (y, l) / QY.snd.pmf l else 0) =
        (∑ x, if x t = a then QX.pmf (x, l) else 0) * (∑ y, if y t = b then QY.pmf (y, l) else 0) / QY.snd.pmf l := by
      rw [Finset.sum_mul, Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : x t = a <;> by_cases hy : y t = b <;> simp [hx, hy]
    rw [hfac]
    have hinv : (1 / ((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp [hinv, hl]

private lemma probDist_mem_simplex_t4 {β : Type*} [Fintype β] (P : ProbDist β) :
    P.pmf ∈ probSimplex β := ⟨P.nonneg, P.sum_one⟩

private lemma ereal_le_coe_of_forall_pos_add {a : EReal} {b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((b + ε : ℝ) : EReal)) : a ≤ (b : EReal) := by
  induction a with
  | bot => exact bot_le
  | top =>
    have h1 := h 1 one_pos
    exact absurd (le_antisymm le_top h1) (EReal.coe_ne_top (b + 1))
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε => EReal.coe_le_coe_iff.mp (h ε hε))

private lemma mutualInfo_data_processing_t4 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (J : ProbDist (α × β × γ)) (hmc : IsMarkovChain J) :
    mutualInfo (J.map (fun t => (t.1, t.2.2))) ≤ mutualInfo (J.map (fun t => (t.1, t.2.1))) := by
  let Q3 := J.map (fun t => (t.1, t.2.2, t.2.1))
  let Q3' := J.map (fun t => (t.1, t.2.1, t.2.2))
  have hmc0 : condMutualInfo Q3 = 0 := hmc
  have hcmi_nn : 0 ≤ condMutualInfo Q3' := condMutualInfo_nonneg Q3'
  let e : α × γ × β ≃ α × β × γ :=
    { toFun := fun t => (t.1, t.2.2, t.2.1)
      invFun := fun t => (t.1, t.2.2, t.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hQ3_eq : Q3' = Q3.map e := by unfold Q3 Q3'; rw [map_comp_eq]; rfl
  have hH_eq : shannonEntropy Q3' = shannonEntropy Q3 := by
    rw [hQ3_eq]; exact shannonEntropy_map_equiv e Q3
  have hswap_uy : Q3'.map (fun q => (q.2.1, q.2.2)) = (Q3.map (fun q => (q.2.1, q.2.2))).map Prod.swap := by
    unfold Q3 Q3'; rw [map_comp_eq, map_comp_eq, map_comp_eq]; rfl
  have hH_uy : shannonEntropy (Q3'.map (fun q => (q.2.1, q.2.2))) =
      shannonEntropy (Q3.map (fun q => (q.2.1, q.2.2))) := by
    rw [hswap_uy]; exact shannonEntropy_swap _
  have hXU : Q3.map (fun q => (q.1, q.2.2)) = J.map (fun t => (t.1, t.2.1)) := by
    unfold Q3; rw [map_comp_eq]; rfl
  have hXY : Q3'.map (fun q => (q.1, q.2.2)) = J.map (fun t => (t.1, t.2.2)) := by
    unfold Q3'; rw [map_comp_eq]; rfl
  have hU : Q3.map (fun q => q.2.2) = (J.map (fun t => (t.1, t.2.1))).snd := by
    rw [probDist_snd_eq_map_t4]; unfold Q3; rw [map_comp_eq, map_comp_eq]; rfl
  have hY : Q3'.map (fun q => q.2.2) = (J.map (fun t => (t.1, t.2.2))).snd := by
    rw [probDist_snd_eq_map_t4]; unfold Q3'; rw [map_comp_eq, map_comp_eq]; rfl
  have hX : (J.map (fun t => (t.1, t.2.2))).fst = (J.map (fun t => (t.1, t.2.1))).fst := by
    rw [probDist_fst_eq_map_t4, probDist_fst_eq_map_t4, map_comp_eq, map_comp_eq]; rfl
  unfold condMutualInfo at hmc0 hcmi_nn
  dsimp only at hmc0 hcmi_nn
  unfold mutualInfo
  rw [hX]
  rw [hXU, hU] at hmc0
  rw [hXY, hY, hH_eq, hH_uy] at hcmi_nn
  linarith

/-! ### 3. Theorem 4(i): Overlap-Kernel Property 4 (Rate Bound per Branch) -/

/-- **Theorem 4(i) (`thm:tv`, overlap-kernel property 4):**
For any DMS code `C` of blocklength `n` with `R, R_c ≥ 0` and `τ := TV(P^{⊗n}, P_{Y^n}) < 1`,
under the conditioned laws `Q0 := P_{· | E = false}` and (when `τ > 0`) `Q1 := P_{· | E = true}`
from `overlap_kernel_properties`:
1. `I_{Q0}(X^n; (M, K)) ≤ n R + 1 / (1 - τ)` and `I_{Q0}(Y^n; (M, K)) ≤ n (R + R_c)`,
2. when `τ > 0`, `I_{Q1}(X^n; (M, K)) ≤ n R + 1 / τ`. -/
theorem overlap_kernel_rate_branch {α : Type*} [Fintype α] {n : ℕ} {R Rc : ℝ} {Rd : WithTop ℝ}
    (C : DmsCode α n R Rc Rd) (P : ProbDist α) (hR : 0 ≤ R) (hRc : 0 ≤ Rc)
    (hτ : tvDistance (iidDist P n) (C.outputDist P hRc) < 1) :
    let J := C.jointLaw P hRc
    let τ := tvDistance (iidDist P n) (C.outputDist P hRc)
    let JE := attachOverlap J (iidDist P n)
    ∃ (Q0 : ProbDist ((Fin n → α) × (Fin C.M × Fin (floorPow2 n Rc)) × (Fin n → α))),
      (∀ t, Q0.pmf t = JE.pmf (t, false) / (1 - τ)) ∧
      IsMarkovChain Q0 ∧
      klDivergence (Q0.map (fun t => t.1)) (iidDist P n) ≤ log2 (1 / (1 - τ)) ∧
      klDivergence (Q0.map (fun t => t.2.2)) (iidDist P n) ≤ log2 (1 / (1 - τ)) ∧
      mutualInfo (Q0.map (fun t => (t.1, t.2.1))) ≤ (n : ℝ) * R + 1 / (1 - τ) ∧
      mutualInfo (Q0.map (fun t => (t.2.2, t.2.1))) ≤ (n : ℝ) * (R + Rc) ∧
      (0 < τ →
        ∃ (Q1 : ProbDist ((Fin n → α) × (Fin C.M × Fin (floorPow2 n Rc)) × (Fin n → α))),
          (∀ t, Q1.pmf t = JE.pmf (t, true) / τ) ∧
          IsMarkovChain Q1 ∧
          klDivergence (Q1.map (fun t => t.1)) (iidDist P n) ≤ log2 (1 / τ) ∧
          mutualInfo (Q1.map (fun t => (t.1, t.2.1))) ≤ (n : ℝ) * R + 1 / τ) := by
  intro J τ JE
  haveI : Nonempty (Fin C.M) := ⟨⟨0, C.hM_pos⟩⟩
  haveI : Nonempty (Fin (floorPow2 n Rc)) := ⟨⟨0, floorPow2_pos n hRc⟩⟩
  have h1mτ_pos : 0 < 1 - τ := by linarith
  have hok := overlap_kernel_properties J (iidDist P n) (C.marginal_X P hRc) (C.isMarkovChain P hRc) hτ
  rcases hok with ⟨hp0_eq, hp1_eq, ⟨Q0, hQ0_pmf, hQ0_mc, hQ0_klx, hQ0_kly⟩, hQ1_ex⟩
  -- Key helper: for any distribution `Q` on `(X × (M × K))`,
  -- `I_Q(X; (M, K)) ≤ I_Q(X; K) + log2 |M|`
  have hmi_split : ∀ (Q : ProbDist ((Fin n → α) × (Fin C.M × Fin (floorPow2 n Rc)))),
      mutualInfo Q ≤ mutualInfo (Q.map (fun p => (p.1, p.2.2))) + log2 (C.M : ℝ) := fun Q => by
    let QXK := Q.map (fun p => (p.1, p.2.2))
    let QK := QXK.snd
    have hQK_eq : Q.snd.snd = QK := by
      unfold QK QXK
      rw [probDist_snd_eq_map_t4, probDist_snd_eq_map_t4, probDist_snd_eq_map_t4, map_comp_eq, map_comp_eq]
      rfl
    have hQX_eq : Q.fst = QXK.fst := by
      rw [probDist_fst_eq_map_t4, probDist_fst_eq_map_t4]; unfold QXK; rw [map_comp_eq]; rfl
    -- `H(X, M, K) ≥ H(X, K)` and `H(M, K) ≤ H(K) + H(M) ≤ H(K) + log2 M`
    have hH_MK : shannonEntropy Q.snd ≤ shannonEntropy QK + log2 (C.M : ℝ) := by
      have h1 := shannonEntropy_subadd Q.snd
      have h2 : shannonEntropy Q.snd.fst ≤ log2 (Fintype.card (Fin C.M) : ℝ) :=
        shannonEntropy_le_log2_card _
      rw [Fintype.card_fin] at h2
      rw [hQK_eq] at h1; linarith
    have hH_XMK : shannonEntropy QXK ≤ shannonEntropy Q := by
      let e : (Fin n → α) × (Fin C.M × Fin (floorPow2 n Rc)) ≃
          ((Fin n → α) × Fin (floorPow2 n Rc)) × Fin C.M :=
        { toFun := fun p => ((p.1, p.2.2), p.2.1)
          invFun := fun q => (q.1.1, (q.2, q.1.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hfst_e : (Q.map e).fst = QXK := by
        rw [probDist_fst_eq_map_t4, map_comp_eq]; rfl
      have hcr := shannonEntropy_chain_rule ((Q.map e).map Prod.swap)
      have hnn := condEntropy_nonneg ((Q.map e).map Prod.swap)
      have hsw := shannonEntropy_swap (Q.map e)
      have hsnd := snd_map_swap (Q.map e)
      have heq := shannonEntropy_map_equiv e Q
      rw [hsw, hsnd, hfst_e] at hcr
      linarith
    unfold mutualInfo; rw [hQX_eq]; linarith
  -- Bound `∑_e P(E = e) I(X^n; K | E = e) = I(X^n; K | E) ≤ H(E) ≤ 1`
  -- Let `R_XKE := JE.map (fun ⟨t, e⟩ => (t.1, t.2.1.2, e))`
  let R_XKE : ProbDist ((Fin n → α) × Fin (floorPow2 n Rc) × Bool) :=
    JE.map (fun p => (p.1.1, p.1.2.1.2, p.2))
  have hXK_indep : R_XKE.map (fun q => (q.1, q.2.1)) =
      (iidDist P n).prod (ProbDist.uniform (α := Fin (floorPow2 n Rc))) := by
    have h1 : R_XKE.map (fun q => (q.1, q.2.1)) =
        (J.map (fun t => (t.1, t.2.1))).map (fun p => (p.1, p.2.2)) := by
      apply probDist_ext_t4; rintro ⟨x, k⟩
      unfold R_XKE; rw [map_comp_eq, map_comp_eq, probDist_map_pmf_t4, probDist_map_pmf_t4]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_bool]
      dsimp only [JE, attachOverlap, Function.comp_apply]
      by_cases h : (t.1, t.2.1.2) = (x, k)
      · simp only [h, ↓reduceIte, Bool.false_eq_true]; ring
      · simp [h]
    rw [h1]
    -- `dmsCode_XK_eq` (from `OperationalModel.lean` is private, prove directly in 10 lines)
    apply probDist_ext_t4; rintro ⟨x, k⟩
    rw [map_comp_eq, probDist_map_pmf_t4, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hsum : ∑ m : Fin C.M, ∑ k' : Fin (floorPow2 n Rc), ∑ y : Fin n → α,
            (if (x, k') = (x, k) then J.pmf (x, (m, k'), y) else 0) =
          ∑ m : Fin C.M, (iidDist P n).pmf x * (1 / (floorPow2 n Rc : ℝ)) * (C.enc (x, k)).pmf m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte]; dsimp only [J, DmsCode.jointLaw]
          rw [← Finset.mul_sum, (C.dec (m, k)).sum_one, mul_one]
        · intro k' _ hne; exact Finset.sum_eq_zero fun _ _ => ite_eq_right (by intro h; exact hne (Prod.mk.inj h).2)
        · intro h; exact absurd (Finset.mem_univ _) h
      trans ∑ m : Fin C.M, (iidDist P n).pmf x * (1 / (floorPow2 n Rc : ℝ)) * (C.enc (x, k)).pmf m
      · rw [← hsum]; refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k' _ =>
          Finset.sum_congr rfl fun y _ => by by_cases h : k' = k <;> simp [Function.comp_apply, h]
      · rw [← Finset.mul_sum, (C.enc (x, k)).sum_one, mul_one]
        change (iidDist P n).pmf x * (1 / (floorPow2 n Rc : ℝ)) =
          (iidDist P n).pmf x * (1 / (Fintype.card (Fin (floorPow2 n Rc)) : ℝ))
        rw [Fintype.card_fin]
    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Function.comp_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- `condMutualInfo R_XKE ≤ 1`:
  -- `I(X; K | E) = H(X, E) + H(K, E) - H(X, K, E) - H(E)`
  -- Since `H(X, E) ≤ H(X) + H(E)`, `H(K, E) ≤ H(K) + H(E)`, `H(X, K, E) ≥ H(X, K) = H(X) + H(K)`,
  -- we get `I(X; K | E) ≤ H(E) ≤ log₂ 2 = 1`!
  have hcmi_le_one : condMutualInfo R_XKE ≤ 1 := by
    have hHE_le1 : shannonEntropy (R_XKE.map (fun q => q.2.2)) ≤ 1 := by
      have h := shannonEntropy_le_log2_card (R_XKE.map (fun q => q.2.2))
      simpa [Fintype.card_bool, log2, div_self (ne_of_gt (Real.log_pos one_lt_two))] using h
    have hHXE : shannonEntropy (R_XKE.map (fun q => (q.1, q.2.2))) ≤
        shannonEntropy (iidDist P n) + shannonEntropy (R_XKE.map (fun q => q.2.2)) := by
      have hsub := shannonEntropy_subadd (R_XKE.map (fun q => (q.1, q.2.2)))
      have hfst : (R_XKE.map (fun q => (q.1, q.2.2))).fst = iidDist P n := by
        rw [probDist_fst_eq_map_t4, map_comp_eq]
        have : R_XKE.map (fun q => q.1) = (R_XKE.map (fun q => (q.1, q.2.1))).fst := by
          symm; rw [probDist_fst_eq_map_t4, map_comp_eq]; rfl
        rw [show Prod.fst ∘ (fun q : (Fin n → α) × Fin (floorPow2 n Rc) × Bool => (q.1, q.2.2)) =
          fun q => q.1 from rfl, this, hXK_indep]
        apply probDist_ext_t4; intro x
        change ∑ k, (iidDist P n).pmf x * (ProbDist.uniform (α := Fin (floorPow2 n Rc))).pmf k = _
        rw [← Finset.mul_sum, ProbDist.uniform.sum_one, mul_one]
      have hsnd : (R_XKE.map (fun q => (q.1, q.2.2))).snd = R_XKE.map (fun q => q.2.2) := by
        rw [probDist_snd_eq_map_t4, map_comp_eq]; rfl
      rwa [hfst, hsnd] at hsub
    have hHKE : shannonEntropy (R_XKE.map (fun q => (q.2.1, q.2.2))) ≤
        shannonEntropy (ProbDist.uniform (α := Fin (floorPow2 n Rc))) +
        shannonEntropy (R_XKE.map (fun q => q.2.2)) := by
      have hsub := shannonEntropy_subadd (R_XKE.map (fun q => (q.2.1, q.2.2)))
      have hfst : (R_XKE.map (fun q => (q.2.1, q.2.2))).fst =
          ProbDist.uniform (α := Fin (floorPow2 n Rc)) := by
        rw [probDist_fst_eq_map_t4, map_comp_eq]
        have : R_XKE.map (fun q => q.2.1) = (R_XKE.map (fun q => (q.1, q.2.1))).snd := by
          symm; rw [probDist_snd_eq_map_t4, map_comp_eq]; rfl
        rw [show Prod.fst ∘ (fun q : (Fin n → α) × Fin (floorPow2 n Rc) × Bool => (q.2.1, q.2.2)) =
          fun q => q.2.1 from rfl, this, hXK_indep]
        apply probDist_ext_t4; intro k
        change ∑ x, (iidDist P n).pmf x * (ProbDist.uniform (α := Fin (floorPow2 n Rc))).pmf k = _
        rw [← Finset.sum_mul, (iidDist P n).sum_one, one_mul]
      have hsnd : (R_XKE.map (fun q => (q.2.1, q.2.2))).snd = R_XKE.map (fun q => q.2.2) := by
        rw [probDist_snd_eq_map_t4, map_comp_eq]; rfl
      rwa [hfst, hsnd] at hsub
    have hHXKE : shannonEntropy (iidDist P n) +
        shannonEntropy (ProbDist.uniform (α := Fin (floorPow2 n Rc))) ≤
        shannonEntropy R_XKE := by
      rw [← shannonEntropy_prod, ← hXK_indep]
      let e : (Fin n → α) × Fin (floorPow2 n Rc) × Bool ≃
          ((Fin n → α) × Fin (floorPow2 n Rc)) × Bool :=
        { toFun := fun q => ((q.1, q.2.1), q.2.2)
          invFun := fun p => (p.1.1, p.1.2, p.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hfst_e : (R_XKE.map e).fst = R_XKE.map (fun q => (q.1, q.2.1)) := by
        rw [probDist_fst_eq_map_t4, map_comp_eq]; rfl
      have hcr := shannonEntropy_chain_rule ((R_XKE.map e).map Prod.swap)
      have hnn := condEntropy_nonneg ((R_XKE.map e).map Prod.swap)
      have hsw := shannonEntropy_swap (R_XKE.map e)
      have hsnd := snd_map_swap (R_XKE.map e)
      have heq := shannonEntropy_map_equiv e R_XKE
      rw [hsw, hsnd, hfst_e] at hcr
      linarith
    unfold condMutualInfo
    linarith
  -- Decompose `condMutualInfo R_XKE` by `e : Bool` into `(1 - τ) I_{Q0}(X; K) + τ I_{Q1}(X; K)`
  -- Even simpler: for any `e : Bool` with `pe > 0` and conditioned distribution `Qe`,
  -- `pe * I(Qe_XK) ≤ condMutualInfo R_XKE` because `condMutualInfo` is a nonnegative sum over `e`!
  have hcond_mi_branch : ∀ (e : Bool) (pe : ℝ) (hpe : 0 < pe)
      (Qe : ProbDist ((Fin n → α) × (Fin C.M × Fin (floorPow2 n Rc)) × (Fin n → α)))
      (hQe : ∀ t, Qe.pmf t = JE.pmf (t, e) / pe)
      (hpe_eq : (JE.map Prod.snd).pmf e = pe),
      mutualInfo (Qe.map (fun t => (t.1, t.2.1.2))) ≤ 1 / pe := by
    intro e pe hpe Qe hQe hpe_eq
    -- `condMutualInfo R_XKE = klDivergence R_XKE (condIndepDist R_XKE)`
    have hcmi_kl : condMutualInfo R_XKE = klDivergence R_XKE (condIndepDist R_XKE) :=
      condMutualInfo_eq_klDivergence R_XKE
    have hQe_xk_eq : ∀ x k, (Qe.map (fun t => (t.1, t.2.1.2))).pmf (x, k) =
        R_XKE.pmf (x, k, e) / pe := fun x k => by
      rw [probDist_map_pmf_t4]; unfold R_XKE; rw [probDist_map_pmf_t4]
      simp_rw [hQe]
      have hdiv : ∀ t, (if (t.1, t.2.1.2) = (x, k) then JE.pmf (t, e) / pe else 0) =
          (if (t.1, t.2.1.2) = (x, k) then JE.pmf (t, e) else 0) / pe := fun t => by split_ifs <;> simp
      simp_rw [hdiv]; rw [← Finset.sum_div]; congr 1
      symm; rw [Fintype.sum_prod_type]; symm
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_bool]
      by_cases h1 : t.1 = x <;> by_cases h2 : t.2.1.2 = k <;> cases e <;> simp [h1, h2]
    have hQe_x_eq : ∀ x, (Qe.map (fun t => (t.1, t.2.1.2))).fst.pmf x =
        (R_XKE.map (fun q => (q.1, q.2.2))).pmf (x, e) / pe := fun x => by
      change ∑ k, (Qe.map (fun t => (t.1, t.2.1.2))).pmf (x, k) = _
      simp_rw [hQe_xk_eq, ← Finset.sum_div]; congr 1
      rw [probDist_map_pmf_t4, Fintype.sum_prod_type]
      symm; rw [Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hQe_k_eq : ∀ k, (Qe.map (fun t => (t.1, t.2.1.2))).snd.pmf k =
        (R_XKE.map (fun q => (q.2.1, q.2.2))).pmf (k, e) / pe := fun k => by
      change ∑ x, (Qe.map (fun t => (t.1, t.2.1.2))).pmf (x, k) = _
      simp_rw [hQe_xk_eq, ← Finset.sum_div]; congr 1
      rw [probDist_map_pmf_t4, Fintype.sum_prod_type]
      symm; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hRE_eq : (R_XKE.map (fun q => q.2.2)).pmf e = pe := by
      rw [← hpe_eq]; unfold R_XKE; rw [map_comp_eq]; rfl
    -- Show `pe * mutualInfo (Qe.map ...) ≤ condMutualInfo R_XKE` by comparing KL sums
    have hpe_mi_le : pe * mutualInfo (Qe.map (fun t => (t.1, t.2.1.2))) ≤ condMutualInfo R_XKE := by
      let Q := Qe.map (fun t => (t.1, t.2.1.2))
      rw [mutualInfo_eq_klDivergence Q, hcmi_kl]
      -- Each slice `e'` in `klDivergence R_XKE (condIndepDist R_XKE)` is `≥ 0`
      -- Specifically, `klDivergence R_XKE (condIndepDist R_XKE) = ∑ e' : Bool, S(e')`
      -- where `S(e) = pe * klDivergence Q (Q.fst.prod Q.snd)` and `S(!e) ≥ 0`!
      have hslice_nn : ∀ e' : Bool,
          0 ≤ ∑ x : Fin n → α, ∑ k : Fin (floorPow2 n Rc),
            if R_XKE.pmf (x, k, e') ≤ 0 then (0 : ℝ) else
              R_XKE.pmf (x, k, e') * log2 (R_XKE.pmf (x, k, e') / (condIndepDist R_XKE).pmf (x, k, e')) := by
        intro e'
        by_cases hpe' : (R_XKE.map (fun q => q.2.2)).pmf e' = 0
        · have h0 : ∀ x k, R_XKE.pmf (x, k, e') = 0 := fun x k => by
            have hle : R_XKE.pmf (x, k, e') ≤ (R_XKE.map (fun q => q.2.2)).pmf e' := by
              refine le_trans ?_ (le_of_eq (probDist_map_pmf_t4 R_XKE (fun q => q.2.2) e').symm)
              have := Finset.single_le_sum (f := fun q => if q.2.2 = e' then R_XKE.pmf q else 0)
                (fun q _ => by split_ifs <;> [exact R_XKE.nonneg q; exact le_rfl])
                (Finset.mem_univ (x, k, e'))
              simp only [↓reduceIte] at this
              exact this.trans (le_of_eq (Finset.sum_congr rfl fun q _ => by split_ifs <;> rfl))
            exact le_antisymm (hle.trans hpe'.le) (R_XKE.nonneg _)
          simp [h0]
        · have hpe'_pos : 0 < (R_XKE.map (fun q => q.2.2)).pmf e' :=
            lt_of_le_of_ne ((R_XKE.map _).nonneg e') (Ne.symm hpe')
          let pe' := (R_XKE.map (fun q => q.2.2)).pmf e'
          let Qe' : ProbDist ((Fin n → α) × Fin (floorPow2 n Rc)) :=
            { pmf := fun p => R_XKE.pmf (p.1, p.2, e') / pe'
              nonneg := fun p => div_nonneg (R_XKE.nonneg _) hpe'_pos.le
              sum_one := by
                rw [Fintype.sum_prod_type]
                simp_rw [← Finset.sum_div]
                have hsum : ∑ x : Fin n → α, ∑ k : Fin (floorPow2 n Rc), R_XKE.pmf (x, k, e') = pe' := by
                  dsimp only [pe']; rw [probDist_map_pmf_t4, Fintype.sum_prod_type]
                  symm; refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.sum_eq_single e']
                  · simp
                  · intro b _ hne; simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [hsum, div_self hpe'] }
          have hQe'_fst : ∀ x, Qe'.fst.pmf x = (R_XKE.map (fun q => (q.1, q.2.2))).pmf (x, e') / pe' := fun x => by
            change ∑ k, R_XKE.pmf (x, k, e') / pe' = _
            rw [← Finset.sum_div]; congr 1
            rw [probDist_map_pmf_t4, Fintype.sum_prod_type]
            symm; rw [Finset.sum_eq_single x]
            · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_eq_single e']
              · simp
              · intro b _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hQe'_snd : ∀ k, Qe'.snd.pmf k = (R_XKE.map (fun q => (q.2.1, q.2.2))).pmf (k, e') / pe' := fun k => by
            change ∑ x, R_XKE.pmf (x, k, e') / pe' = _
            rw [← Finset.sum_div]; congr 1
            rw [probDist_map_pmf_t4, Fintype.sum_prod_type]
            symm; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
            · rw [Finset.sum_eq_single e']
              · simp
              · intro b _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro k' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have heq_slice : ∑ x : Fin n → α, ∑ k : Fin (floorPow2 n Rc),
              (if R_XKE.pmf (x, k, e') ≤ 0 then (0 : ℝ) else
                R_XKE.pmf (x, k, e') * log2 (R_XKE.pmf (x, k, e') / (condIndepDist R_XKE).pmf (x, k, e'))) =
              pe' * klDivergence Qe' (Qe'.fst.prod Qe'.snd) := by
            unfold klDivergence; rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            have hci_pmf : (condIndepDist R_XKE).pmf (x, k, e') =
                pe' * (Qe'.fst.prod Qe'.snd).pmf (x, k) := by
              change (if (R_XKE.map (fun q => q.2.2)).pmf e' = 0 then 0 else
                (R_XKE.map (fun q => (q.1, q.2.2))).pmf (x, e') *
                (R_XKE.map (fun q => (q.2.1, q.2.2))).pmf (k, e') /
                (R_XKE.map (fun q => q.2.2)).pmf e') =
                pe' * (Qe'.fst.pmf x * Qe'.snd.pmf k)
              have hpe'_ne : pe' ≠ 0 := hpe'
              rw [ite_eq_right hpe', hQe'_fst, hQe'_snd]
              change (R_XKE.map (fun q => (q.1, q.2.2))).pmf (x, e') *
                  (R_XKE.map (fun q => (q.2.1, q.2.2))).pmf (k, e') / pe' =
                pe' * ((R_XKE.map (fun q => (q.1, q.2.2))).pmf (x, e') / pe' *
                  ((R_XKE.map (fun q => (q.2.1, q.2.2))).pmf (k, e') / pe'))
              field_simp [hpe'_ne]
            have hpmf : R_XKE.pmf (x, k, e') = pe' * Qe'.pmf (x, k) := by
              dsimp only [Qe']; exact (mul_div_cancel₀ _ hpe').symm
            rw [hpmf, hci_pmf]
            by_cases hq : Qe'.pmf (x, k) ≤ 0
            · have hq0 : Qe'.pmf (x, k) = 0 := le_antisymm hq (Qe'.nonneg _)
              simp [hq0]
            · have hqpos : 0 < Qe'.pmf (x, k) := lt_of_not_ge hq
              rw [ite_eq_right (not_le.mpr (mul_pos hpe'_pos hqpos)), ite_eq_right hq,
                  mul_div_mul_left _ _ hpe']
              ring
          rw [heq_slice]
          exact mul_nonneg hpe'_pos.le (mutualInfo_eq_klDivergence Qe' ▸ mutualInfo_nonneg Qe')
      have heq_e : pe * klDivergence Q (Q.fst.prod Q.snd) =
          ∑ x : Fin n → α, ∑ k : Fin (floorPow2 n Rc),
            if R_XKE.pmf (x, k, e) ≤ 0 then (0 : ℝ) else
              R_XKE.pmf (x, k, e) * log2 (R_XKE.pmf (x, k, e) / (condIndepDist R_XKE).pmf (x, k, e)) := by
        unfold klDivergence; rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        have hci_pmf : (condIndepDist R_XKE).pmf (x, k, e) =
            pe * (Q.fst.prod Q.snd).pmf (x, k) := by
          change (if (R_XKE.map (fun q => q.2.2)).pmf e = 0 then 0 else
            (R_XKE.map (fun q => (q.1, q.2.2))).pmf (x, e) *
            (R_XKE.map (fun q => (q.2.1, q.2.2))).pmf (k, e) /
            (R_XKE.map (fun q => q.2.2)).pmf e) =
            pe * (Q.fst.pmf x * Q.snd.pmf k)
          rw [hRE_eq, ite_eq_right (ne_of_gt hpe), hQe_x_eq, hQe_k_eq]; field_simp [ne_of_gt hpe]
        have hpmf : R_XKE.pmf (x, k, e) = pe * Q.pmf (x, k) := by
          have := hQe_xk_eq x k; field_simp [ne_of_gt hpe] at this; linarith
        rw [hpmf, hci_pmf]
        by_cases hq : Q.pmf (x, k) ≤ 0
        · have hq0 : Q.pmf (x, k) = 0 := le_antisymm hq (Q.nonneg _)
          simp [hq0]
        · have hqpos : 0 < Q.pmf (x, k) := lt_of_not_ge hq
          rw [ite_eq_right (not_le.mpr (mul_pos hpe hqpos)), ite_eq_right hq,
              mul_div_mul_left _ _ (ne_of_gt hpe)]
          ring
      rw [heq_e]
      unfold klDivergence
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      trans ∑ e' : Bool, ∑ x : Fin n → α, ∑ k : Fin (floorPow2 n Rc),
          if R_XKE.pmf (x, k, e') ≤ 0 then (0 : ℝ) else
            R_XKE.pmf (x, k, e') * log2 (R_XKE.pmf (x, k, e') / (condIndepDist R_XKE).pmf (x, k, e'))
      · exact Finset.single_le_sum (fun b _ => hslice_nn b) (Finset.mem_univ e)
      · refine le_of_eq ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    have hle1 : pe * mutualInfo (Qe.map (fun t => (t.1, t.2.1.2))) ≤ 1 := hpe_mi_le.trans hcmi_le_one
    rwa [le_div_iff₀' hpe]
  -- Assemble the `log2 C.M ≤ n * R` bound
  have hlogM_le : log2 (C.M : ℝ) ≤ (n : ℝ) * R := by
    calc log2 (C.M : ℝ)
        ≤ log2 (floorPow2 n R : ℝ) := by
          unfold log2
          exact div_le_div_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast C.hM_pos) (by exact_mod_cast C.hM_le))
            (Real.log_pos one_lt_two).le
      _ ≤ (n : ℝ) * R := log2_floorPow2_le n hR
  -- `I_{Q0}(X^n; (M, K)) ≤ n * R + 1 / (1 - τ)`
  have hQ0_IX : mutualInfo (Q0.map (fun t => (t.1, t.2.1))) ≤ (n : ℝ) * R + 1 / (1 - τ) := by
    have h1 := hmi_split (Q0.map (fun t => (t.1, t.2.1)))
    have h2 : (Q0.map (fun t => (t.1, t.2.1))).map (fun p => (p.1, p.2.2)) =
        Q0.map (fun t => (t.1, t.2.1.2)) := by rw [map_comp_eq]; rfl
    rw [h2] at h1
    have h3 := hcond_mi_branch false (1 - τ) h1mτ_pos Q0 hQ0_pmf hp0_eq
    linarith
  -- `I_{Q0}(Y^n; (M, K)) ≤ H_{Q0}(M, K) ≤ n * (R + Rc)`
  have hQ0_IY : mutualInfo (Q0.map (fun t => (t.2.2, t.2.1))) ≤ (n : ℝ) * (R + Rc) := by
    let QYL := Q0.map (fun t => (t.2.2, t.2.1))
    have hmi_le : mutualInfo QYL ≤ shannonEntropy QYL.snd := by
      have hnn := condEntropy_nonneg (QYL.map Prod.swap)
      have hsw := shannonEntropy_swap QYL
      have h1 := shannonEntropy_chain_rule (QYL.map Prod.swap)
      rw [hsw, snd_map_swap] at h1
      unfold mutualInfo; linarith
    have hH_le : shannonEntropy QYL.snd ≤ (n : ℝ) * (R + Rc) := by
      calc shannonEntropy QYL.snd
          ≤ log2 (Fintype.card (Fin C.M × Fin (floorPow2 n Rc)) : ℝ) := shannonEntropy_le_log2_card _
        _ = log2 ((C.M : ℝ) * (floorPow2 n Rc : ℝ)) := by simp [Fintype.card_prod]
        _ = log2 (C.M : ℝ) + log2 (floorPow2 n Rc : ℝ) :=
            log2_mul_pos (by exact_mod_cast C.hM_pos) (by exact_mod_cast floorPow2_pos n hRc)
        _ ≤ (n : ℝ) * R + (n : ℝ) * Rc := add_le_add hlogM_le (log2_floorPow2_le n hRc)
        _ = (n : ℝ) * (R + Rc) := by ring
    exact hmi_le.trans hH_le
  refine ⟨Q0, hQ0_pmf, hQ0_mc, hQ0_klx, hQ0_kly, hQ0_IX, hQ0_IY, fun hτ_pos => ?_⟩
  obtain ⟨Q1, hQ1_pmf, hQ1_mc, hQ1_klx⟩ := hQ1_ex hτ_pos
  have hQ1_IX : mutualInfo (Q1.map (fun t => (t.1, t.2.1))) ≤ (n : ℝ) * R + 1 / τ := by
    have h1 := hmi_split (Q1.map (fun t => (t.1, t.2.1)))
    have h2 : (Q1.map (fun t => (t.1, t.2.1))).map (fun p => (p.1, p.2.2)) =
        Q1.map (fun t => (t.1, t.2.1.2)) := by rw [map_comp_eq]; rfl
    rw [h2] at h1
    have h3 := hcond_mi_branch true τ hτ_pos Q1 hQ1_pmf hp1_eq
    linarith
  exact ⟨Q1, hQ1_pmf, hQ1_mc, hQ1_klx, hQ1_IX⟩

/-! ### 4. Theorem 4(i): Full Operational Converse & Achievability (DMS) -/

/-- `dmsDRD P d R ≤ dmsDPerf P d R Rc` for all `R, R_c ≥ 0`. -/
lemma dmsDRD_le_dmsDPerf {α : Type*} [Fintype α] (P : ProbDist α) (d : α → α → ℝ)
    {R Rc : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) :
    dmsDRD P d R ≤ dmsDPerf P d R Rc := by
  obtain ⟨J, hJ_feas, hJ_eq⟩ := dmsRklOpt_attained P d hR hRc le_rfl
  rw [show dmsDPerf P d R Rc = expectDist J (fun t => d t.1 t.2.2) from hJ_eq.symm]
  unfold dmsDRD
  haveI : Nonempty α := by
    by_contra h
    have h0 : ∑ a : α, P.pmf a = 0 := Finset.sum_eq_zero fun a _ => absurd ⟨a⟩ h
    linarith [P.sum_one]
  have hbdd : BddBelow { val : ℝ | ∃ Q : ProbDist (α × α),
      Q.fst = P ∧ mutualInfo Q ≤ R ∧ val = expectDist Q (fun p => d p.1 p.2) } := by
    let M := Finset.univ.sup' ⟨(Classical.arbitrary α, Classical.arbitrary α), Finset.mem_univ _⟩
      (fun p : α × α => |d p.1 p.2|)
    refine ⟨-M, ?_⟩
    rintro val ⟨Q, _, _, rfl⟩
    unfold expectDist
    calc -M = ∑ p : α × α, Q.pmf p * (-M) := by rw [← Finset.sum_mul, Q.sum_one, one_mul]
      _ ≤ ∑ p : α × α, Q.pmf p * d p.1 p.2 := Finset.sum_le_sum fun p _ => by
          refine mul_le_mul_of_nonneg_left ?_ (Q.nonneg p)
          have hle : |d p.1 p.2| ≤ M := Finset.le_sup' (f := fun q : α × α => |d q.1 q.2|) (Finset.mem_univ p)
          linarith [(abs_le.mp hle).1]
  refine csInf_le hbdd ?_
  let QXY := J.map (fun t => (t.1, t.2.2))
  refine ⟨QXY, ?_, ?_, ?_⟩
  · rw [probDist_fst_eq_map_t4]; unfold QXY; rw [map_comp_eq]; exact hJ_feas.1
  · exact (mutualInfo_data_processing_t4 J hJ_feas.2.1).trans hJ_feas.2.2.2.1
  · unfold expectDist QXY
    simp_rw [probDist_map_pmf_t4, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single (t.1, t.2.2)]
    · simp
    · intro p _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Continuity / left-approximation of `dmsDPerf P d R Rc` in `R` on `(0, ∞)` via `etaMixDist`:
for any `η ∈ [0, 1]` and `0 ≤ d ≤ dmax`,
`dmsDPerf P d ((1 - η) * R) Rc ≤ dmsDPerf P d R Rc + η * dmax`. -/
lemma dmsDPerf_scale_rate_le {α : Type*} [Fintype α] (P : ProbDist α) (d : α → α → ℝ)
    {R Rc η dmax : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hd_nn : ∀ a b, 0 ≤ d a b) (hd_le : ∀ a b, d a b ≤ dmax)
    (hCara : CitedCaratheodory α d) :
    dmsDPerf P d ((1 - η) * R) Rc ≤ dmsDPerf P d R Rc + η * dmax := by
  obtain ⟨J, hJ_feas, hJ_eq⟩ := dmsRklOpt_attained P d hR hRc le_rfl
  let J' := etaMixDist J hη0 hη1
  have hmc' : IsMarkovChain J' := etaMixDist_isMarkovChain J hJ_feas.2.1 hη0 hη1
  obtain ⟨Jc, hJc_mc, hJc_X, hJc_Y, hJc_IX, hJc_IY, hJc_d⟩ := hCara.reduce J' hmc'
  have hJc_feas : DmsRklFeasible P ((1 - η) * R) Rc 0 Jc := by
    have hX' : Jc.map (fun t => t.1) = P := by rw [hJc_X, etaMixDist_map_X, hJ_feas.1]
    have hY' : Jc.map (fun t => t.2.2) = J.map (fun t => t.2.2) := by rw [hJc_Y, etaMixDist_map_Y]
    have hIX' : mutualInfo (Jc.map (fun t => (t.1, t.2.1))) ≤ (1 - η) * R := by
      rw [hJc_IX, etaMixDist_mutualInfo_X]
      exact mul_le_mul_of_nonneg_left hJ_feas.2.2.2.1 (by linarith)
    have hIY' : mutualInfo (Jc.map (fun t => (t.2.2, t.2.1))) ≤ (1 - η) * R + Rc := by
      rw [hJc_IY, etaMixDist_mutualInfo_Y]
      have hkl_nn : 0 ≤ klDivergence (J.map (fun t => t.2.2)) P :=
        klDivergence_nonneg _ _ hJ_feas.2.2.1
      have hIY_le : mutualInfo (J.map (fun t => (t.2.2, t.2.1))) ≤ R + Rc := by
        have := hJ_feas.2.2.2.2
        linarith [le_max_left (mutualInfo (J.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0]
      nlinarith
    refine ⟨hX', hJc_mc, hY' ▸ hJ_feas.2.2.1, hIX', ?_⟩
    rw [hY', max_eq_right (by linarith : mutualInfo (Jc.map (fun t => (t.2.2, t.2.1))) - ((1 - η) * R + Rc) ≤ 0),
        add_zero]
    have hkl_le : klDivergence (J.map (fun t => t.2.2)) P ≤ 0 := by
      have := hJ_feas.2.2.2.2
      linarith [le_max_right (mutualInfo (J.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0]
    exact hkl_le
  have hopt_le : dmsDPerf P d ((1 - η) * R) Rc ≤ expectDist Jc (fun t => d t.1 t.2.2) := by
    unfold dmsDPerf dmsRklOpt
    have hbdd : BddBelow { val : ℝ | ∃ J0 : ProbDist (α × Fin (2 * Fintype.card α + 1) × α),
        DmsRklFeasible P ((1 - η) * R) Rc 0 J0 ∧ val = expectDist J0 (fun t => d t.1 t.2.2) } :=
      ⟨0, by rintro val ⟨J0, _, rfl⟩; exact Finset.sum_nonneg fun t _ => mul_nonneg (J0.nonneg t) (hd_nn _ _)⟩
    exact csInf_le hbdd ⟨Jc, hJc_feas, rfl⟩
  have hind_le : expectDist ((J.map (fun s => s.1)).prod (J.map (fun s => s.2.2))) (fun p => d p.1 p.2) ≤ dmax := by
    unfold expectDist
    calc ∑ p : α × α, ((J.map (fun s => s.1)).prod (J.map (fun s => s.2.2))).pmf p * d p.1 p.2
        ≤ ∑ p : α × α, ((J.map (fun s => s.1)).prod (J.map (fun s => s.2.2))).pmf p * dmax :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hd_le _ _) (((J.map _).prod _).nonneg p)
      _ = dmax := by rw [← Finset.sum_mul, ((J.map _).prod _).sum_one, one_mul]
  have hd_eq : expectDist Jc (fun t => d t.1 t.2.2) =
      (1 - η) * dmsDPerf P d R Rc +
        η * expectDist ((J.map (fun s => s.1)).prod (J.map (fun s => s.2.2))) (fun p => d p.1 p.2) := by
    dsimp only [J'] at hJc_d
    rw [hJc_d, etaMixDist_expectDist, hJ_eq]; rfl
  have hdperf_nn : 0 ≤ dmsDPerf P d R Rc := by
    rw [show dmsDPerf P d R Rc = expectDist J (fun t => d t.1 t.2.2) from hJ_eq.symm]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (J.nonneg t) (hd_nn _ _)
  nlinarith

/-- Left-approximation of `dmsDRD P d R` in `R` via convex mixing with `P × Q.snd`:
for any `η ∈ [0, 1]` and `0 ≤ d ≤ dmax`,
`dmsDRD P d ((1 - η) * R) ≤ dmsDRD P d R + η * dmax`. -/
lemma dmsDRD_scale_rate_le {α : Type*} [Fintype α] (P : ProbDist α) (d : α → α → ℝ)
    {R η dmax : ℝ} (hR : 0 ≤ R) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hd_nn : ∀ a b, 0 ≤ d a b) (hd_le : ∀ a b, d a b ≤ dmax) :
    dmsDRD P d ((1 - η) * R) ≤ dmsDRD P d R + η * dmax := by
  have hne : { val : ℝ | ∃ Q : ProbDist (α × α),
      Q.fst = P ∧ mutualInfo Q ≤ R ∧ val = expectDist Q (fun p => d p.1 p.2) }.Nonempty := by
    refine ⟨expectDist (P.prod P) (fun p => d p.1 p.2), P.prod P, ?_, ?_, rfl⟩
    · apply probDist_ext_t4; intro a
      change ∑ b, P.pmf a * P.pmf b = P.pmf a; rw [← Finset.mul_sum, P.sum_one, mul_one]
    · have hfst : (P.prod P).fst = P := by
        apply probDist_ext_t4; intro a
        change ∑ b, P.pmf a * P.pmf b = P.pmf a; rw [← Finset.mul_sum, P.sum_one, mul_one]
      have hsnd : (P.prod P).snd = P := by
        apply probDist_ext_t4; intro b
        change ∑ a, P.pmf a * P.pmf b = P.pmf b; rw [← Finset.sum_mul, P.sum_one, one_mul]
      have hmi0 : mutualInfo (P.prod P) = 0 := by rw [mutualInfo_eq_zero_iff_indep, hfst, hsnd]
      linarith
  have hbdd' : BddBelow { val : ℝ | ∃ Q : ProbDist (α × α),
      Q.fst = P ∧ mutualInfo Q ≤ (1 - η) * R ∧ val = expectDist Q (fun p => d p.1 p.2) } :=
    ⟨0, by rintro val ⟨Q, _, _, rfl⟩; exact Finset.sum_nonneg fun p _ => mul_nonneg (Q.nonneg p) (hd_nn _ _)⟩
  -- For any feasible `Q` at rate `R`, build `J_Q` on `α × α × α` with `U = Y` and apply `etaMixDist`
  suffices h : ∀ val ∈ { val : ℝ | ∃ Q : ProbDist (α × α),
      Q.fst = P ∧ mutualInfo Q ≤ R ∧ val = expectDist Q (fun p => d p.1 p.2) },
      dmsDRD P d ((1 - η) * R) - η * dmax ≤ val by
    have := le_csInf hne h
    change dmsDRD P d ((1 - η) * R) - η * dmax ≤ dmsDRD P d R at this
    linarith
  rintro val ⟨Q, hQ_fst, hQ_mi, rfl⟩
  let JQ : ProbDist (α × α × α) := Q.map (fun p => (p.1, p.2, p.2))
  let JQ' := etaMixDist JQ hη0 hη1
  let Q' : ProbDist (α × α) := JQ'.map (fun t => (t.1, t.2.2))
  have hJQ_X : JQ.map (fun t => t.1) = P := by
    unfold JQ; rw [map_comp_eq, show (fun t : α × α × α => t.1) ∘ (fun p : α × α => (p.1, p.2, p.2)) = Prod.fst from rfl,
      ← probDist_fst_eq_map_t4]; exact hQ_fst
  have hJQ_Y : JQ.map (fun t => t.2.2) = Q.snd := by
    unfold JQ; rw [map_comp_eq, show (fun t : α × α × α => t.2.2) ∘ (fun p : α × α => (p.1, p.2, p.2)) = Prod.snd from rfl,
      ← probDist_snd_eq_map_t4]
  have hJQ_XU : JQ.map (fun t => (t.1, t.2.1)) = Q := by
    unfold JQ; rw [map_comp_eq]; exact probDist_map_id_t4 Q
  have hJQ_mc : IsMarkovChain JQ := by
    unfold IsMarkovChain
    rw [condMutualInfo_eq_zero_iff]
    let R3 := JQ.map (fun t => (t.1, t.2.2, t.2.1))
    apply probDist_ext_t4; rintro ⟨x, y, u⟩
    have hR3_pmf : R3.pmf (x, y, u) = if y = u then Q.pmf (x, y) else 0 := by
      unfold R3 JQ; rw [map_comp_eq, probDist_map_pmf_t4, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · by_cases hyu : y = u <;> simp [hyu]
        · intro y' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR3_xz : (R3.map (fun t => (t.1, t.2.2))).pmf (x, u) = Q.pmf (x, u) := by
      have : R3.map (fun t => (t.1, t.2.2)) = Q := by unfold R3 JQ; rw [map_comp_eq, map_comp_eq]; exact probDist_map_id_t4 Q
      rw [this]
    have hR3_yz : (R3.map (fun t => (t.2.1, t.2.2))).pmf (y, u) = if y = u then Q.snd.pmf u else 0 := by
      unfold R3 JQ; rw [map_comp_eq, map_comp_eq, probDist_map_pmf_t4, Fintype.sum_prod_type]
      by_cases hyu : y = u
      · subst hyu; rw [ite_eq_left rfl]
        simp only [Function.comp_apply, Prod.mk.injEq, and_self]
        change ∑ x', ∑ y', (if y' = y then Q.pmf (x', y') else 0) = ∑ x', Q.pmf (x', y)
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hyu]
        exact Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => by
          simp only [Function.comp_apply, Prod.mk.injEq]
          exact ite_eq_right (fun ⟨h1, h2⟩ => hyu (h1.symm.trans h2))
    have hR3_z : (R3.map (fun t => t.2.2)).pmf u = Q.snd.pmf u := by
      have : R3.map (fun t => t.2.2) = Q.snd := by
        unfold R3 JQ; rw [map_comp_eq, map_comp_eq,
          show ((fun t : α × α × α => t.2.2) ∘ fun t : α × α × α => (t.1, t.2.2, t.2.1)) ∘
            (fun p : α × α => (p.1, p.2, p.2)) = Prod.snd from rfl, ← probDist_snd_eq_map_t4]
      rw [this]
    rw [hR3_pmf]
    change (if y = u then Q.pmf (x, y) else 0) =
      if (R3.map (fun t => t.2.2)).pmf u = 0 then 0 else
        (R3.map (fun t => (t.1, t.2.2))).pmf (x, u) *
        (R3.map (fun t => (t.2.1, t.2.2))).pmf (y, u) / (R3.map (fun t => t.2.2)).pmf u
    rw [hR3_xz, hR3_yz, hR3_z]
    by_cases hu : Q.snd.pmf u = 0
    · simp only [hu, ↓reduceIte]
      by_cases hyu : y = u
      · subst hyu; rw [ite_eq_left rfl]
        have hle : Q.pmf (x, y) ≤ Q.snd.pmf y :=
          Finset.single_le_sum (fun x' _ => Q.nonneg (x', y)) (Finset.mem_univ x)
        exact le_antisymm (hle.trans hu.le) (Q.nonneg _)
      · rw [ite_eq_right hyu]
    · rw [ite_eq_right hu]
      by_cases hyu : y = u
      · subst hyu; simp only [↓reduceIte]; field_simp [hu]
      · simp [hyu]
  have hQ'_fst : Q'.fst = P := by
    rw [probDist_fst_eq_map_t4]; unfold Q'; rw [map_comp_eq]
    exact (etaMixDist_map_X JQ hη0 hη1).trans hJQ_X
  have hQ'_mi : mutualInfo Q' ≤ (1 - η) * R := by
    -- Data processing: `X - U' - Y` under `JQ'`, so `I(X; Y) ≤ I(X; U') = (1 - η) I(X; U) ≤ (1 - η) R`
    have hmc' : IsMarkovChain JQ' := etaMixDist_isMarkovChain JQ hJQ_mc hη0 hη1
    have hdp : mutualInfo Q' ≤ mutualInfo (JQ'.map (fun t => (t.1, t.2.1))) :=
      mutualInfo_data_processing_t4 JQ' hmc'
    calc mutualInfo Q'
        ≤ mutualInfo (JQ'.map (fun t => (t.1, t.2.1))) := hdp
      _ = (1 - η) * mutualInfo (JQ.map (fun t => (t.1, t.2.1))) := etaMixDist_mutualInfo_X JQ hη0 hη1
      _ = (1 - η) * mutualInfo Q := by rw [hJQ_XU]
      _ ≤ (1 - η) * R := mul_le_mul_of_nonneg_left hQ_mi (by linarith)
  have hQ'_dist : expectDist Q' (fun p => d p.1 p.2) ≤ expectDist Q (fun p => d p.1 p.2) + η * dmax := by
    have h1 : expectDist Q' (fun p => d p.1 p.2) = expectDist JQ' (fun t => d t.1 t.2.2) := by
      unfold expectDist Q'; simp_rw [probDist_map_pmf_t4, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single (t.1, t.2.2)]
      · simp
      · intro p _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : expectDist JQ (fun t => d t.1 t.2.2) = expectDist Q (fun p => d p.1 p.2) := by
      unfold expectDist JQ; simp_rw [probDist_map_pmf_t4, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single (p.1, p.2, p.2)]
      · simp
      · intro t _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hind : expectDist ((JQ.map (fun s => s.1)).prod (JQ.map (fun s => s.2.2))) (fun p => d p.1 p.2) ≤ dmax := by
      unfold expectDist
      calc ∑ p : α × α, _ * d p.1 p.2
          ≤ ∑ p : α × α, _ * dmax := Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hd_le _ _) (((JQ.map _).prod _).nonneg p)
        _ = dmax := by rw [← Finset.sum_mul, ((JQ.map _).prod _).sum_one, one_mul]
    have hQ_nn : 0 ≤ expectDist Q (fun p => d p.1 p.2) :=
      Finset.sum_nonneg fun p _ => mul_nonneg (Q.nonneg p) (hd_nn _ _)
    rw [h1, etaMixDist_expectDist, h2]
    nlinarith
  have hle : dmsDRD P d ((1 - η) * R) ≤ expectDist Q' (fun p => d p.1 p.2) :=
    csInf_le hbdd' ⟨Q', hQ'_fst, hQ'_mi, rfl⟩
  linarith

set_option maxHeartbeats 1200000 in
/-- **Theorem 4(i) (`thm:tv`, finite-alphabet DMS full operational characterization):**
For every finite-alphabet DMS `P`, bounded distortion `0 ≤ d ≤ d_max`, and `R, R_c, P ≥ 0`
(with `R_d = ∞`), setting `t := min P 1`:
`D*_TV(R, R_c, ∞, P) = (1 - t) D_perf(R, R_c) + t D_RD(R)`
(assuming `CitedCaratheodory`, `CitedWagnerPerfDms` on `[0, R]`, and `CitedShannonRDDms` on `[0, R]`). -/
theorem thm_tv_dms_full {α : Type*} [Fintype α]
    (P : ProbDist α) (d : α → α → ℝ) {R Rc Pper dmax : ℝ}
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ Pper)
    (hd_nn : ∀ a b, 0 ≤ d a b) (hd_le : ∀ a b, d a b ≤ dmax)
    (hCara : CitedCaratheodory α d)
    (hWagner : ∀ R', 0 ≤ R' → R' ≤ R → CitedWagnerPerfDms α P d R' Rc hRc)
    (hRD : ∀ R', 0 ≤ R' → R' ≤ R → CitedShannonRDDms α P d R') :
    let t := min Pper 1
    dmsDStar P d (dmsPerTV P) R Rc ⊤ hRc Pper =
      (((1 - t) * dmsDPerf P d R Rc + t * dmsDRD P d R : ℝ) : EReal) := by
  intro t
  have hdmax_nn : 0 ≤ dmax := by
    by_cases hne : Nonempty α
    · obtain ⟨a⟩ := hne; exact (hd_nn a a).trans (hd_le a a)
    · have h0 : ∑ a : α, P.pmf a = 0 := Finset.sum_eq_zero fun a _ => absurd ⟨a⟩ hne
      linarith [P.sum_one]
  -- Case 1: `Pper ≥ 1`, so `t = 1` and the TV constraint is vacuous
  by_cases hP1 : 1 ≤ Pper
  · have ht1 : t = 1 := min_eq_right hP1
    rw [ht1]; simp only [sub_self, zero_mul, one_mul, zero_add]
    apply le_antisymm
    · obtain ⟨C0, hC0_dist⟩ := (hRD R hR le_rfl).achievable
      let C : ∀ n : ℕ, DmsCode α (n + 1) R Rc ⊤ := fun n =>
        { M := (C0 n).M
          hM_pos := (C0 n).hM_pos
          hM_le := (C0 n).hM_le
          enc := fun xk => (C0 n).enc (xk.1, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)
          dec := fun mk => (C0 n).dec (mk.1, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)
          hRd := fun _ h => absurd h (by simp) }
      have hK0_eq : ∀ n : ℕ, floorPow2 (n + 1) 0 = 1 := fun n => by unfold floorPow2; norm_num
      have hdist_eq : ∀ n : ℕ, (C n).distortion P d hRc = (C0 n).distortion P d le_rfl := fun n => by
        have hK_pos : (0 : ℝ) < (floorPow2 (n + 1) Rc : ℝ) := by exact_mod_cast floorPow2_pos (n + 1) hRc
        have hK0 : (floorPow2 (n + 1) 0 : ℝ) = 1 := by exact_mod_cast hK0_eq n
        unfold DmsCode.distortion expectDist; congr 1
        simp_rw [Fintype.sum_prod_type]; dsimp only [DmsCode.jointLaw, C]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
        symm
        rw [Finset.sum_eq_single (⟨0, floorPow2_pos (n + 1) le_rfl⟩ : Fin (floorPow2 (n + 1) 0))]
        · refine Finset.sum_congr rfl fun y _ => by simp [hK0]; field_simp [ne_of_gt hK_pos]
        · intro k _ hne; exact absurd (Fin.ext (by have := hK0_eq n; have := k.isLt; omega : k.val = 0)) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      have hach : DmsAchievable P d (dmsPerTV P) R Rc ⊤ hRc (dmsDRD P d R) Pper := by
        refine ⟨C, by simpa [hdist_eq] using hC0_dist, ?_⟩
        refine limsup_le_of_eventually_le (Eventually.of_forall fun n => ?_)
        unfold dmsPerTV
        refine EReal.coe_le_coe_iff.mpr ?_
        have htv1 : tvDistance (iidDist P (n + 1)) ((C n).outputDist P hRc) ≤ 1 := by
          unfold tvDistance
          have h1 : ∑ y, |(iidDist P (n + 1)).pmf y - ((C n).outputDist P hRc).pmf y| ≤
              ∑ y, ((iidDist P (n + 1)).pmf y + ((C n).outputDist P hRc).pmf y) :=
            Finset.sum_le_sum fun y _ => by
              calc |(iidDist P (n + 1)).pmf y - ((C n).outputDist P hRc).pmf y|
                  ≤ |(iidDist P (n + 1)).pmf y| + |((C n).outputDist P hRc).pmf y| := abs_sub _ _
                _ = (iidDist P (n + 1)).pmf y + ((C n).outputDist P hRc).pmf y := by
                    rw [abs_of_nonneg ((iidDist P (n + 1)).nonneg y),
                        abs_of_nonneg (((C n).outputDist P hRc).nonneg y)]
          rw [Finset.sum_add_distrib, (iidDist P (n + 1)).sum_one, ((C n).outputDist P hRc).sum_one] at h1
          linarith
        exact htv1.trans hP1
      exact sInf_le ⟨dmsDRD P d R, rfl, hach⟩
    · refine le_sInf ?_
      rintro x ⟨D, rfl, ⟨C, hD, _⟩⟩
      exact ((hRD R hR le_rfl).converse Rc hRc ⊤ C).trans hD
  -- Case 2: `0 ≤ Pper < 1`, so `t = Pper`
  push Not at hP1
  have ht_eq : t = Pper := min_eq_left hP1.le
  rw [ht_eq]
  apply le_antisymm
  · -- Achievability for `0 ≤ Pper < 1`
    by_cases hR0 : R = 0
    · -- `R = 0`: mix `C_perf` and `C_rd` with private decoder coin `Bern(Pper)` (no extra bits!)
      subst hR0
      obtain ⟨C0, hC0_dist, hC0_tv⟩ := (hWagner 0 le_rfl le_rfl).achievable
      obtain ⟨C1, hC1_dist⟩ := (hRD 0 le_rfl le_rfl).achievable
      have hK0_eq : ∀ n : ℕ, floorPow2 (n + 1) 0 = 1 := fun n => by unfold floorPow2; norm_num
      have hM0_eq : ∀ n : ℕ, (C0 n).M = 1 := fun n => by
        have h1 := (C0 n).hM_pos; have h2 := (C0 n).hM_le; rw [hK0_eq n] at h2; omega
      have hM1_eq : ∀ n : ℕ, (C1 n).M = 1 := fun n => by
        have h1 := (C1 n).hM_pos; have h2 := (C1 n).hM_le; rw [hK0_eq n] at h2; omega
      let C : ∀ n : ℕ, DmsCode α (n + 1) 0 Rc ⊤ := fun n =>
        { M := 1
          hM_pos := Nat.one_pos
          hM_le := floorPow2_pos (n + 1) le_rfl
          enc := fun _ => pointDist ⟨0, Nat.one_pos⟩
          dec := fun mk =>
            { pmf := fun y => (1 - Pper) * ((C0 n).dec (⟨0, (C0 n).hM_pos⟩, mk.2)).pmf y +
                Pper * ((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y
              nonneg := fun y => add_nonneg
                (mul_nonneg (by linarith) (((C0 n).dec _).nonneg y))
                (mul_nonneg hP (((C1 n).dec _).nonneg y))
              sum_one := by
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum,
                  ((C0 n).dec _).sum_one, ((C1 n).dec _).sum_one]
                ring }
          hRd := fun _ h => absurd h (by simp) }
      have hC_out : ∀ n : ℕ, ∀ y : Fin (n + 1) → α,
          ((C n).outputDist P hRc).pmf y =
            (1 - Pper) * ((C0 n).outputDist P hRc).pmf y +
            Pper * ((C1 n).outputDist P le_rfl).pmf y := fun n y => by
        have hK_pos : (0 : ℝ) < (floorPow2 (n + 1) Rc : ℝ) := by exact_mod_cast floorPow2_pos (n + 1) hRc
        have hK0 : (floorPow2 (n + 1) 0 : ℝ) = 1 := by exact_mod_cast hK0_eq n
        have henc0 : ∀ x k, ((C0 n).enc (x, k)).pmf ⟨0, (C0 n).hM_pos⟩ = 1 := fun x k => by
          have hs := ((C0 n).enc (x, k)).sum_one
          rw [Finset.sum_eq_single ⟨0, (C0 n).hM_pos⟩] at hs
          · exact hs
          · intro m _ hne; exact absurd (Fin.ext (by have := hM0_eq n; omega : m.val = 0)) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        have henc1 : ∀ x k, ((C1 n).enc (x, k)).pmf ⟨0, (C1 n).hM_pos⟩ = 1 := fun x k => by
          have hs := ((C1 n).enc (x, k)).sum_one
          rw [Finset.sum_eq_single ⟨0, (C1 n).hM_pos⟩] at hs
          · exact hs
          · intro m _ hne; exact absurd (Fin.ext (by have := hM1_eq n; omega : m.val = 0)) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        unfold DmsCode.outputDist
        rw [probDist_map_pmf_t4, probDist_map_pmf_t4, probDist_map_pmf_t4]
        simp_rw [Fintype.sum_prod_type]
        dsimp only [DmsCode.jointLaw, C]
        have hdropM0 : ∀ x,
            ∑ m : Fin (C0 n).M, ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y' : Fin (n + 1) → α,
              (if y' = y then (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                ((C0 n).enc (x, k)).pmf m * ((C0 n).dec (m, k)).pmf y' else 0) =
            ∑ k : Fin (floorPow2 (n + 1) Rc),
              (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                ((C0 n).dec (⟨0, (C0 n).hM_pos⟩, k)).pmf y := fun x => by
          rw [Finset.sum_eq_single ⟨0, (C0 n).hM_pos⟩]
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single y]
            · simp [henc0 x k]
            · intro y' _ hne; exact ite_eq_right hne
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro m _ hne; exact absurd (Fin.ext (by have := hM0_eq n; omega : m.val = 0)) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        have hdropM1 : ∀ x,
            ∑ m : Fin (C1 n).M, ∑ k : Fin (floorPow2 (n + 1) 0), ∑ y' : Fin (n + 1) → α,
              (if y' = y then (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) 0 : ℝ)) *
                ((C1 n).enc (x, k)).pmf m * ((C1 n).dec (m, k)).pmf y' else 0) =
            (iidDist P (n + 1)).pmf x *
              ((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y := fun x => by
          rw [Finset.sum_eq_single ⟨0, (C1 n).hM_pos⟩]
          · rw [Finset.sum_eq_single ⟨0, floorPow2_pos (n + 1) le_rfl⟩]
            · rw [Finset.sum_eq_single y]
              · simp [henc1, hK0]
              · intro y' _ hne; exact ite_eq_right hne
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro k _ hne; exact absurd (Fin.ext (by have := hK0_eq n; have := k.isLt; omega : k.val = 0)) hne
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro m _ hne; exact absurd (Fin.ext (by have := hM1_eq n; omega : m.val = 0)) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        have hdropMC : ∀ x,
            ∑ m : Fin 1, ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y' : Fin (n + 1) → α,
              (if y' = y then (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                (pointDist (0 : Fin 1)).pmf m *
                ((1 - Pper) * ((C0 n).dec (⟨0, (C0 n).hM_pos⟩, k)).pmf y' +
                 Pper * ((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y')
              else 0) =
            (1 - Pper) * (∑ k : Fin (floorPow2 (n + 1) Rc),
              (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                ((C0 n).dec (⟨0, (C0 n).hM_pos⟩, k)).pmf y) +
            Pper * ((iidDist P (n + 1)).pmf x *
              ((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y) := fun x => by
          rw [Fin.sum_univ_one]
          have hsy : ∀ k : Fin (floorPow2 (n + 1) Rc),
              ∑ y' : Fin (n + 1) → α,
                (if y' = y then (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                  (pointDist (0 : Fin 1)).pmf 0 *
                  ((1 - Pper) * ((C0 n).dec (⟨0, (C0 n).hM_pos⟩, k)).pmf y' +
                   Pper * ((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y')
                else 0) =
              (1 - Pper) * ((iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                ((C0 n).dec (⟨0, (C0 n).hM_pos⟩, k)).pmf y) +
              Pper * ((iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                ((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y) := fun k => by
            rw [Finset.sum_eq_single y]
            · simp [pointDist]; ring
            · intro y' _ hne; exact ite_eq_right hne
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hsy, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 2
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hK_pos]
        have hsum_mc : ∑ x : Fin (n + 1) → α, ∑ m : Fin 1, ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y' : Fin (n + 1) → α,
              (if y' = y then (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                (pointDist (0 : Fin 1)).pmf m *
                ((1 - Pper) * ((C0 n).dec (⟨0, (C0 n).hM_pos⟩, k)).pmf y' +
                 Pper * ((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y')
              else 0) =
            (1 - Pper) * (∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M, ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y' : Fin (n + 1) → α,
              (if y' = y then (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                ((C0 n).enc (x, k)).pmf m * ((C0 n).dec (m, k)).pmf y' else 0)) +
            Pper * (∑ x : Fin (n + 1) → α, ∑ m : Fin (C1 n).M, ∑ k : Fin (floorPow2 (n + 1) 0), ∑ y' : Fin (n + 1) → α,
              (if y' = y then (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) 0 : ℝ)) *
                ((C1 n).enc (x, k)).pmf m * ((C1 n).dec (m, k)).pmf y' else 0)) := by
          rw [Finset.sum_congr rfl fun x _ => hdropMC x,
              Finset.sum_congr rfl fun x _ => hdropM0 x,
              Finset.sum_congr rfl fun x _ => hdropM1 x,
              Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        convert hsum_mc
      have hC_dist : ∀ n : ℕ,
          (C n).distortion P d hRc =
            (1 - Pper) * (C0 n).distortion P d hRc + Pper * (C1 n).distortion P d le_rfl := fun n => by
        have hK_pos : (0 : ℝ) < (floorPow2 (n + 1) Rc : ℝ) := by exact_mod_cast floorPow2_pos (n + 1) hRc
        have hK0 : (floorPow2 (n + 1) 0 : ℝ) = 1 := by exact_mod_cast hK0_eq n
        have henc0 : ∀ x k, ((C0 n).enc (x, k)).pmf ⟨0, (C0 n).hM_pos⟩ = 1 := fun x k => by
          have hs := ((C0 n).enc (x, k)).sum_one
          rw [Finset.sum_eq_single ⟨0, (C0 n).hM_pos⟩] at hs
          · exact hs
          · intro m _ hne; exact absurd (Fin.ext (by have := hM0_eq n; omega : m.val = 0)) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        have henc1 : ∀ x k, ((C1 n).enc (x, k)).pmf ⟨0, (C1 n).hM_pos⟩ = 1 := fun x k => by
          have hs := ((C1 n).enc (x, k)).sum_one
          rw [Finset.sum_eq_single ⟨0, (C1 n).hM_pos⟩] at hs
          · exact hs
          · intro m _ hne; exact absurd (Fin.ext (by have := hM1_eq n; omega : m.val = 0)) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        unfold DmsCode.distortion expectDist
        simp_rw [Fintype.sum_prod_type]
        dsimp only [DmsCode.jointLaw, C]
        have hdropM0 : ∀ x,
            ∑ m : Fin (C0 n).M, ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
              ((C0 n).enc (x, k)).pmf m * ((C0 n).dec (m, k)).pmf y *
              ∑ i : Fin (n + 1), d (x i) (y i) =
            ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
              ((C0 n).dec (⟨0, (C0 n).hM_pos⟩, k)).pmf y * ∑ i : Fin (n + 1), d (x i) (y i) := fun x => by
          rw [Finset.sum_eq_single ⟨0, (C0 n).hM_pos⟩]
          · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => by simp [henc0 x k]
          · intro m _ hne; exact absurd (Fin.ext (by have := hM0_eq n; omega : m.val = 0)) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        have hdropM1 : ∀ x,
            ∑ m : Fin (C1 n).M, ∑ k : Fin (floorPow2 (n + 1) 0), ∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) 0 : ℝ)) *
              ((C1 n).enc (x, k)).pmf m * ((C1 n).dec (m, k)).pmf y *
              ∑ i : Fin (n + 1), d (x i) (y i) =
            ∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x *
              ((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y *
              ∑ i : Fin (n + 1), d (x i) (y i) := fun x => by
          rw [Finset.sum_eq_single ⟨0, (C1 n).hM_pos⟩]
          · rw [Finset.sum_eq_single ⟨0, floorPow2_pos (n + 1) le_rfl⟩]
            · refine Finset.sum_congr rfl fun y _ => by simp [henc1, hK0]
            · intro k _ hne; exact absurd (Fin.ext (by have := hK0_eq n; have := k.isLt; omega : k.val = 0)) hne
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro m _ hne; exact absurd (Fin.ext (by have := hM1_eq n; omega : m.val = 0)) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        have hdropMC : ∀ x,
            ∑ m : Fin 1, ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
              (pointDist ⟨0, Nat.one_pos⟩).pmf m *
              ((1 - Pper) * ((C0 n).dec (⟨0, (C0 n).hM_pos⟩, k)).pmf y +
               Pper * ((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y) *
              ∑ i : Fin (n + 1), d (x i) (y i) =
            (1 - Pper) * (∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
              ((C0 n).dec (⟨0, (C0 n).hM_pos⟩, k)).pmf y * ∑ i : Fin (n + 1), d (x i) (y i)) +
            Pper * (∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x *
              ((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y *
              ∑ i : Fin (n + 1), d (x i) (y i)) := fun x => by
          rw [Fin.sum_univ_one]
          trans ∑ k : Fin (floorPow2 (n + 1) Rc),
              ((1 - Pper) * (∑ y : Fin (n + 1) → α,
                (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                ((C0 n).dec (⟨0, (C0 n).hM_pos⟩, k)).pmf y * ∑ i : Fin (n + 1), d (x i) (y i)) +
               Pper * (∑ y : Fin (n + 1) → α,
                (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                ((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y *
                ∑ i : Fin (n + 1), d (x i) (y i)))
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => by simp [pointDist]; ring
          · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            congr 2
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by field_simp [ne_of_gt hK_pos]
        have hsum_d :
            ∑ x : Fin (n + 1) → α, ∑ m : Fin 1, ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
              (pointDist ⟨0, Nat.one_pos⟩).pmf m *
              ((1 - Pper) * ((C0 n).dec (⟨0, (C0 n).hM_pos⟩, k)).pmf y +
               Pper * ((C1 n).dec (⟨0, (C1 n).hM_pos⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y) *
              ∑ i : Fin (n + 1), d (x i) (y i) =
            (1 - Pper) * (∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M, ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
              ((C0 n).enc (x, k)).pmf m * ((C0 n).dec (m, k)).pmf y * ∑ i : Fin (n + 1), d (x i) (y i)) +
            Pper * (∑ x : Fin (n + 1) → α, ∑ m : Fin (C1 n).M, ∑ k : Fin (floorPow2 (n + 1) 0), ∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) 0 : ℝ)) *
              ((C1 n).enc (x, k)).pmf m * ((C1 n).dec (m, k)).pmf y * ∑ i : Fin (n + 1), d (x i) (y i)) := by
          rw [Finset.sum_congr rfl fun x _ => hdropMC x,
              Finset.sum_congr rfl fun x _ => hdropM0 x,
              Finset.sum_congr rfl fun x _ => hdropM1 x,
              Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hsum_d]; ring
      have hach : DmsAchievable P d (dmsPerTV P) 0 Rc ⊤ hRc
          ((1 - Pper) * dmsDPerf P d 0 Rc + Pper * dmsDRD P d 0) Pper := by
        refine ⟨C, ?_, ?_⟩
        · refine ereal_le_coe_of_forall_pos_add fun ε hε => ?_
          have hev0 := eventually_le_of_limsup_le hε hC0_dist
          have hev1 := eventually_le_of_limsup_le hε hC1_dist
          refine limsup_le_of_eventually_le ((hev0.and hev1).mono fun n ⟨h0, h1⟩ => ?_)
          have h0' : (C0 n).distortion P d hRc ≤ dmsDPerf P d 0 Rc + ε := EReal.coe_le_coe_iff.mp h0
          have h1' : (C1 n).distortion P d le_rfl ≤ dmsDRD P d 0 + ε := EReal.coe_le_coe_iff.mp h1
          rw [hC_dist n]
          exact EReal.coe_le_coe_iff.mpr (by nlinarith)
        · refine ereal_le_coe_of_forall_pos_add fun ε hε => ?_
          have hev0 := eventually_le_of_limsup_le hε hC0_tv
          refine limsup_le_of_eventually_le (hev0.mono fun n h0 => ?_)
          have h0' : tvDistance (iidDist P (n + 1)) ((C0 n).outputDist P hRc) ≤ 0 + ε :=
            EReal.coe_le_coe_iff.mp h0
          have htv := tv_mixture_achievability (iidDist P (n + 1))
            ((C0 n).outputDist P hRc) ((C1 n).outputDist P le_rfl) hP hP1.le
          have hMeq : (C n).outputDist P hRc =
              { pmf := fun y => (1 - Pper) * ((C0 n).outputDist P hRc).pmf y +
                  Pper * ((C1 n).outputDist P le_rfl).pmf y
                nonneg := fun y => add_nonneg (mul_nonneg (by linarith) (((C0 n).outputDist P hRc).nonneg y))
                  (mul_nonneg hP (((C1 n).outputDist P le_rfl).nonneg y))
                sum_one := by
                  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum,
                    ((C0 n).outputDist P hRc).sum_one, ((C1 n).outputDist P le_rfl).sum_one]; ring } :=
            probDist_ext_t4 (hC_out n)
          unfold dmsPerTV; rw [hMeq]
          exact EReal.coe_le_coe_iff.mpr (by nlinarith)
      exact sInf_le ⟨_, rfl, hach⟩
    · -- `R > 0`: for any `η ∈ (0, 1)`, mix rate-`(1 - η) R` codes `C0` and `C1` using 1 bit!
      have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
      refine ereal_le_coe_of_forall_pos_add fun ε hε => ?_
      let η : ℝ := min (1 / 2) (ε / (dmax + 1))
      have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
      have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hη_dmax : η * dmax ≤ ε := by
        calc η * dmax ≤ (ε / (dmax + 1)) * dmax :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hdmax_nn
          _ ≤ (ε / (dmax + 1)) * (dmax + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by linarith))
          _ = ε := div_mul_cancel₀ ε (by linarith)
      let R' : ℝ := (1 - η) * R
      have hR'_nn : 0 ≤ R' := mul_nonneg (by linarith) hR
      have hR'_le : R' ≤ R := by dsimp only [R']; nlinarith
      obtain ⟨C0, hC0_dist, hC0_tv⟩ := (hWagner R' hR'_nn hR'_le).achievable
      obtain ⟨C1, hC1_dist⟩ := (hRD R' hR'_nn hR'_le).achievable
      -- For `n + 1 ≥ 1 / (η * R)`, `floorPow2 (n + 1) R' + floorPow2 (n + 1) R' ≤ floorPow2 (n + 1) R`
      obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / (η * R))
      have hM_sum_le : ∀ n ≥ N0, (C0 n).M + (C1 n).M ≤ floorPow2 (n + 1) R := fun n hn => by
        have hn_gt : 1 / (η * R) < ((n + 1 : ℕ) : ℝ) :=
          hN0.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
        have hgap : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (η * R) := by
          have := (div_lt_iff₀ (mul_pos hη_pos hR_pos)).mp hn_gt
          linarith
        have hpow : 2 * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R') ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R) := by
          rw [show (2 : ℝ) * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R') =
              (2 : ℝ) ^ ((1 : ℝ) + ((n + 1 : ℕ) : ℝ) * R') by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [R']; nlinarith)
        have hfl : 2 * floorPow2 (n + 1) R' ≤ floorPow2 (n + 1) R := by
          unfold floorPow2
          have h1 : ((2 * Nat.floor ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R')) : ℕ) : ℝ) ≤
              (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R) := by
            rw [Nat.cast_mul, Nat.cast_ofNat]
            exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)).trans hpow
          exact Nat.le_floor h1
        have := (C0 n).hM_le; have := (C1 n).hM_le; omega
      have hK0_eq : ∀ n : ℕ, floorPow2 (n + 1) 0 = 1 := fun n => by unfold floorPow2; norm_num
      let C_ge : ∀ n : ℕ, n ≥ N0 → DmsCode α (n + 1) R Rc ⊤ := fun n h =>
          { M := (C0 n).M + (C1 n).M
            hM_pos := Nat.add_pos_left (C0 n).hM_pos _
            hM_le := hM_sum_le n h
            enc := fun xk =>
              { pmf := fun m =>
                  if hm : m.val < (C0 n).M then (1 - Pper) * ((C0 n).enc xk).pmf ⟨m.val, hm⟩
                  else Pper * ((C1 n).enc (xk.1, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf
                    ⟨m.val - (C0 n).M, by omega⟩
                nonneg := fun m => by
                  split_ifs
                  · exact mul_nonneg (by linarith) (((C0 n).enc _).nonneg _)
                  · exact mul_nonneg hP (((C1 n).enc _).nonneg _)
                sum_one := by
                  rw [Fin.sum_univ_add]
                  have hs1 : ∑ i : Fin (C0 n).M,
                      (if hm : (Fin.castAdd (C1 n).M i).val < (C0 n).M then
                        (1 - Pper) * ((C0 n).enc xk).pmf ⟨(Fin.castAdd (C1 n).M i).val, hm⟩
                      else Pper * ((C1 n).enc (xk.1, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf
                        ⟨(Fin.castAdd (C1 n).M i).val - (C0 n).M, by omega⟩) = 1 - Pper := by
                    have : ∀ i : Fin (C0 n).M,
                        (if hm : (Fin.castAdd (C1 n).M i).val < (C0 n).M then
                          (1 - Pper) * ((C0 n).enc xk).pmf ⟨(Fin.castAdd (C1 n).M i).val, hm⟩
                        else Pper * ((C1 n).enc (xk.1, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf
                          ⟨(Fin.castAdd (C1 n).M i).val - (C0 n).M, by omega⟩) =
                        (1 - Pper) * ((C0 n).enc xk).pmf i := fun i => by
                      simp [Fin.castAdd, i.isLt]
                    simp_rw [this, ← Finset.mul_sum, ((C0 n).enc _).sum_one, mul_one]
                  have hs2 : ∑ j : Fin (C1 n).M,
                      (if hm : (Fin.natAdd (C0 n).M j).val < (C0 n).M then
                        (1 - Pper) * ((C0 n).enc xk).pmf ⟨(Fin.natAdd (C0 n).M j).val, hm⟩
                      else Pper * ((C1 n).enc (xk.1, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf
                        ⟨(Fin.natAdd (C0 n).M j).val - (C0 n).M, by omega⟩) = Pper := by
                    have : ∀ j : Fin (C1 n).M,
                        (if hm : (Fin.natAdd (C0 n).M j).val < (C0 n).M then
                          (1 - Pper) * ((C0 n).enc xk).pmf ⟨(Fin.natAdd (C0 n).M j).val, hm⟩
                        else Pper * ((C1 n).enc (xk.1, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf
                          ⟨(Fin.natAdd (C0 n).M j).val - (C0 n).M, by omega⟩) =
                        Pper * ((C1 n).enc (xk.1, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf j := fun j => by
                      have hnot : ¬ (Fin.natAdd (C0 n).M j).val < (C0 n).M := by
                        simp [Fin.natAdd]
                      rw [dite_eq_right hnot]; congr 2; ext; simp [Fin.natAdd]
                    simp_rw [this, ← Finset.mul_sum, ((C1 n).enc _).sum_one, mul_one]
                  rw [hs1, hs2]; ring }
            dec := fun mk =>
              if hm : mk.1.val < (C0 n).M then (C0 n).dec (⟨mk.1.val, hm⟩, mk.2)
              else (C1 n).dec (⟨mk.1.val - (C0 n).M, by omega⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)
            hRd := fun _ h => absurd h (by simp) }
      let C : ∀ n : ℕ, DmsCode α (n + 1) R Rc ⊤ := fun n =>
        if h : n ≥ N0 then C_ge n h
        else
          { M := 1
            hM_pos := Nat.one_pos
            hM_le := floorPow2_pos (n + 1) hR
            enc := fun _ => pointDist ⟨0, Nat.one_pos⟩
            dec := fun _ => iidDist P (n + 1)
            hRd := fun _ h => absurd h (by simp) }
      have hC_out_ge : ∀ n ≥ N0, ∀ y : Fin (n + 1) → α,
          ((C n).outputDist P hRc).pmf y =
            (1 - Pper) * ((C0 n).outputDist P hRc).pmf y +
            Pper * ((C1 n).outputDist P le_rfl).pmf y := fun n hn y => by
        have hK_pos : (0 : ℝ) < (floorPow2 (n + 1) Rc : ℝ) := by exact_mod_cast floorPow2_pos (n + 1) hRc
        have hK0 : (floorPow2 (n + 1) 0 : ℝ) = 1 := by exact_mod_cast hK0_eq n
        have hCn : C n = C_ge n hn := dif_pos hn
        rw [hCn]
        unfold DmsCode.outputDist
        rw [probDist_map_pmf_t4, probDist_map_pmf_t4, probDist_map_pmf_t4]
        simp_rw [Fintype.sum_prod_type]
        dsimp only [DmsCode.jointLaw, C_ge]
        have hsplit : ∀ x : Fin (n + 1) → α,
            ∑ m : Fin ((C0 n).M + (C1 n).M), ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y' : Fin (n + 1) → α,
              (if y' = y then
                (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                (if hm : m.val < (C0 n).M then (1 - Pper) * ((C0 n).enc (x, k)).pmf ⟨m.val, hm⟩
                 else Pper * ((C1 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf ⟨m.val - (C0 n).M, by omega⟩) *
                (if hm : m.val < (C0 n).M then (C0 n).dec (⟨m.val, hm⟩, k)
                 else (C1 n).dec (⟨m.val - (C0 n).M, by omega⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y'
              else 0) =
            (1 - Pper) * (∑ m : Fin (C0 n).M, ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y' : Fin (n + 1) → α,
              if y' = y then (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                ((C0 n).enc (x, k)).pmf m * ((C0 n).dec (m, k)).pmf y' else 0) +
            Pper * (∑ m : Fin (C1 n).M, ∑ k : Fin (floorPow2 (n + 1) 0), ∑ y' : Fin (n + 1) → α,
              if y' = y then (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) 0 : ℝ)) *
                ((C1 n).enc (x, k)).pmf m * ((C1 n).dec (m, k)).pmf y' else 0) := fun x => by
          rw [Fin.sum_univ_add]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y' _ => ?_
            simp only [Fin.castAdd, i.isLt, ↓reduceDIte]
            by_cases hy' : y' = y <;> simp [hy'] <;> ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hnot : ¬ (Fin.natAdd (C0 n).M j).val < (C0 n).M := by simp [Fin.natAdd]
            have hsub : (⟨(Fin.natAdd (C0 n).M j).val - (C0 n).M, by simp [Fin.natAdd]⟩ : Fin (C1 n).M) = j := by
              ext; simp [Fin.natAdd]
            have hleft : ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y' : Fin (n + 1) → α,
                (if y' = y then
                  (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                  (if hm : (Fin.natAdd (C0 n).M j).val < (C0 n).M then
                    (1 - Pper) * ((C0 n).enc (x, k)).pmf ⟨(Fin.natAdd (C0 n).M j).val, hm⟩
                  else Pper * ((C1 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf
                    ⟨(Fin.natAdd (C0 n).M j).val - (C0 n).M, by omega⟩) *
                  (if hm : (Fin.natAdd (C0 n).M j).val < (C0 n).M then
                    (C0 n).dec (⟨(Fin.natAdd (C0 n).M j).val, hm⟩, k)
                  else (C1 n).dec (⟨(Fin.natAdd (C0 n).M j).val - (C0 n).M, by omega⟩,
                    ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y'
                else 0) =
                Pper * ((iidDist P (n + 1)).pmf x *
                  ((C1 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf j *
                  ((C1 n).dec (j, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y) := by
              have hsy : ∀ k : Fin (floorPow2 (n + 1) Rc),
                  ∑ y' : Fin (n + 1) → α,
                    (if y' = y then
                      (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                      (if hm : (Fin.natAdd (C0 n).M j).val < (C0 n).M then
                        (1 - Pper) * ((C0 n).enc (x, k)).pmf ⟨(Fin.natAdd (C0 n).M j).val, hm⟩
                      else Pper * ((C1 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf
                        ⟨(Fin.natAdd (C0 n).M j).val - (C0 n).M, by omega⟩) *
                      (if hm : (Fin.natAdd (C0 n).M j).val < (C0 n).M then
                        (C0 n).dec (⟨(Fin.natAdd (C0 n).M j).val, hm⟩, k)
                      else (C1 n).dec (⟨(Fin.natAdd (C0 n).M j).val - (C0 n).M, by omega⟩,
                        ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y'
                    else 0) =
                  (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                    (Pper * ((iidDist P (n + 1)).pmf x *
                      ((C1 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf j *
                      ((C1 n).dec (j, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y)) := fun k => by
                rw [Finset.sum_eq_single y]
                · simp only [↓reduceIte, dite_eq_right hnot, hsub]; ring
                · intro y' _ hne; exact ite_eq_right hne
                · intro h; exact absurd (Finset.mem_univ _) h
              simp_rw [hsy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [ne_of_gt hK_pos]
            rw [hleft]
            symm
            rw [Finset.sum_eq_single ⟨0, floorPow2_pos (n + 1) le_rfl⟩]
            · rw [Finset.sum_eq_single y]
              · simp [hK0]
              · intro y' _ hne; exact ite_eq_right hne
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro k _ hne; exact absurd (Fin.ext (by have := hK0_eq n; have := k.isLt; omega : k.val = 0)) hne
            · intro h; exact absurd (Finset.mem_univ _) h
        have hgoal := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun x _ => hsplit x
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hgoal
        simpa using hgoal
      have hC_dist_ge : ∀ n ≥ N0,
          (C n).distortion P d hRc =
            (1 - Pper) * (C0 n).distortion P d hRc + Pper * (C1 n).distortion P d le_rfl := fun n hn => by
        have hK_pos : (0 : ℝ) < (floorPow2 (n + 1) Rc : ℝ) := by exact_mod_cast floorPow2_pos (n + 1) hRc
        have hK0 : (floorPow2 (n + 1) 0 : ℝ) = 1 := by exact_mod_cast hK0_eq n
        have hCn : C n = C_ge n hn := dif_pos hn
        rw [hCn]
        unfold DmsCode.distortion expectDist
        simp_rw [Fintype.sum_prod_type]
        dsimp only [DmsCode.jointLaw, C_ge]
        have hsplit : ∀ x : Fin (n + 1) → α,
            ∑ m : Fin ((C0 n).M + (C1 n).M), ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
              (if hm : m.val < (C0 n).M then (1 - Pper) * ((C0 n).enc (x, k)).pmf ⟨m.val, hm⟩
               else Pper * ((C1 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf ⟨m.val - (C0 n).M, by omega⟩) *
              (if hm : m.val < (C0 n).M then (C0 n).dec (⟨m.val, hm⟩, k)
               else (C1 n).dec (⟨m.val - (C0 n).M, by omega⟩, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y *
              ∑ i : Fin (n + 1), d (x i) (y i) =
            (1 - Pper) * (∑ m : Fin (C0 n).M, ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
              ((C0 n).enc (x, k)).pmf m * ((C0 n).dec (m, k)).pmf y * ∑ i : Fin (n + 1), d (x i) (y i)) +
            Pper * (∑ m : Fin (C1 n).M, ∑ k : Fin (floorPow2 (n + 1) 0), ∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) 0 : ℝ)) *
              ((C1 n).enc (x, k)).pmf m * ((C1 n).dec (m, k)).pmf y * ∑ i : Fin (n + 1), d (x i) (y i)) := fun x => by
          rw [Fin.sum_univ_add]
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
            have hlt : (Fin.castAdd (C1 n).M i).val < (C0 n).M := i.isLt
            simp only [dite_eq_left hlt, show (⟨(Fin.castAdd (C1 n).M i).val, hlt⟩ : Fin (C0 n).M) = i from rfl]; ring
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            have hnot : ¬ (Fin.natAdd (C0 n).M j).val < (C0 n).M := by simp [Fin.natAdd]
            have hsub : (⟨(Fin.natAdd (C0 n).M j).val - (C0 n).M, by simp [Fin.natAdd]⟩ : Fin (C1 n).M) = j := by
              ext; simp [Fin.natAdd]
            have hleft : ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y : Fin (n + 1) → α,
                (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                (if hm : (Fin.natAdd (C0 n).M j).val < (C0 n).M then
                  (1 - Pper) * ((C0 n).enc (x, k)).pmf ⟨(Fin.natAdd (C0 n).M j).val, hm⟩
                else Pper * ((C1 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf
                  ⟨(Fin.natAdd (C0 n).M j).val - (C0 n).M, by omega⟩) *
                (if hm : (Fin.natAdd (C0 n).M j).val < (C0 n).M then
                  (C0 n).dec (⟨(Fin.natAdd (C0 n).M j).val, hm⟩, k)
                else (C1 n).dec (⟨(Fin.natAdd (C0 n).M j).val - (C0 n).M, by omega⟩,
                  ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y *
                ∑ i : Fin (n + 1), d (x i) (y i) =
                Pper * (∑ y : Fin (n + 1) → α,
                  (iidDist P (n + 1)).pmf x *
                  ((C1 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf j *
                  ((C1 n).dec (j, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y *
                  ∑ i : Fin (n + 1), d (x i) (y i)) := by
              have hsy : ∀ k : Fin (floorPow2 (n + 1) Rc),
                  ∑ y : Fin (n + 1) → α,
                    (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                    (if hm : (Fin.natAdd (C0 n).M j).val < (C0 n).M then
                      (1 - Pper) * ((C0 n).enc (x, k)).pmf ⟨(Fin.natAdd (C0 n).M j).val, hm⟩
                    else Pper * ((C1 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf
                      ⟨(Fin.natAdd (C0 n).M j).val - (C0 n).M, by omega⟩) *
                    (if hm : (Fin.natAdd (C0 n).M j).val < (C0 n).M then
                      (C0 n).dec (⟨(Fin.natAdd (C0 n).M j).val, hm⟩, k)
                    else (C1 n).dec (⟨(Fin.natAdd (C0 n).M j).val - (C0 n).M, by omega⟩,
                      ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y *
                    ∑ i : Fin (n + 1), d (x i) (y i) =
                  (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                    (Pper * (∑ y : Fin (n + 1) → α,
                      (iidDist P (n + 1)).pmf x *
                      ((C1 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf j *
                      ((C1 n).dec (j, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y *
                      ∑ i : Fin (n + 1), d (x i) (y i))) := fun k => by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => by simp only [dite_eq_right hnot, hsub]; ring
              simp_rw [hsy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [ne_of_gt hK_pos]
            rw [hleft]
            symm; congr 1
            rw [Finset.sum_eq_single ⟨0, floorPow2_pos (n + 1) le_rfl⟩]
            · refine Finset.sum_congr rfl fun y _ => by rw [hK0]; ring
            · intro k _ hne; exact absurd (Fin.ext (by have := hK0_eq n; have := k.isLt; omega : k.val = 0)) hne
            · intro h; exact absurd (Finset.mem_univ _) h
        have hgoal := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun x _ => hsplit x
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hgoal
        rw [hgoal]; ring
      have hD'_le : (1 - Pper) * dmsDPerf P d R' Rc + Pper * dmsDRD P d R' ≤
          (1 - Pper) * dmsDPerf P d R Rc + Pper * dmsDRD P d R + ε := by
        have h1 := dmsDPerf_scale_rate_le P d hR hRc hη_pos.le hη_lt1.le hd_nn hd_le hCara
        have h2 := dmsDRD_scale_rate_le P d hR hη_pos.le hη_lt1.le hd_nn hd_le
        dsimp only [R']
        nlinarith
      have hach : DmsAchievable P d (dmsPerTV P) R Rc ⊤ hRc
          ((1 - Pper) * dmsDPerf P d R Rc + Pper * dmsDRD P d R + ε) Pper := by
        refine ⟨C, ?_, ?_⟩
        · refine ereal_le_coe_of_forall_pos_add fun δ hδ => ?_
          have hev0 := eventually_le_of_limsup_le hδ hC0_dist
          have hev1 := eventually_le_of_limsup_le hδ hC1_dist
          have hevN : ∀ᶠ n in atTop, n ≥ N0 := eventually_ge_atTop N0
          refine limsup_le_of_eventually_le ((hevN.and (hev0.and hev1)).mono fun n ⟨hn, h0, h1⟩ => ?_)
          have h0' : (C0 n).distortion P d hRc ≤ dmsDPerf P d R' Rc + δ := EReal.coe_le_coe_iff.mp h0
          have h1' : (C1 n).distortion P d le_rfl ≤ dmsDRD P d R' + δ := EReal.coe_le_coe_iff.mp h1
          rw [hC_dist_ge n hn]
          exact EReal.coe_le_coe_iff.mpr (by nlinarith)
        · refine ereal_le_coe_of_forall_pos_add fun δ hδ => ?_
          have hev0 := eventually_le_of_limsup_le hδ hC0_tv
          have hevN : ∀ᶠ n in atTop, n ≥ N0 := eventually_ge_atTop N0
          refine limsup_le_of_eventually_le ((hevN.and hev0).mono fun n ⟨hn, h0⟩ => ?_)
          have h0' : tvDistance (iidDist P (n + 1)) ((C0 n).outputDist P hRc) ≤ 0 + δ :=
            EReal.coe_le_coe_iff.mp h0
          have htv := tv_mixture_achievability (iidDist P (n + 1))
            ((C0 n).outputDist P hRc) ((C1 n).outputDist P le_rfl) hP hP1.le
          have hMeq : (C n).outputDist P hRc =
              { pmf := fun y => (1 - Pper) * ((C0 n).outputDist P hRc).pmf y +
                  Pper * ((C1 n).outputDist P le_rfl).pmf y
                nonneg := fun y => add_nonneg (mul_nonneg (by linarith) (((C0 n).outputDist P hRc).nonneg y))
                  (mul_nonneg hP (((C1 n).outputDist P le_rfl).nonneg y))
                sum_one := by
                  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum,
                    ((C0 n).outputDist P hRc).sum_one, ((C1 n).outputDist P le_rfl).sum_one]; ring } :=
            probDist_ext_t4 (hC_out_ge n hn)
          unfold dmsPerTV; rw [hMeq]
          exact EReal.coe_le_coe_iff.mpr (by nlinarith)
      exact sInf_le ⟨_, rfl, hach⟩
  · -- Converse for `0 ≤ Pper < 1` via overlap kernel + Bolzano–Weierstrass + Carathéodory + compactness
    refine le_sInf ?_
    rintro x ⟨D, rfl, ⟨C, hD_ls, hP_ls⟩⟩
    refine EReal.coe_le_coe_iff.mpr ?_
    -- Extract a subsequence along which `τ_n := TV(P^{⊗(n+1)}, P_{Y^{n+1}}) → τ ∈ [0, Pper]`
    let τ : ℕ → ℝ := fun n => tvDistance (iidDist P (n + 1)) ((C n).outputDist P hRc)
    have hτ_mem : ∀ n : ℕ, τ n ∈ Set.Icc (0 : ℝ) 1 := fun n => by
      constructor
      · unfold τ tvDistance; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      · unfold τ tvDistance
        have h1 : ∑ y, |(iidDist P (n + 1)).pmf y - ((C n).outputDist P hRc).pmf y| ≤
            ∑ y, ((iidDist P (n + 1)).pmf y + ((C n).outputDist P hRc).pmf y) :=
          Finset.sum_le_sum fun y _ => by
            calc |(iidDist P (n + 1)).pmf y - ((C n).outputDist P hRc).pmf y|
                ≤ |(iidDist P (n + 1)).pmf y| + |((C n).outputDist P hRc).pmf y| := abs_sub _ _
              _ = (iidDist P (n + 1)).pmf y + ((C n).outputDist P hRc).pmf y := by
                  rw [abs_of_nonneg ((iidDist P (n + 1)).nonneg y),
                      abs_of_nonneg (((C n).outputDist P hRc).nonneg y)]
        rw [Finset.sum_add_distrib, (iidDist P (n + 1)).sum_one, ((C n).outputDist P hRc).sum_one] at h1
        linarith
    obtain ⟨τ_lim, hτ_lim_mem, φ, hφ_mono, hτ_tend⟩ :=
      isCompact_Icc.tendsto_subseq hτ_mem
    have hτ_le_P : τ_lim ≤ Pper := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hev := eventually_le_of_limsup_le hε hP_ls
      have hev_φ : ∀ᶠ k in atTop, τ (φ k) ≤ Pper + ε :=
        (hφ_mono.tendsto_atTop.eventually hev).mono fun k hk => EReal.coe_le_coe_iff.mp hk
      exact le_of_tendsto hτ_tend hev_φ
    have hτ_lt1 : τ_lim < 1 := lt_of_le_of_lt hτ_le_P hP1
    -- Eventually `τ (φ k) < (1 + τ_lim) / 2 < 1`
    have hτ_ev_lt : ∀ᶠ k in atTop, τ (φ k) < (1 + τ_lim) / 2 :=
      hτ_tend.eventually (gt_mem_nhds (by linarith))
    obtain ⟨K0, hK0⟩ := eventually_atTop.mp hτ_ev_lt
    -- For every `k ≥ K0`, apply `overlap_kernel_rate_branch` to `C (φ k)`
    -- Build single-letter `Jc0 k` on `α × Fin (2m + 1) × α` for branch `E = false`
    have hbranch0 : ∀ k ≥ K0,
        ∃ Jc0 : ProbDist (α × Fin (2 * Fintype.card α + 1) × α),
          IsMarkovChain Jc0 ∧
          klDivergence (Jc0.map (fun t => t.1)) P ≤
            log2 (1 / (1 - τ (φ k))) / ((φ k + 1 : ℕ) : ℝ) ∧
          klDivergence (Jc0.map (fun t => t.2.2)) P ≤
            log2 (1 / (1 - τ (φ k))) / ((φ k + 1 : ℕ) : ℝ) ∧
          AbsCont (Jc0.map (fun t => t.1)) P ∧
          AbsCont (Jc0.map (fun t => t.2.2)) P ∧
          mutualInfo (Jc0.map (fun t => (t.1, t.2.1))) ≤
            R + (1 / (1 - τ (φ k)) + log2 (1 / (1 - τ (φ k)))) / ((φ k + 1 : ℕ) : ℝ) ∧
          mutualInfo (Jc0.map (fun t => (t.2.2, t.2.1))) ≤
            R + Rc + log2 (1 / (1 - τ (φ k))) / ((φ k + 1 : ℕ) : ℝ) ∧
          (1 - τ (φ k)) * expectDist Jc0 (fun t => d t.1 t.2.2) ≤ (C (φ k)).distortion P d hRc ∧
          (0 < τ (φ k) →
            ∃ QXY1 : ProbDist (α × α),
              klDivergence QXY1.fst P ≤ log2 (1 / τ (φ k)) / ((φ k + 1 : ℕ) : ℝ) ∧
              AbsCont QXY1.fst P ∧
              mutualInfo QXY1 ≤ R + (1 / τ (φ k) + log2 (1 / τ (φ k))) / ((φ k + 1 : ℕ) : ℝ) ∧
              (1 - τ (φ k)) * expectDist Jc0 (fun t => d t.1 t.2.2) +
                τ (φ k) * expectDist QXY1 (fun p => d p.1 p.2) = (C (φ k)).distortion P d hRc) := by
      intro k hk
      have hτk_lt1 : τ (φ k) < 1 := (hK0 k hk).trans (by linarith)
      have h1mτ_pos : 0 < 1 - τ (φ k) := by linarith
      have hn_pos : (0 : ℝ) < ((φ k + 1 : ℕ) : ℝ) := by positivity
      haveI : Nonempty (Fin (φ k + 1)) := ⟨⟨0, Nat.succ_pos (φ k)⟩⟩
      obtain ⟨Q0, hQ0_pmf, hQ0_mc, hQ0_klx, hQ0_kly, hQ0_IX, hQ0_IY, hQ1_ex⟩ :=
        overlap_kernel_rate_branch (C (φ k)) P hR hRc hτk_lt1
      -- Helper: `AbsCont` for `Q0.map X` and `Q0.map Y` w.r.t. `iidDist P (φ k + 1)`
      have hac_Q0_X : AbsCont (Q0.map (fun t => t.1)) (iidDist P (φ k + 1)) := fun x hPx0 => by
        have hle : (Q0.map (fun t => t.1)).pmf x ≤ (1 / (1 - τ (φ k))) * (iidDist P (φ k + 1)).pmf x := by
          rw [probDist_map_pmf_t4, ← (C (φ k)).marginal_X P hRc, probDist_map_pmf_t4, Finset.mul_sum]
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs
          · rw [hQ0_pmf t]; dsimp only [attachOverlap]
            have hm := overlapProb_mem_Icc (iidDist P (φ k + 1)) ((C (φ k)).outputDist P hRc) t.2.2
            calc ((C (φ k)).jointLaw P hRc).pmf t * overlapProb (iidDist P (φ k + 1)) ((C (φ k)).outputDist P hRc) t.2.2 / (1 - τ (φ k))
                ≤ ((C (φ k)).jointLaw P hRc).pmf t * 1 / (1 - τ (φ k)) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm.2 (((C (φ k)).jointLaw P hRc).nonneg t)) h1mτ_pos.le
              _ = 1 / (1 - τ (φ k)) * ((C (φ k)).jointLaw P hRc).pmf t := by ring
          · rw [mul_zero]
        rw [hPx0, mul_zero] at hle
        exact le_antisymm hle ((Q0.map _).nonneg x)
      have hac_Q0_Y : AbsCont (Q0.map (fun t => t.2.2)) (iidDist P (φ k + 1)) := fun y hPy0 => by
        have hle : (Q0.map (fun t => t.2.2)).pmf y ≤ (1 / (1 - τ (φ k))) * (iidDist P (φ k + 1)).pmf y := by
          have h1 : (Q0.map (fun t => t.2.2)).pmf y =
              ((C (φ k)).outputDist P hRc).pmf y *
                overlapProb (iidDist P (φ k + 1)) ((C (φ k)).outputDist P hRc) y / (1 - τ (φ k)) := by
            rw [probDist_map_pmf_t4]
            trans (∑ t, if t.2.2 = y then ((C (φ k)).jointLaw P hRc).pmf t else 0) *
                overlapProb (iidDist P (φ k + 1)) ((C (φ k)).outputDist P hRc) y / (1 - τ (φ k))
            · rw [Finset.sum_mul, Finset.sum_div]
              refine Finset.sum_congr rfl fun t _ => by
                by_cases h : t.2.2 = y
                · simp only [h, ↓reduceIte]; rw [hQ0_pmf t]; dsimp only [τ, attachOverlap, DmsCode.outputDist]
                  simp only [Bool.false_eq_true, ↓reduceIte]; rw [h]
                · simp [h]
            · congr 2
              change ∑ a, (if a.2.2 = y then ((C (φ k)).jointLaw P hRc).pmf a else 0) =
                (ProbDist.map (fun t => t.2.2) ((C (φ k)).jointLaw P hRc)).pmf y
              rw [probDist_map_pmf_t4]
              exact Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl
          rw [h1, overlapProb_mul_pmf]
          calc min ((iidDist P (φ k + 1)).pmf y) (((C (φ k)).outputDist P hRc).pmf y) / (1 - τ (φ k))
              ≤ (iidDist P (φ k + 1)).pmf y / (1 - τ (φ k)) := div_le_div_of_nonneg_right (min_le_left _ _) h1mτ_pos.le
            _ = 1 / (1 - τ (φ k)) * (iidDist P (φ k + 1)).pmf y := by ring
        rw [hPy0, mul_zero] at hle
        exact le_antisymm hle ((Q0.map _).nonneg y)
      -- Time-share `Q0` via `Jt0` using `timeShare_markov_t4`
      let Jt0 := (Q0.prod (ProbDist.uniform (α := Fin (φ k + 1)))).map
        (fun p => (p.1.1 p.2, (p.1.2.1, p.2), p.1.2.2 p.2))
      let QX0 := Q0.map (fun t => (t.1, t.2.1))
      let QY0 := Q0.map (fun t => (t.2.2, t.2.1))
      obtain ⟨hJt0_mc, hJt0X_eq, hJt0Y_eq⟩ := timeShare_markov_t4 Q0 hQ0_mc
      have hQX0_fst : QX0.fst = Q0.map (fun t => t.1) := by rw [probDist_fst_eq_map_t4]; unfold QX0; rw [map_comp_eq]; rfl
      have hQY0_fst : QY0.fst = Q0.map (fun t => t.2.2) := by rw [probDist_fst_eq_map_t4]; unfold QY0; rw [map_comp_eq]; rfl
      have hslX := single_letter_kl_discrete (Nat.succ_pos (φ k)) QX0 P (hQX0_fst ▸ hac_Q0_X)
      have hslY := single_letter_kl_discrete (Nat.succ_pos (φ k)) QY0 P (hQY0_fst ▸ hac_Q0_Y)
      have hJt0_X_fst : Jt0.map (fun s => s.1) = (timeShareDist (Nat.succ_pos (φ k)) QX0).fst := by
        rw [← hJt0X_eq, probDist_fst_eq_map_t4]; unfold Jt0; rw [map_comp_eq, map_comp_eq, map_comp_eq]; rfl
      have hJt0_Y_fst : Jt0.map (fun s => s.2.2) = (timeShareDist (Nat.succ_pos (φ k)) QY0).fst := by
        rw [← hJt0Y_eq, probDist_fst_eq_map_t4]; unfold Jt0; rw [map_comp_eq, map_comp_eq, map_comp_eq]; rfl
      have hac_ts_X : AbsCont (timeShareDist (Nat.succ_pos (φ k)) QX0).fst P := fun a hPa => by
        unfold timeShareDist ProbDist.fst ProbDist.map
        refine Finset.sum_eq_zero fun ⟨l, t⟩ _ => Finset.sum_eq_zero fun ⟨⟨x, l'⟩, t'⟩ _ => ?_
        split_ifs with h
        · simp only [Prod.mk.injEq] at h
          have h0 : (iidDist P (φ k + 1)).pmf x = 0 := Finset.prod_eq_zero (Finset.mem_univ t') (h.1.symm ▸ hPa)
          have hqx0 : QX0.pmf (x, l') = 0 := le_antisymm
            ((Finset.single_le_sum (fun m _ => QX0.nonneg (x, m)) (Finset.mem_univ l')).trans
              (show QX0.fst.pmf x ≤ 0 by rw [hQX0_fst, hac_Q0_X x h0]))
            (QX0.nonneg (x, l'))
          simp [ProbDist.prod, hqx0]
        · rfl
      have hac_ts_Y : AbsCont (timeShareDist (Nat.succ_pos (φ k)) QY0).fst P := fun a hPa => by
        unfold timeShareDist ProbDist.fst ProbDist.map
        refine Finset.sum_eq_zero fun ⟨l, t⟩ _ => Finset.sum_eq_zero fun ⟨⟨y, l'⟩, t'⟩ _ => ?_
        split_ifs with h
        · simp only [Prod.mk.injEq] at h
          have h0 : (iidDist P (φ k + 1)).pmf y = 0 := Finset.prod_eq_zero (Finset.mem_univ t') (h.1.symm ▸ hPa)
          have hqy0 : QY0.pmf (y, l') = 0 := le_antisymm
            ((Finset.single_le_sum (fun m _ => QY0.nonneg (y, m)) (Finset.mem_univ l')).trans
              (show QY0.fst.pmf y ≤ 0 by rw [hQY0_fst, hac_Q0_Y y h0]))
            (QY0.nonneg (y, l'))
          simp [ProbDist.prod, hqy0]
        · rfl
      -- Apply Carathéodory to `Jt0`
      obtain ⟨Jc0, hJc0_mc, hJc0_X, hJc0_Y, hJc0_IX, hJc0_IY, hJc0_d⟩ := hCara.reduce Jt0 hJt0_mc
      have hJc0_klX : klDivergence (Jc0.map (fun t => t.1)) P ≤ log2 (1 / (1 - τ (φ k))) / ((φ k + 1 : ℕ) : ℝ) := by
        rw [hJc0_X, hJt0_X_fst]
        calc klDivergence (timeShareDist (Nat.succ_pos (φ k)) QX0).fst P
            ≤ (1 / ((φ k + 1 : ℕ) : ℝ)) * klDivergence QX0.fst (iidDist P (φ k + 1)) := hslX.2
          _ ≤ (1 / ((φ k + 1 : ℕ) : ℝ)) * log2 (1 / (1 - τ (φ k))) := by
              rw [hQX0_fst]; exact mul_le_mul_of_nonneg_left hQ0_klx (by positivity)
          _ = log2 (1 / (1 - τ (φ k))) / ((φ k + 1 : ℕ) : ℝ) := by ring
      have hJc0_klY : klDivergence (Jc0.map (fun t => t.2.2)) P ≤ log2 (1 / (1 - τ (φ k))) / ((φ k + 1 : ℕ) : ℝ) := by
        rw [hJc0_Y, hJt0_Y_fst]
        calc klDivergence (timeShareDist (Nat.succ_pos (φ k)) QY0).fst P
            ≤ (1 / ((φ k + 1 : ℕ) : ℝ)) * klDivergence QY0.fst (iidDist P (φ k + 1)) := hslY.2
          _ ≤ (1 / ((φ k + 1 : ℕ) : ℝ)) * log2 (1 / (1 - τ (φ k))) := by
              rw [hQY0_fst]; exact mul_le_mul_of_nonneg_left hQ0_kly (by positivity)
          _ = log2 (1 / (1 - τ (φ k))) / ((φ k + 1 : ℕ) : ℝ) := by ring
      have hJc0_IX_le : mutualInfo (Jc0.map (fun t => (t.1, t.2.1))) ≤
          R + (1 / (1 - τ (φ k)) + log2 (1 / (1 - τ (φ k)))) / ((φ k + 1 : ℕ) : ℝ) := by
        rw [hJc0_IX, hJt0X_eq]
        have hkl_nn : 0 ≤ klDivergence (timeShareDist (Nat.succ_pos (φ k)) QX0).fst P :=
          klDivergence_nonneg _ _ hac_ts_X
        have h1 := hslX.1
        rw [hQX0_fst] at h1
        calc mutualInfo (timeShareDist (Nat.succ_pos (φ k)) QX0)
            ≤ (1 / ((φ k + 1 : ℕ) : ℝ)) * mutualInfo QX0 +
                (1 / ((φ k + 1 : ℕ) : ℝ)) * klDivergence (Q0.map (fun t => t.1)) (iidDist P (φ k + 1)) := by linarith
          _ ≤ (1 / ((φ k + 1 : ℕ) : ℝ)) * (((φ k + 1 : ℕ) : ℝ) * R + 1 / (1 - τ (φ k))) +
                (1 / ((φ k + 1 : ℕ) : ℝ)) * log2 (1 / (1 - τ (φ k))) :=
              add_le_add (mul_le_mul_of_nonneg_left hQ0_IX (by positivity))
                (mul_le_mul_of_nonneg_left hQ0_klx (by positivity))
          _ = R + (1 / (1 - τ (φ k)) + log2 (1 / (1 - τ (φ k)))) / ((φ k + 1 : ℕ) : ℝ) := by
              field_simp [ne_of_gt hn_pos, ne_of_gt h1mτ_pos]; ring
      have hJc0_IY_le : mutualInfo (Jc0.map (fun t => (t.2.2, t.2.1))) ≤
          R + Rc + log2 (1 / (1 - τ (φ k))) / ((φ k + 1 : ℕ) : ℝ) := by
        rw [hJc0_IY, hJt0Y_eq]
        have hkl_nn : 0 ≤ klDivergence (timeShareDist (Nat.succ_pos (φ k)) QY0).fst P :=
          klDivergence_nonneg _ _ hac_ts_Y
        have h1 := hslY.1
        rw [hQY0_fst] at h1
        calc mutualInfo (timeShareDist (Nat.succ_pos (φ k)) QY0)
            ≤ (1 / ((φ k + 1 : ℕ) : ℝ)) * mutualInfo QY0 +
                (1 / ((φ k + 1 : ℕ) : ℝ)) * klDivergence (Q0.map (fun t => t.2.2)) (iidDist P (φ k + 1)) := by linarith
          _ ≤ (1 / ((φ k + 1 : ℕ) : ℝ)) * (((φ k + 1 : ℕ) : ℝ) * (R + Rc)) +
                (1 / ((φ k + 1 : ℕ) : ℝ)) * log2 (1 / (1 - τ (φ k))) :=
              add_le_add (mul_le_mul_of_nonneg_left hQ0_IY (by positivity))
                (mul_le_mul_of_nonneg_left hQ0_kly (by positivity))
          _ = R + Rc + log2 (1 / (1 - τ (φ k))) / ((φ k + 1 : ℕ) : ℝ) := by
              field_simp [ne_of_gt hn_pos]
      -- Distortion identity for `Jt0`
      have hJt0_dist : expectDist Jc0 (fun t => d t.1 t.2.2) =
          (1 / ((φ k + 1 : ℕ) : ℝ)) * expectDist Q0 (fun t => ∑ i : Fin (φ k + 1), d (t.1 i) (t.2.2 i)) := by
        rw [hJc0_d]; unfold expectDist Jt0
        simp_rw [probDist_map_pmf_t4, Finset.sum_mul]
        rw [Finset.sum_comm]
        trans ∑ p, (Q0.prod (ProbDist.uniform (α := Fin (φ k + 1)))).pmf p * d (p.1.1 p.2) (p.1.2.2 p.2)
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single (p.1.1 p.2, (p.1.2.1, p.2), p.1.2.2 p.2)]
          · simp
          · intro s _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [ProbDist.prod, ProbDist.uniform, Fintype.card_fin]
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      have hD_ge_0 : (1 - τ (φ k)) * expectDist Jc0 (fun t => d t.1 t.2.2) ≤ (C (φ k)).distortion P d hRc := by
        rw [hJt0_dist]; unfold DmsCode.distortion expectDist
        rw [← mul_assoc, mul_comm (1 - τ (φ k)), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ => ?_
        rw [hQ0_pmf t]; dsimp only [attachOverlap]
        have hm := overlapProb_mem_Icc (iidDist P (φ k + 1)) ((C (φ k)).outputDist P hRc) t.2.2
        have hdn : 0 ≤ ∑ i : Fin (φ k + 1), d (t.1 i) (t.2.2 i) := Finset.sum_nonneg fun i _ => hd_nn _ _
        have h1 : (1 - τ (φ k)) * ((((C (φ k)).jointLaw P hRc).pmf t *
            overlapProb (iidDist P (φ k + 1)) ((C (φ k)).outputDist P hRc) t.2.2 / (1 - τ (φ k))) *
            ∑ i : Fin (φ k + 1), d (t.1 i) (t.2.2 i)) =
            ((C (φ k)).jointLaw P hRc).pmf t *
            overlapProb (iidDist P (φ k + 1)) ((C (φ k)).outputDist P hRc) t.2.2 *
            ∑ i : Fin (φ k + 1), d (t.1 i) (t.2.2 i) := by field_simp [ne_of_gt h1mτ_pos]
        dsimp only [τ, attachOverlap, DmsCode.outputDist] at h1 ⊢
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h1]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (((C (φ k)).jointLaw P hRc).nonneg t) hm.2) hdn
      refine ⟨Jc0, hJc0_mc, hJc0_klX, hJc0_klY, hJc0_X ▸ hJt0_X_fst ▸ hac_ts_X,
        hJc0_Y ▸ hJt0_Y_fst ▸ hac_ts_Y, hJc0_IX_le, hJc0_IY_le, hD_ge_0, fun hτk_pos => ?_⟩
      -- Branch `E = true` when `τ (φ k) > 0`
      obtain ⟨Q1, hQ1_pmf, hQ1_mc, hQ1_klx, hQ1_IX⟩ := hQ1_ex hτk_pos
      have hac_Q1_X : AbsCont (Q1.map (fun t => t.1)) (iidDist P (φ k + 1)) := fun x hPx0 => by
        have hle : (Q1.map (fun t => t.1)).pmf x ≤ (1 / τ (φ k)) * (iidDist P (φ k + 1)).pmf x := by
          rw [probDist_map_pmf_t4, ← (C (φ k)).marginal_X P hRc, probDist_map_pmf_t4, Finset.mul_sum]
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs
          · rw [hQ1_pmf t]; dsimp only [attachOverlap]
            have hm := overlapProb_mem_Icc (iidDist P (φ k + 1)) ((C (φ k)).outputDist P hRc) t.2.2
            calc ((C (φ k)).jointLaw P hRc).pmf t * (1 - overlapProb (iidDist P (φ k + 1)) ((C (φ k)).outputDist P hRc) t.2.2) / τ (φ k)
                ≤ ((C (φ k)).jointLaw P hRc).pmf t * 1 / τ (φ k) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hm.1]) (((C (φ k)).jointLaw P hRc).nonneg t)) hτk_pos.le
              _ = 1 / τ (φ k) * ((C (φ k)).jointLaw P hRc).pmf t := by ring
          · rw [mul_zero]
        rw [hPx0, mul_zero] at hle
        exact le_antisymm hle ((Q1.map _).nonneg x)
      let Jt1 := (Q1.prod (ProbDist.uniform (α := Fin (φ k + 1)))).map
        (fun p => (p.1.1 p.2, (p.1.2.1, p.2), p.1.2.2 p.2))
      let QXY1 := Jt1.map (fun s => (s.1, s.2.2))
      let QX1 := Q1.map (fun t => (t.1, t.2.1))
      obtain ⟨hJt1_mc, hJt1X_eq, _⟩ := timeShare_markov_t4 Q1 hQ1_mc
      have hQX1_fst : QX1.fst = Q1.map (fun t => t.1) := by rw [probDist_fst_eq_map_t4]; unfold QX1; rw [map_comp_eq]; rfl
      have hslX1 := single_letter_kl_discrete (Nat.succ_pos (φ k)) QX1 P (hQX1_fst ▸ hac_Q1_X)
      have hQXY1_fst : QXY1.fst = (timeShareDist (Nat.succ_pos (φ k)) QX1).fst := by
        rw [← hJt1X_eq, probDist_fst_eq_map_t4, probDist_fst_eq_map_t4]
        unfold QXY1 Jt1; rw [map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq]; rfl
      have hac_ts1 : AbsCont (timeShareDist (Nat.succ_pos (φ k)) QX1).fst P := fun a hPa => by
        unfold timeShareDist ProbDist.fst ProbDist.map
        refine Finset.sum_eq_zero fun ⟨l, t⟩ _ => Finset.sum_eq_zero fun ⟨⟨x, l'⟩, t'⟩ _ => ?_
        split_ifs with h
        · simp only [Prod.mk.injEq] at h
          have h0 : (iidDist P (φ k + 1)).pmf x = 0 := Finset.prod_eq_zero (Finset.mem_univ t') (h.1.symm ▸ hPa)
          have hqx0 : QX1.pmf (x, l') = 0 := le_antisymm
            ((Finset.single_le_sum (fun m _ => QX1.nonneg (x, m)) (Finset.mem_univ l')).trans
              (show QX1.fst.pmf x ≤ 0 by rw [hQX1_fst, hac_Q1_X x h0]))
            (QX1.nonneg (x, l'))
          simp [ProbDist.prod, hqx0]
        · rfl
      -- `I(QXY1) ≤ I(X_T; (L, T))` by data processing since `X^n - L - Y^n` under `Q1`
      have hQXY1_mi : mutualInfo QXY1 ≤ R + (1 / τ (φ k) + log2 (1 / τ (φ k))) / ((φ k + 1 : ℕ) : ℝ) := by
        have hdp : mutualInfo QXY1 ≤ mutualInfo (Jt1.map (fun t => (t.1, t.2.1))) :=
          mutualInfo_data_processing_t4 Jt1 hJt1_mc
        have hkl_nn := klDivergence_nonneg _ _ hac_ts1
        have h1 := hslX1.1; rw [hQX1_fst] at h1
        calc mutualInfo QXY1
            ≤ mutualInfo (timeShareDist (Nat.succ_pos (φ k)) QX1) := hJt1X_eq ▸ hdp
          _ ≤ (1 / ((φ k + 1 : ℕ) : ℝ)) * mutualInfo QX1 +
                (1 / ((φ k + 1 : ℕ) : ℝ)) * klDivergence (Q1.map (fun t => t.1)) (iidDist P (φ k + 1)) := by linarith
          _ ≤ (1 / ((φ k + 1 : ℕ) : ℝ)) * (((φ k + 1 : ℕ) : ℝ) * R + 1 / τ (φ k)) +
                (1 / ((φ k + 1 : ℕ) : ℝ)) * log2 (1 / τ (φ k)) :=
              add_le_add (mul_le_mul_of_nonneg_left hQ1_IX (by positivity))
                (mul_le_mul_of_nonneg_left hQ1_klx (by positivity))
          _ = R + (1 / τ (φ k) + log2 (1 / τ (φ k))) / ((φ k + 1 : ℕ) : ℝ) := by
              field_simp [ne_of_gt hn_pos, ne_of_gt hτk_pos]; ring
      have hQXY1_kl : klDivergence QXY1.fst P ≤ log2 (1 / τ (φ k)) / ((φ k + 1 : ℕ) : ℝ) := by
        rw [hQXY1_fst]
        calc klDivergence (timeShareDist (Nat.succ_pos (φ k)) QX1).fst P
            ≤ (1 / ((φ k + 1 : ℕ) : ℝ)) * klDivergence QX1.fst (iidDist P (φ k + 1)) := hslX1.2
          _ ≤ (1 / ((φ k + 1 : ℕ) : ℝ)) * log2 (1 / τ (φ k)) := by
              rw [hQX1_fst]; exact mul_le_mul_of_nonneg_left hQ1_klx (by positivity)
          _ = log2 (1 / τ (φ k)) / ((φ k + 1 : ℕ) : ℝ) := by ring
      have hQXY1_dist : expectDist QXY1 (fun p => d p.1 p.2) =
          (1 / ((φ k + 1 : ℕ) : ℝ)) * expectDist Q1 (fun t => ∑ i : Fin (φ k + 1), d (t.1 i) (t.2.2 i)) := by
        have h1 : expectDist QXY1 (fun p => d p.1 p.2) = expectDist Jt1 (fun t => d t.1 t.2.2) := by
          unfold expectDist QXY1; simp_rw [probDist_map_pmf_t4, Finset.sum_mul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_eq_single (t.1, t.2.2)]
          · simp
          · intro p _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [h1]; unfold expectDist Jt1
        simp_rw [probDist_map_pmf_t4, Finset.sum_mul]; rw [Finset.sum_comm]
        trans ∑ p, (Q1.prod (ProbDist.uniform (α := Fin (φ k + 1)))).pmf p * d (p.1.1 p.2) (p.1.2.2 p.2)
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single (p.1.1 p.2, (p.1.2.1, p.2), p.1.2.2 p.2)]
          · simp
          · intro s _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [ProbDist.prod, ProbDist.uniform, Fintype.card_fin]
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      have hD_decomp : (1 - τ (φ k)) * expectDist Jc0 (fun t => d t.1 t.2.2) +
          τ (φ k) * expectDist QXY1 (fun p => d p.1 p.2) = (C (φ k)).distortion P d hRc := by
        rw [hJt0_dist, hQXY1_dist]; unfold DmsCode.distortion expectDist
        rw [← mul_assoc (1 - τ (φ k)), mul_comm (1 - τ (φ k)), mul_assoc,
            ← mul_assoc (τ (φ k)), mul_comm (τ (φ k)), mul_assoc, ← mul_add]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hQ0_pmf t, hQ1_pmf t]; dsimp only [τ, attachOverlap, DmsCode.outputDist] at h1mτ_pos hτk_pos ⊢
        simp only [Bool.false_eq_true, ↓reduceIte]
        field_simp [ne_of_gt h1mτ_pos, ne_of_gt hτk_pos]; ring
      exact ⟨QXY1, hQXY1_kl, hQXY1_fst ▸ hac_ts1, hQXY1_mi, hD_decomp⟩
    -- Extract `Jc0_seq` on `k ≥ K0` and pass to a convergent subsequence in `probSimplex`
    let Jc0_seq : ℕ → ProbDist (α × Fin (2 * Fintype.card α + 1) × α) := fun k =>
      (hbranch0 (k + K0) (Nat.le_add_left K0 k)).choose
    have hJc0_spec : ∀ k : ℕ,
        IsMarkovChain (Jc0_seq k) ∧
        klDivergence ((Jc0_seq k).map (fun t => t.1)) P ≤
          log2 (1 / (1 - τ (φ (k + K0)))) / ((φ (k + K0) + 1 : ℕ) : ℝ) ∧
        klDivergence ((Jc0_seq k).map (fun t => t.2.2)) P ≤
          log2 (1 / (1 - τ (φ (k + K0)))) / ((φ (k + K0) + 1 : ℕ) : ℝ) ∧
        AbsCont ((Jc0_seq k).map (fun t => t.1)) P ∧
        AbsCont ((Jc0_seq k).map (fun t => t.2.2)) P ∧
        mutualInfo ((Jc0_seq k).map (fun t => (t.1, t.2.1))) ≤
          R + (1 / (1 - τ (φ (k + K0))) + log2 (1 / (1 - τ (φ (k + K0))))) / ((φ (k + K0) + 1 : ℕ) : ℝ) ∧
        mutualInfo ((Jc0_seq k).map (fun t => (t.2.2, t.2.1))) ≤
          R + Rc + log2 (1 / (1 - τ (φ (k + K0)))) / ((φ (k + K0) + 1 : ℕ) : ℝ) ∧
        (1 - τ (φ (k + K0))) * expectDist (Jc0_seq k) (fun t => d t.1 t.2.2) ≤ (C (φ (k + K0))).distortion P d hRc ∧
        (0 < τ (φ (k + K0)) →
          ∃ QXY1 : ProbDist (α × α),
            klDivergence QXY1.fst P ≤ log2 (1 / τ (φ (k + K0))) / ((φ (k + K0) + 1 : ℕ) : ℝ) ∧
            AbsCont QXY1.fst P ∧
            mutualInfo QXY1 ≤ R + (1 / τ (φ (k + K0)) + log2 (1 / τ (φ (k + K0)))) / ((φ (k + K0) + 1 : ℕ) : ℝ) ∧
            (1 - τ (φ (k + K0))) * expectDist (Jc0_seq k) (fun t => d t.1 t.2.2) +
              τ (φ (k + K0)) * expectDist QXY1 (fun p => d p.1 p.2) = (C (φ (k + K0))).distortion P d hRc) :=
      fun k => (hbranch0 (k + K0) (Nat.le_add_left K0 k)).choose_spec
    obtain ⟨v0, hv0_mem, ψ, hψ_mono, hv0_tend⟩ :=
      (isCompact_probSimplex (α × Fin (2 * Fintype.card α + 1) × α)).tendsto_subseq
        (fun k => probDist_mem_simplex_t4 (Jc0_seq k))
    let J0star : ProbDist (α × Fin (2 * Fintype.card α + 1) × α) :=
      ⟨v0, hv0_mem.1, hv0_mem.2⟩
    -- Helper: `J0star` is `DmsRklFeasible P R Rc 0 J0star`
    have hφψ_inf : Tendsto (fun j : ℕ => ((φ (ψ j + K0) + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp
        (hφ_mono.tendsto_atTop.comp ((tendsto_add_atTop_nat K0).comp hψ_mono.tendsto_atTop)))
    have hτ_sub : Tendsto (fun j : ℕ => τ (φ (ψ j + K0))) atTop (𝓝 τ_lim) :=
      hτ_tend.comp ((tendsto_add_atTop_nat K0).comp hψ_mono.tendsto_atTop)
    have h1mτ_lim_pos : 0 < 1 - τ_lim := by linarith
    have herr0_zero : Tendsto (fun j : ℕ => log2 (1 / (1 - τ (φ (ψ j + K0)))) / ((φ (ψ j + K0) + 1 : ℕ) : ℝ))
        atTop (𝓝 0) := by
      have hnum : Tendsto (fun j : ℕ => log2 (1 / (1 - τ (φ (ψ j + K0))))) atTop (𝓝 (log2 (1 / (1 - τ_lim)))) := by
        unfold log2
        refine Tendsto.div_const ?_ _
        refine (Real.continuousAt_log (by positivity)).tendsto.comp ?_
        exact tendsto_const_nhds.div (tendsto_const_nhds.sub hτ_sub) (ne_of_gt h1mτ_lim_pos)
      exact hnum.div_atTop hφψ_inf
    have herr0'_zero : Tendsto (fun j : ℕ => (1 / (1 - τ (φ (ψ j + K0))) + log2 (1 / (1 - τ (φ (ψ j + K0))))) /
        ((φ (ψ j + K0) + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun j : ℕ => 1 / (1 - τ (φ (ψ j + K0))) + log2 (1 / (1 - τ (φ (ψ j + K0)))))
          atTop (𝓝 (1 / (1 - τ_lim) + log2 (1 / (1 - τ_lim)))) := by
        refine Tendsto.add (tendsto_const_nhds.div (tendsto_const_nhds.sub hτ_sub) (ne_of_gt h1mτ_lim_pos)) ?_
        unfold log2; refine Tendsto.div_const ?_ _
        exact (Real.continuousAt_log (by positivity)).tendsto.comp
          (tendsto_const_nhds.div (tendsto_const_nhds.sub hτ_sub) (ne_of_gt h1mτ_lim_pos))
      exact hnum.div_atTop hφψ_inf
    have hJ0_feas : DmsRklFeasible P R Rc 0 J0star := by
      have hmap_tend_a : ∀ (f : (α × Fin (2 * Fintype.card α + 1) × α) → α),
          Tendsto (fun j => ((Jc0_seq (ψ j)).map f).pmf) atTop (𝓝 (J0star.map f).pmf) := fun f => by
        rw [tendsto_pi_nhds]; intro c; simp_rw [probDist_map_pmf_t4]
        refine tendsto_finset_sum_t4 _ fun t _ => ?_
        by_cases h : f t = c
        · simp only [h, ↓reduceIte]; exact (tendsto_pi_nhds.mp hv0_tend) t
        · simp [h]
      have hmap_tend_u : ∀ (f : (α × Fin (2 * Fintype.card α + 1) × α) → Fin (2 * Fintype.card α + 1)),
          Tendsto (fun j => ((Jc0_seq (ψ j)).map f).pmf) atTop (𝓝 (J0star.map f).pmf) := fun f => by
        rw [tendsto_pi_nhds]; intro c; simp_rw [probDist_map_pmf_t4]
        refine tendsto_finset_sum_t4 _ fun t _ => ?_
        by_cases h : f t = c
        · simp only [h, ↓reduceIte]; exact (tendsto_pi_nhds.mp hv0_tend) t
        · simp [h]
      have hmap_tend_au : ∀ (f : (α × Fin (2 * Fintype.card α + 1) × α) → α × Fin (2 * Fintype.card α + 1)),
          Tendsto (fun j => ((Jc0_seq (ψ j)).map f).pmf) atTop (𝓝 (J0star.map f).pmf) := fun f => by
        rw [tendsto_pi_nhds]; intro c; simp_rw [probDist_map_pmf_t4]
        refine tendsto_finset_sum_t4 _ fun t _ => ?_
        by_cases h : f t = c
        · simp only [h, ↓reduceIte]; exact (tendsto_pi_nhds.mp hv0_tend) t
        · simp [h]
      have hJ0_acX : AbsCont (J0star.map (fun t => t.1)) P := fun a hPa => by
        have ht := (tendsto_pi_nhds.mp (hmap_tend_a (fun t => t.1))) a
        have h0 : ∀ j, ((Jc0_seq (ψ j)).map (fun t => t.1)).pmf a = 0 :=
          fun j => (hJc0_spec (ψ j)).2.2.2.1 a hPa
        simp_rw [h0] at ht
        exact tendsto_nhds_unique ht tendsto_const_nhds
      have hJ0_acY : AbsCont (J0star.map (fun t => t.2.2)) P := fun a hPa => by
        have ht := (tendsto_pi_nhds.mp (hmap_tend_a (fun t => t.2.2))) a
        have h0 : ∀ j, ((Jc0_seq (ψ j)).map (fun t => t.2.2)).pmf a = 0 :=
          fun j => (hJc0_spec (ψ j)).2.2.2.2.1 a hPa
        simp_rw [h0] at ht
        exact tendsto_nhds_unique ht tendsto_const_nhds
      have hkl_tend : ∀ (f : (α × Fin (2 * Fintype.card α + 1) × α) → α),
          (∀ j, AbsCont ((Jc0_seq (ψ j)).map f) P) → AbsCont (J0star.map f) P →
          Tendsto (fun j => klDivergence ((Jc0_seq (ψ j)).map f) P) atTop
            (𝓝 (klDivergence (J0star.map f) P)) := fun f hac_j _ => by
        have hcont := continuousOn_klDivergence_simplex P
        have hmem_lim : (J0star.map f).pmf ∈ { w ∈ probSimplex α | ∀ a, P.pmf a = 0 → w a = 0 } :=
          ⟨probDist_mem_simplex_t4 _, fun a hPa => by
            have ht := (tendsto_pi_nhds.mp (hmap_tend_a f)) a
            have h0 : ∀ j, ((Jc0_seq (ψ j)).map f).pmf a = 0 := fun j => hac_j j a hPa
            simp_rw [h0] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds⟩
        have hmem_j : ∀ j, ((Jc0_seq (ψ j)).map f).pmf ∈ { w ∈ probSimplex α | ∀ a, P.pmf a = 0 → w a = 0 } :=
          fun j => ⟨probDist_mem_simplex_t4 _, hac_j j⟩
        have hcomp := (hcont _ hmem_lim).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hmap_tend_a f) (Eventually.of_forall hmem_j))
        exact hcomp
      have hJ0_klX0 : klDivergence (J0star.map (fun t => t.1)) P = 0 := by
        have hle : klDivergence (J0star.map (fun t => t.1)) P ≤ 0 :=
          le_of_tendsto_of_tendsto (hkl_tend (fun t => t.1) (fun j => (hJc0_spec (ψ j)).2.2.2.1) hJ0_acX)
            herr0_zero (Eventually.of_forall fun j => (hJc0_spec (ψ j)).2.1)
        exact le_antisymm hle (klDivergence_nonneg _ _ hJ0_acX)
      have hJ0_klY0 : klDivergence (J0star.map (fun t => t.2.2)) P = 0 := by
        have hle : klDivergence (J0star.map (fun t => t.2.2)) P ≤ 0 :=
          le_of_tendsto_of_tendsto (hkl_tend (fun t => t.2.2) (fun j => (hJc0_spec (ψ j)).2.2.2.2.1) hJ0_acY)
            herr0_zero (Eventually.of_forall fun j => (hJc0_spec (ψ j)).2.2.1)
        exact le_antisymm hle (klDivergence_nonneg _ _ hJ0_acY)
      have hJ0_X : J0star.map (fun t => t.1) = P :=
        (klDivergence_eq_zero_iff _ _ hJ0_acX).mp hJ0_klX0
      have hJ0_mc : IsMarkovChain J0star := by
        rw [isMarkovChain_iff_poly]
        intro a u b
        have hpoly_tend : Tendsto (fun j =>
            (Jc0_seq (ψ j)).pmf (a, u, b) * ((Jc0_seq (ψ j)).map (fun t => t.2.1)).pmf u -
            ((Jc0_seq (ψ j)).map (fun t => (t.1, t.2.1))).pmf (a, u) *
              ((Jc0_seq (ψ j)).map (fun t => (t.2.2, t.2.1))).pmf (b, u))
            atTop (𝓝 (J0star.pmf (a, u, b) * (J0star.map (fun t => t.2.1)).pmf u -
              (J0star.map (fun t => (t.1, t.2.1))).pmf (a, u) *
                (J0star.map (fun t => (t.2.2, t.2.1))).pmf (b, u))) :=
          (((tendsto_pi_nhds.mp hv0_tend) (a, u, b)).mul ((tendsto_pi_nhds.mp (hmap_tend_u (fun t => t.2.1))) u)).sub
            (((tendsto_pi_nhds.mp (hmap_tend_au (fun t => (t.1, t.2.1)))) (a, u)).mul
              ((tendsto_pi_nhds.mp (hmap_tend_au (fun t => (t.2.2, t.2.1)))) (b, u)))
        have hzero : ∀ j, (Jc0_seq (ψ j)).pmf (a, u, b) * ((Jc0_seq (ψ j)).map (fun t => t.2.1)).pmf u -
            ((Jc0_seq (ψ j)).map (fun t => (t.1, t.2.1))).pmf (a, u) *
              ((Jc0_seq (ψ j)).map (fun t => (t.2.2, t.2.1))).pmf (b, u) = 0 := fun j =>
          sub_eq_zero.mpr ((isMarkovChain_iff_poly (Jc0_seq (ψ j))).mp (hJc0_spec (ψ j)).1 a u b)
        simp_rw [hzero] at hpoly_tend
        exact sub_eq_zero.mp (tendsto_nhds_unique hpoly_tend tendsto_const_nhds)
      have hmi_tend : ∀ (f : (α × Fin (2 * Fintype.card α + 1) × α) → α × Fin (2 * Fintype.card α + 1)),
          Tendsto (fun j => mutualInfo ((Jc0_seq (ψ j)).map f)) atTop (𝓝 (mutualInfo (J0star.map f))) := fun f => by
        unfold mutualInfo
        have hHa : Tendsto (fun j => shannonEntropy ((Jc0_seq (ψ j)).map (Prod.fst ∘ f))) atTop
            (𝓝 (shannonEntropy (J0star.map (Prod.fst ∘ f)))) :=
          (continuousOn_shannonEntropy_simplex α _ (probDist_mem_simplex_t4 _)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hmap_tend_a (Prod.fst ∘ f))
              (Eventually.of_forall fun j => probDist_mem_simplex_t4 _))
        have hHu : Tendsto (fun j => shannonEntropy ((Jc0_seq (ψ j)).map (Prod.snd ∘ f))) atTop
            (𝓝 (shannonEntropy (J0star.map (Prod.snd ∘ f)))) :=
          (continuousOn_shannonEntropy_simplex (Fin (2 * Fintype.card α + 1)) _ (probDist_mem_simplex_t4 _)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hmap_tend_u (Prod.snd ∘ f))
              (Eventually.of_forall fun j => probDist_mem_simplex_t4 _))
        have hHau : Tendsto (fun j => shannonEntropy ((Jc0_seq (ψ j)).map f)) atTop
            (𝓝 (shannonEntropy (J0star.map f))) :=
          (continuousOn_shannonEntropy_simplex (α × Fin (2 * Fintype.card α + 1)) _ (probDist_mem_simplex_t4 _)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hmap_tend_au f)
              (Eventually.of_forall fun j => probDist_mem_simplex_t4 _))
        have h1 : ∀ j, ((Jc0_seq (ψ j)).map f).fst = (Jc0_seq (ψ j)).map (Prod.fst ∘ f) :=
          fun j => by rw [probDist_fst_eq_map_t4, map_comp_eq]
        have h2 : ∀ j, ((Jc0_seq (ψ j)).map f).snd = (Jc0_seq (ψ j)).map (Prod.snd ∘ f) :=
          fun j => by rw [probDist_snd_eq_map_t4, map_comp_eq]
        have h1' : (J0star.map f).fst = J0star.map (Prod.fst ∘ f) := by rw [probDist_fst_eq_map_t4, map_comp_eq]
        have h2' : (J0star.map f).snd = J0star.map (Prod.snd ∘ f) := by rw [probDist_snd_eq_map_t4, map_comp_eq]
        simp_rw [h1, h2, h1', h2']
        exact (hHa.add hHu).sub hHau
      have hJ0_IX : mutualInfo (J0star.map (fun t => (t.1, t.2.1))) ≤ R := by
        have hlim : Tendsto (fun j => R + (1 / (1 - τ (φ (ψ j + K0))) + log2 (1 / (1 - τ (φ (ψ j + K0))))) /
            ((φ (ψ j + K0) + 1 : ℕ) : ℝ)) atTop (𝓝 (R + 0)) := tendsto_const_nhds.add herr0'_zero
        rw [add_zero] at hlim
        exact le_of_tendsto_of_tendsto (hmi_tend _) hlim (Eventually.of_forall fun j => (hJc0_spec (ψ j)).2.2.2.2.2.1)
      have hJ0_IY : mutualInfo (J0star.map (fun t => (t.2.2, t.2.1))) ≤ R + Rc := by
        have hlim : Tendsto (fun j => R + Rc + log2 (1 / (1 - τ (φ (ψ j + K0)))) /
            ((φ (ψ j + K0) + 1 : ℕ) : ℝ)) atTop (𝓝 (R + Rc + 0)) := tendsto_const_nhds.add herr0_zero
        rw [add_zero] at hlim
        exact le_of_tendsto_of_tendsto (hmi_tend _) hlim (Eventually.of_forall fun j => (hJc0_spec (ψ j)).2.2.2.2.2.2.1)
      refine ⟨hJ0_X, hJ0_mc, hJ0_acY, hJ0_IX, ?_⟩
      rw [hJ0_klY0, zero_add, max_eq_right (by linarith)]
    have hD0_ge : dmsDPerf P d R Rc ≤ expectDist J0star (fun t => d t.1 t.2.2) := by
      unfold dmsDPerf dmsRklOpt
      have hbdd : BddBelow { val : ℝ | ∃ J0 : ProbDist (α × Fin (2 * Fintype.card α + 1) × α),
          DmsRklFeasible P R Rc 0 J0 ∧ val = expectDist J0 (fun t => d t.1 t.2.2) } :=
        ⟨0, by rintro val ⟨J0, _, rfl⟩; exact Finset.sum_nonneg fun t _ => mul_nonneg (J0.nonneg t) (hd_nn _ _)⟩
      exact csInf_le hbdd ⟨J0star, hJ0_feas, rfl⟩
    have hd0_tend : Tendsto (fun j => expectDist (Jc0_seq (ψ j)) (fun t => d t.1 t.2.2))
        atTop (𝓝 (expectDist J0star (fun t => d t.1 t.2.2))) := by
      unfold expectDist
      exact tendsto_finset_sum_t4 _ fun t _ => ((tendsto_pi_nhds.mp hv0_tend) t).mul_const _
    -- Split on `τ_lim = 0` vs `τ_lim > 0`
    by_cases hτ0 : τ_lim = 0
    · have hD_ge_perf : dmsDPerf P d R Rc ≤ D := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hevD := eventually_le_of_limsup_le hε hD_ls
        have hev_j : ∀ᶠ j in atTop,
            (1 - τ (φ (ψ j + K0))) * expectDist (Jc0_seq (ψ j)) (fun t => d t.1 t.2.2) ≤ D + ε := by
          have hsub_ev := (hφ_mono.tendsto_atTop.comp ((tendsto_add_atTop_nat K0).comp hψ_mono.tendsto_atTop)).eventually hevD
          exact hsub_ev.mono fun j hj =>
            ((hJc0_spec (ψ j)).2.2.2.2.2.2.2.1).trans (EReal.coe_le_coe_iff.mp hj)
        have hlim : Tendsto (fun j => (1 - τ (φ (ψ j + K0))) * expectDist (Jc0_seq (ψ j)) (fun t => d t.1 t.2.2))
            atTop (𝓝 ((1 - 0) * expectDist J0star (fun t => d t.1 t.2.2))) :=
          (tendsto_const_nhds.sub (hτ0 ▸ hτ_sub)).mul hd0_tend
        rw [sub_zero, one_mul] at hlim
        exact hD0_ge.trans (le_of_tendsto hlim hev_j)
      have hDRD_le := dmsDRD_le_dmsDPerf P d hR hRc
      nlinarith
    · -- `τ_lim > 0`: eventually `τ (φ (ψ j + K0)) > τ_lim / 2 > 0`, extract `QXY1` and take a convergent subseq!
      have hτ_pos : 0 < τ_lim := lt_of_le_of_ne hτ_lim_mem.1 (Ne.symm hτ0)
      have hev_pos : ∀ᶠ j in atTop, τ_lim / 2 < τ (φ (ψ j + K0)) :=
        hτ_sub.eventually (lt_mem_nhds (half_lt_self hτ_pos))
      obtain ⟨J1, hJ1⟩ := eventually_atTop.mp hev_pos
      let Q1_seq : ℕ → ProbDist (α × α) := fun m =>
        ((hJc0_spec (ψ (m + J1))).2.2.2.2.2.2.2.2 (lt_trans (half_pos hτ_pos) (hJ1 (m + J1) (Nat.le_add_left J1 m)))).choose
      have hQ1_spec : ∀ m : ℕ,
          klDivergence (Q1_seq m).fst P ≤ log2 (1 / τ (φ (ψ (m + J1) + K0))) / ((φ (ψ (m + J1) + K0) + 1 : ℕ) : ℝ) ∧
          AbsCont (Q1_seq m).fst P ∧
          mutualInfo (Q1_seq m) ≤ R + (1 / τ (φ (ψ (m + J1) + K0)) + log2 (1 / τ (φ (ψ (m + J1) + K0)))) /
            ((φ (ψ (m + J1) + K0) + 1 : ℕ) : ℝ) ∧
          (1 - τ (φ (ψ (m + J1) + K0))) * expectDist (Jc0_seq (ψ (m + J1))) (fun t => d t.1 t.2.2) +
            τ (φ (ψ (m + J1) + K0)) * expectDist (Q1_seq m) (fun p => d p.1 p.2) =
            (C (φ (ψ (m + J1) + K0))).distortion P d hRc :=
        fun m => ((hJc0_spec (ψ (m + J1))).2.2.2.2.2.2.2.2
          (lt_trans (half_pos hτ_pos) (hJ1 (m + J1) (Nat.le_add_left J1 m)))).choose_spec
      obtain ⟨v1, hv1_mem, χ, hχ_mono, hv1_tend⟩ :=
        (isCompact_probSimplex (α × α)).tendsto_subseq (fun m => probDist_mem_simplex_t4 (Q1_seq m))
      let Q1star : ProbDist (α × α) := ⟨v1, hv1_mem.1, hv1_mem.2⟩
      have hφψχ_inf : Tendsto (fun r : ℕ => ((φ (ψ (χ r + J1) + K0) + 1 : ℕ) : ℝ)) atTop atTop :=
        hφψ_inf.comp ((tendsto_add_atTop_nat J1).comp hχ_mono.tendsto_atTop)
      have hτ_sub2 : Tendsto (fun r : ℕ => τ (φ (ψ (χ r + J1) + K0))) atTop (𝓝 τ_lim) :=
        hτ_sub.comp ((tendsto_add_atTop_nat J1).comp hχ_mono.tendsto_atTop)
      have herr1_zero : Tendsto (fun r : ℕ => log2 (1 / τ (φ (ψ (χ r + J1) + K0))) /
          ((φ (ψ (χ r + J1) + K0) + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hnum : Tendsto (fun r => log2 (1 / τ (φ (ψ (χ r + J1) + K0)))) atTop (𝓝 (log2 (1 / τ_lim))) := by
          unfold log2; refine Tendsto.div_const ?_ _
          exact (Real.continuousAt_log (by positivity)).tendsto.comp
            (tendsto_const_nhds.div hτ_sub2 (ne_of_gt hτ_pos))
        exact hnum.div_atTop hφψχ_inf
      have herr1'_zero : Tendsto (fun r : ℕ => (1 / τ (φ (ψ (χ r + J1) + K0)) +
          log2 (1 / τ (φ (ψ (χ r + J1) + K0)))) / ((φ (ψ (χ r + J1) + K0) + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hnum : Tendsto (fun r => 1 / τ (φ (ψ (χ r + J1) + K0)) + log2 (1 / τ (φ (ψ (χ r + J1) + K0))))
            atTop (𝓝 (1 / τ_lim + log2 (1 / τ_lim))) := by
          refine Tendsto.add (tendsto_const_nhds.div hτ_sub2 (ne_of_gt hτ_pos)) ?_
          unfold log2; refine Tendsto.div_const ?_ _
          exact (Real.continuousAt_log (by positivity)).tendsto.comp
            (tendsto_const_nhds.div hτ_sub2 (ne_of_gt hτ_pos))
        exact hnum.div_atTop hφψχ_inf
      have hQ1_fst_tend : Tendsto (fun r => (Q1_seq (χ r)).fst.pmf) atTop (𝓝 Q1star.fst.pmf) := by
        rw [tendsto_pi_nhds]; intro a
        exact tendsto_finset_sum_t4 _ fun b _ => (tendsto_pi_nhds.mp hv1_tend) (a, b)
      have hQ1_snd_tend : Tendsto (fun r => (Q1_seq (χ r)).snd.pmf) atTop (𝓝 Q1star.snd.pmf) := by
        rw [tendsto_pi_nhds]; intro b
        exact tendsto_finset_sum_t4 _ fun a _ => (tendsto_pi_nhds.mp hv1_tend) (a, b)
      have hQ1_ac : AbsCont Q1star.fst P := fun a hPa => by
        have ht := (tendsto_pi_nhds.mp hQ1_fst_tend) a
        have h0 : ∀ r, (Q1_seq (χ r)).fst.pmf a = 0 := fun r => (hQ1_spec (χ r)).2.1 a hPa
        simp_rw [h0] at ht
        exact tendsto_nhds_unique ht tendsto_const_nhds
      have hQ1_kl0 : klDivergence Q1star.fst P = 0 := by
        have hcont := continuousOn_klDivergence_simplex P
        have hkl_t := (hcont _ ⟨probDist_mem_simplex_t4 _, hQ1_ac⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hQ1_fst_tend
            (Eventually.of_forall fun r => ⟨probDist_mem_simplex_t4 _, (hQ1_spec (χ r)).2.1⟩))
        have hle := le_of_tendsto_of_tendsto hkl_t herr1_zero (Eventually.of_forall fun r => (hQ1_spec (χ r)).1)
        exact le_antisymm hle (klDivergence_nonneg _ _ hQ1_ac)
      have hQ1_fst_eq : Q1star.fst = P := (klDivergence_eq_zero_iff _ _ hQ1_ac).mp hQ1_kl0
      have hQ1_mi_le : mutualInfo Q1star ≤ R := by
        have hH1 := (continuousOn_shannonEntropy_simplex α _ (probDist_mem_simplex_t4 Q1star.fst)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hQ1_fst_tend
            (Eventually.of_forall fun r => probDist_mem_simplex_t4 _))
        have hH2 := (continuousOn_shannonEntropy_simplex α _ (probDist_mem_simplex_t4 Q1star.snd)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hQ1_snd_tend
            (Eventually.of_forall fun r => probDist_mem_simplex_t4 _))
        have hH12 := (continuousOn_shannonEntropy_simplex (α × α) _ (probDist_mem_simplex_t4 Q1star)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv1_tend
            (Eventually.of_forall fun r => probDist_mem_simplex_t4 _))
        have hmi_t : Tendsto (fun r => mutualInfo (Q1_seq (χ r))) atTop (𝓝 (mutualInfo Q1star)) :=
          (hH1.add hH2).sub hH12
        have hlim : Tendsto (fun r => R + (1 / τ (φ (ψ (χ r + J1) + K0)) +
            log2 (1 / τ (φ (ψ (χ r + J1) + K0)))) / ((φ (ψ (χ r + J1) + K0) + 1 : ℕ) : ℝ))
            atTop (𝓝 (R + 0)) := tendsto_const_nhds.add herr1'_zero
        rw [add_zero] at hlim
        exact le_of_tendsto_of_tendsto hmi_t hlim (Eventually.of_forall fun r => (hQ1_spec (χ r)).2.2.1)
      have hD1_ge : dmsDRD P d R ≤ expectDist Q1star (fun p => d p.1 p.2) := by
        unfold dmsDRD
        have hbdd : BddBelow { val : ℝ | ∃ Q : ProbDist (α × α),
            Q.fst = P ∧ mutualInfo Q ≤ R ∧ val = expectDist Q (fun p => d p.1 p.2) } :=
          ⟨0, by rintro val ⟨Q, _, _, rfl⟩; exact Finset.sum_nonneg fun p _ => mul_nonneg (Q.nonneg p) (hd_nn _ _)⟩
        exact csInf_le hbdd ⟨Q1star, hQ1_fst_eq, hQ1_mi_le, rfl⟩
      have hd1_tend : Tendsto (fun r => expectDist (Q1_seq (χ r)) (fun p => d p.1 p.2))
          atTop (𝓝 (expectDist Q1star (fun p => d p.1 p.2))) := by
        unfold expectDist
        exact tendsto_finset_sum_t4 _ fun p _ => ((tendsto_pi_nhds.mp hv1_tend) p).mul_const _
      have hd0_sub2 : Tendsto (fun r => expectDist (Jc0_seq (ψ (χ r + J1))) (fun t => d t.1 t.2.2))
          atTop (𝓝 (expectDist J0star (fun t => d t.1 t.2.2))) :=
        hd0_tend.comp ((tendsto_add_atTop_nat J1).comp hχ_mono.tendsto_atTop)
      have hcomb_ge : (1 - τ_lim) * expectDist J0star (fun t => d t.1 t.2.2) +
          τ_lim * expectDist Q1star (fun p => d p.1 p.2) ≤ D := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hevD := eventually_le_of_limsup_le hε hD_ls
        have hidx_tend : Tendsto (fun r => φ (ψ (χ r + J1) + K0)) atTop atTop :=
          hφ_mono.tendsto_atTop.comp ((tendsto_add_atTop_nat K0).comp
            (hψ_mono.tendsto_atTop.comp ((tendsto_add_atTop_nat J1).comp hχ_mono.tendsto_atTop)))
        have hev_r : ∀ᶠ r in atTop,
            (1 - τ (φ (ψ (χ r + J1) + K0))) * expectDist (Jc0_seq (ψ (χ r + J1))) (fun t => d t.1 t.2.2) +
              τ (φ (ψ (χ r + J1) + K0)) * expectDist (Q1_seq (χ r)) (fun p => d p.1 p.2) ≤ D + ε :=
          (hidx_tend.eventually hevD).mono fun r hr => by
            rw [(hQ1_spec (χ r)).2.2.2]
            exact EReal.coe_le_coe_iff.mp hr
        have hlim : Tendsto (fun r =>
            (1 - τ (φ (ψ (χ r + J1) + K0))) * expectDist (Jc0_seq (ψ (χ r + J1))) (fun t => d t.1 t.2.2) +
              τ (φ (ψ (χ r + J1) + K0)) * expectDist (Q1_seq (χ r)) (fun p => d p.1 p.2))
            atTop (𝓝 ((1 - τ_lim) * expectDist J0star (fun t => d t.1 t.2.2) +
              τ_lim * expectDist Q1star (fun p => d p.1 p.2))) :=
          ((tendsto_const_nhds.sub hτ_sub2).mul hd0_sub2).add (hτ_sub2.mul hd1_tend)
        exact le_of_tendsto hlim hev_r
      have hDRD_le := dmsDRD_le_dmsDPerf P d hR hRc
      nlinarith

/-! ### 5. Proposition 1(b) (TV Part): Exact BSS Closed Form under Block TV -/

/-- For a binary symmetric source `Unif(Bool)` with Hamming distortion,
`dmsDRD (Unif Bool) hamming R = h₂⁻¹((1 - R)_+)`. -/
lemma bss_dmsDRD_eq {R : ℝ} (hR : 0 ≤ R) :
    dmsDRD (ProbDist.uniform (α := Bool)) (fun a b => if a ≠ b then (1 : ℝ) else 0) R =
      invBinaryEntropy (max (1 - R) 0) := by
  let dH : Bool → Bool → ℝ := fun a b => if a ≠ b then (1 : ℝ) else 0
  let p := invBinaryEntropy (max (1 - R) 0)
  have hp_mem : max (1 - R) 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩
  have hp_Icc : p ∈ Set.Icc (0 : ℝ) (1 / 2) := invBinaryEntropy_mem_Icc hp_mem.1 hp_mem.2
  have hbdd : BddBelow { val : ℝ | ∃ Q : ProbDist (Bool × Bool),
      Q.fst = ProbDist.uniform (α := Bool) ∧ mutualInfo Q ≤ R ∧ val = expectDist Q (fun q => dH q.1 q.2) } :=
    ⟨0, by rintro val ⟨Q, _, _, rfl⟩; exact Finset.sum_nonneg fun q _ => mul_nonneg (Q.nonneg q) (by dsimp only [dH]; split_ifs <;> norm_num)⟩
  apply le_antisymm
  · -- Achievability: `BSC(p)` joint distribution on `Bool × Bool`
    let Qp : ProbDist (Bool × Bool) :=
      { pmf := fun q => (1 / 2 : ℝ) * (if q.1 = q.2 then 1 - p else p)
        nonneg := fun q => mul_nonneg (by norm_num) (by split_ifs <;> linarith [hp_Icc.1, hp_Icc.2])
        sum_one := by
          rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool]; simp; ring }
    have hQp_fst : Qp.fst = ProbDist.uniform (α := Bool) := by
      apply probDist_ext_t4; intro a
      change ∑ b : Bool, Qp.pmf (a, b) = _
      rw [Fintype.sum_bool]; cases a <;> (simp [Qp, ProbDist.uniform, Fintype.card_bool]; ring)
    have hQp_snd : Qp.snd = ProbDist.uniform (α := Bool) := by
      apply probDist_ext_t4; intro b
      change ∑ a : Bool, Qp.pmf (a, b) = _
      rw [Fintype.sum_bool]; cases b <;> (simp [Qp, ProbDist.uniform, Fintype.card_bool]; ring)
    have hH_unif : shannonEntropy (ProbDist.uniform (α := Bool)) = 1 := by
      unfold shannonEntropy; rw [Fintype.sum_bool]
      have hneg : negPLogP ((1 : ℝ) / 2) = 1 / 2 := by
        unfold negPLogP log2; rw [ite_eq_right (by norm_num), one_div, Real.log_inv]
        have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two); field_simp
      have : negPLogP ((ProbDist.uniform (α := Bool)).pmf true) +
          negPLogP ((ProbDist.uniform (α := Bool)).pmf false) =
          negPLogP ((1 : ℝ) / 2) + negPLogP ((1 : ℝ) / 2) := by simp [ProbDist.uniform, Fintype.card_bool]
      rw [this, hneg]; norm_num
    have hneg_half : ∀ s : ℝ, 0 ≤ s → negPLogP ((1 / 2 : ℝ) * s) = (1 / 2 : ℝ) * s + (1 / 2 : ℝ) * negPLogP s := by
      intro s hs
      by_cases hs0 : s ≤ 0
      · have h0 : s = 0 := le_antisymm hs0 hs; simp [negPLogP, h0]
      · have hsp : 0 < s := lt_of_not_ge hs0
        unfold negPLogP
        rw [ite_eq_right (not_le.mpr (mul_pos (by norm_num) hsp)), ite_eq_right hs0]
        unfold log2; rw [Real.log_mul (by norm_num) (ne_of_gt hsp), one_div, Real.log_inv]
        have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two); field_simp; ring
    have hH_Qp : shannonEntropy Qp = 1 + binaryEntropy p := by
      unfold shannonEntropy binaryEntropy
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool]
      dsimp only [Qp]; simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      rw [hneg_half (1 - p) (by linarith [hp_Icc.2]), hneg_half p hp_Icc.1]; ring
    have hQp_mi : mutualInfo Qp ≤ R := by
      unfold mutualInfo; rw [hQp_fst, hQp_snd, hH_unif, hH_Qp]
      dsimp only [p]; rw [binaryEntropy_invBinaryEntropy hp_mem.1 hp_mem.2]
      linarith [le_max_left (1 - R) 0]
    have hQp_dist : expectDist Qp (fun q => dH q.1 q.2) = p := by
      unfold expectDist dH Qp; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool]; simp; ring
    exact csInf_le hbdd ⟨Qp, hQp_fst, hQp_mi, hQp_dist.symm⟩
  · -- Converse: for any `Q` with `Q.fst = Unif Bool` and `I(Q) ≤ R`,
    -- `H(X | Y) = 1 - I(Q) ≥ max (1 - R) 0`, and `H(X | Y) ≤ H(X ⊕ Y) = h₂(E[dH])`!
    refine le_csInf ⟨expectDist ((ProbDist.uniform (α := Bool)).prod (ProbDist.uniform (α := Bool))) (fun q => dH q.1 q.2),
      (ProbDist.uniform (α := Bool)).prod (ProbDist.uniform (α := Bool)),
      by apply probDist_ext_t4; intro a
         change ∑ b : Bool, (ProbDist.uniform (α := Bool)).pmf a * (ProbDist.uniform (α := Bool)).pmf b = _
         rw [← Finset.mul_sum, ProbDist.uniform.sum_one, mul_one],
      by
        have hf : ((ProbDist.uniform (α := Bool)).prod (ProbDist.uniform (α := Bool))).fst = ProbDist.uniform := by
          apply probDist_ext_t4; intro a
          change ∑ b : Bool, (ProbDist.uniform (α := Bool)).pmf a * (ProbDist.uniform (α := Bool)).pmf b = _
          rw [← Finset.mul_sum, ProbDist.uniform.sum_one, mul_one]
        have hs : ((ProbDist.uniform (α := Bool)).prod (ProbDist.uniform (α := Bool))).snd = ProbDist.uniform := by
          apply probDist_ext_t4; intro b
          change ∑ a : Bool, (ProbDist.uniform (α := Bool)).pmf a * (ProbDist.uniform (α := Bool)).pmf b = _
          rw [← Finset.sum_mul, ProbDist.uniform.sum_one, one_mul]
        have h0 : mutualInfo ((ProbDist.uniform (α := Bool)).prod (ProbDist.uniform (α := Bool))) = 0 := by
          rw [mutualInfo_eq_zero_iff_indep, hf, hs]
        linarith, rfl⟩ ?_
    rintro val ⟨Q, hQ_fst, hQ_mi, rfl⟩
    -- Use `bss_rkl_converse` at `U = Bool` (`J = Q.map (x, y, y)`), `Rc = 1`, `Pper = 1`!
    let JQ : ProbDist (Bool × Bool × Bool) := Q.map (fun q => (q.1, q.2, q.2))
    have hJQ_X : JQ.map (fun t => t.1) = ProbDist.uniform (α := Bool) := by
      unfold JQ; rw [map_comp_eq, show (fun t : Bool × Bool × Bool => t.1) ∘ (fun q : Bool × Bool => (q.1, q.2, q.2)) = Prod.fst from rfl,
        ← probDist_fst_eq_map_t4]; exact hQ_fst
    have hJQ_XU : JQ.map (fun t => (t.1, t.2.1)) = Q := by
      unfold JQ; rw [map_comp_eq]; exact probDist_map_id_t4 Q
    have hJQ_mc : IsMarkovChain JQ := by
      unfold IsMarkovChain; rw [condMutualInfo_eq_zero_iff]
      let R3 := JQ.map (fun t => (t.1, t.2.2, t.2.1))
      apply probDist_ext_t4; rintro ⟨x, y, u⟩
      have hR3_pmf : R3.pmf (x, y, u) = if y = u then Q.pmf (x, y) else 0 := by
        unfold R3 JQ; rw [map_comp_eq, probDist_map_pmf_t4, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · by_cases hyu : y = u <;> simp [hyu]
          · intro _ _ h; simp [h]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro _ _ h; exact Finset.sum_eq_zero fun _ _ => by simp [h]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR3_xz : (R3.map (fun t => (t.1, t.2.2))).pmf (x, u) = Q.pmf (x, u) := by
        have : R3.map (fun t => (t.1, t.2.2)) = Q := by unfold R3 JQ; rw [map_comp_eq, map_comp_eq]; exact probDist_map_id_t4 Q
        rw [this]
      have hR3_yz : (R3.map (fun t => (t.2.1, t.2.2))).pmf (y, u) = if y = u then Q.snd.pmf u else 0 := by
        unfold R3 JQ; rw [map_comp_eq, map_comp_eq, probDist_map_pmf_t4, Fintype.sum_prod_type]
        by_cases hyu : y = u
        · subst hyu; rw [ite_eq_left rfl]
          simp only [Function.comp_apply, Prod.mk.injEq, and_self]
          change ∑ x', ∑ y', (if y' = y then Q.pmf (x', y') else 0) = ∑ x', Q.pmf (x', y)
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_eq_single y]
          · simp
          · intro _ _ h; simp [h]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hyu]
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp only [Function.comp_apply, Prod.mk.injEq]
            exact ite_eq_right (fun ⟨h1, h2⟩ => hyu (h1.symm.trans h2))
      have hR3_z : (R3.map (fun t => t.2.2)).pmf u = Q.snd.pmf u := by
        have : R3.map (fun t => t.2.2) = Q.snd := by
          unfold R3 JQ; rw [map_comp_eq, map_comp_eq,
            show ((fun t : Bool × Bool × Bool => t.2.2) ∘ fun t : Bool × Bool × Bool => (t.1, t.2.2, t.2.1)) ∘
              (fun q : Bool × Bool => (q.1, q.2, q.2)) = Prod.snd from rfl, ← probDist_snd_eq_map_t4]
        rw [this]
      rw [hR3_pmf]
      change (if y = u then Q.pmf (x, y) else 0) =
        if (R3.map (fun t => t.2.2)).pmf u = 0 then 0 else
          (R3.map (fun t => (t.1, t.2.2))).pmf (x, u) *
          (R3.map (fun t => (t.2.1, t.2.2))).pmf (y, u) / (R3.map (fun t => t.2.2)).pmf u
      rw [hR3_xz, hR3_yz, hR3_z]
      by_cases hu : Q.snd.pmf u = 0
      · simp only [hu, ↓reduceIte]
        by_cases hyu : y = u
        · subst hyu; rw [ite_eq_left rfl]
          have hle : Q.pmf (x, y) ≤ Q.snd.pmf y := Finset.single_le_sum (fun x' _ => Q.nonneg (x', y)) (Finset.mem_univ x)
          exact le_antisymm (hle.trans hu.le) (Q.nonneg _)
        · rw [ite_eq_right hyu]
      · rw [ite_eq_right hu]
        by_cases hyu : y = u
        · subst hyu; simp only [↓reduceIte]; field_simp [hu]
        · simp [hyu]
    have hP_triv : klDivergence (JQ.map (fun t => t.2.2)) (ProbDist.uniform (α := Bool)) +
        max (mutualInfo (JQ.map (fun t => (t.2.2, t.2.1))) - (R + 1)) 0 ≤ 1 := by
      have hkl : klDivergence (JQ.map (fun t => t.2.2)) (ProbDist.uniform (α := Bool)) ≤ 1 := by
        rw [klDivergence_bool_uniform]; linarith [shannonEntropy_nonneg (JQ.map (fun t => t.2.2))]
      have hmi : mutualInfo (JQ.map (fun t => (t.2.2, t.2.1))) ≤ 1 := by
        have h1 : mutualInfo (JQ.map (fun t => (t.2.2, t.2.1))) ≤ shannonEntropy (JQ.map (fun t => (t.2.2, t.2.1))).fst := by
          have hcr := shannonEntropy_chain_rule (JQ.map (fun t => (t.2.2, t.2.1)))
          have hnn := condEntropy_nonneg (JQ.map (fun t => (t.2.2, t.2.1)))
          unfold mutualInfo; linarith
        have h2 := shannonEntropy_le_log2_card (JQ.map (fun t => (t.2.2, t.2.1))).fst
        simp only [Fintype.card_bool, Nat.cast_ofNat, log2, div_self (ne_of_gt (Real.log_pos one_lt_two))] at h2
        linarith
      rw [max_eq_right (by linarith)]; linarith
    have hconv := bss_rkl_converse JQ hJQ_X hJQ_mc (hJQ_XU.symm ▸ hQ_mi) hP_triv
    have hmax0 : max (1 - R - 1 - 1) 0 = 0 := max_eq_right (by linarith)
    rw [hmax0] at hconv
    have hbss_zero : bssF (max (1 - R) 0) 0 = p := by
      unfold bssF binaryConv
      rw [invBinaryEntropy_zero]; ring
    rw [hbss_zero] at hconv
    have hsum_eq : (∑ t : Bool × Bool × Bool, if t.1 ≠ t.2.2 then JQ.pmf t else 0) =
        expectDist Q (fun q => dH q.1 q.2) := by
      have h1 : (∑ t : Bool × Bool × Bool, if t.1 ≠ t.2.2 then JQ.pmf t else 0) =
          expectDist JQ (fun t => dH t.1 t.2.2) := by
        unfold expectDist dH; refine Finset.sum_congr rfl fun t _ => by by_cases h : t.1 ≠ t.2.2 <;> simp [h]
      rw [h1]; unfold expectDist JQ; simp_rw [probDist_map_pmf_t4, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single (q.1, q.2, q.2)]
      · simp
      · intro _ _ h; simp [Ne.symm h]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith

/-- **Proposition 1(b) (`prop:bss`, TV part — full operational proof):**
For a binary symmetric source `Unif(Bool)` under Hamming distortion and unnormalized block TV
(`R_d = ∞`), for all `R, R_c, P ≥ 0`, setting `t := min P 1`:
`D*^BSS_TV(R, R_c, ∞, P) = (1 - t) [h₂⁻¹((1 - R)_+) ★ h₂⁻¹((1 - R - R_c)_+)] +
  t · h₂⁻¹((1 - R)_+)`. -/
theorem prop_bss_tv_full {R Rc Pper : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ Pper)
    (hCara : CitedCaratheodory Bool (fun a b => if a ≠ b then (1 : ℝ) else 0))
    (hWagner : ∀ R', 0 ≤ R' → R' ≤ R →
      CitedWagnerPerfDms Bool (ProbDist.uniform (α := Bool)) (fun a b => if a ≠ b then (1 : ℝ) else 0) R' Rc hRc)
    (hRD : ∀ R', 0 ≤ R' → R' ≤ R →
      CitedShannonRDDms Bool (ProbDist.uniform (α := Bool)) (fun a b => if a ≠ b then (1 : ℝ) else 0) R') :
    let dH : Bool → Bool → ℝ := fun a b => if a ≠ b then (1 : ℝ) else 0
    let t := min Pper 1
    dmsDStar (ProbDist.uniform (α := Bool)) dH (dmsPerTV (ProbDist.uniform (α := Bool))) R Rc ⊤ hRc Pper =
      (((1 - t) * bssF (max (1 - R) 0) (max (1 - R - Rc) 0) +
        t * invBinaryEntropy (max (1 - R) 0) : ℝ) : EReal) := by
  intro dH t
  have htv := thm_tv_dms_full (ProbDist.uniform (α := Bool)) dH hR hRc hP
    (fun a b => by dsimp only [dH]; split_ifs <;> norm_num)
    (fun a b => by dsimp only [dH]; split_ifs <;> norm_num : ∀ a b, dH a b ≤ 1)
    hCara hWagner hRD
  have hrkl0 := prop_bss_rkl_full hR hRc (le_rfl : (0 : ℝ) ≤ 0) hCara
  have hrkl_opt := thm_dms_rkl_full (ProbDist.uniform (α := Bool)) dH hR hRc (le_rfl : (0 : ℝ) ≤ 0) hCara
  have hdperf_eq : dmsDPerf (ProbDist.uniform (α := Bool)) dH R Rc =
      bssF (max (1 - R) 0) (max (1 - R - Rc) 0) := by
    have heq : (dmsRklOpt (ProbDist.uniform (α := Bool)) dH R Rc 0 : EReal) =
        (bssF (max (1 - R) 0) (max (1 - R - Rc - 0) 0) : EReal) :=
      hrkl_opt.1.symm.trans hrkl0
    have hreal := EReal.coe_eq_coe_iff.mp heq
    simpa [dmsDPerf, sub_zero] using hreal
  rw [htv, hdperf_eq, bss_dmsDRD_eq hR]

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness
