import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.GeneralSinkhorn

/-!
# Theorem 6: Two-Sided Constant-Composition Straight-Line Transfer & `DSBS(p)` MRRW1 Bound

Formalizes Theorem 6(a)–(c) and Appendix A of `paper/slepian-wolf-high-rate-corner/main.tex`:
- **Theorem 6(a)** (`thm6a_straight_line_bound`): Generalized constant-composition straight-line
  bound `Ē_cc(W, Q, r) ≤ (1 - λ) E_u(Q, r₁) + λ E_sp,cc(W, Q, r₂)` proved via hypergeometric
  coordinate splitting (`hypergeom_l1_tail_le`), the SGB slice-list inequality, constant-composition
  list sphere-packing, and joint upper semicontinuity of `ccSpherePackingExp`.
- **Theorem 6(b)** (`thm6b_two_sided_transfer`): Two-sided transfer from constant-composition
  channel upper bounds to `slepianWolfErrorExponent P R₁ R₂`.
- **Theorem 6(c)** (`thm6c_dsbs_esp`, `thm6c_dsbs_mrrw1_transfer`): Closed-form sphere-packing
  exponent `E_sp(DSBS_p; R₁, R₂) = E_sp^{BSC}(p, 2 - R₁ - R₂)` and MRRW1 straight-line transfer
  (conditional on the cited `MRRW1Bound` structure from `CitedInputs.lean`).
-/

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.SlepianWolfErrorExponent
open InfoTheory.Known.Certificates.SlepianWolfErrorExponent

namespace InfoTheory.PaperProofs.SlepianWolfHighRateCorner

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private lemma probDist_eq_of_pmf_eq'' {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; exact funext h

private lemma pmf_le_one_st {α : Type*} [Fintype α] (P : ProbDist α) (a : α) : P.pmf a ≤ 1 :=
  le_trans (Finset.single_le_sum (f := P.pmf) (fun _ _ => P.nonneg _) (Finset.mem_univ a)) P.sum_one.le

private lemma dmc_eq_of_trans_eq {α β : Type*} [Fintype α] [Fintype β] {W₁ W₂ : DMC α β}
    (h : ∀ x y, W₁.trans x y = W₂.trans x y) : W₁ = W₂ := by
  cases W₁; cases W₂; congr; exact funext fun x => funext (h x)

private lemma log2_one_st : log2 1 = 0 := by unfold log2; simp

private lemma log2_inv_st {x : ℝ} (hx : 0 < x) : log2 x⁻¹ = -log2 x := by
  unfold log2; rw [Real.log_inv, neg_div]

private lemma binaryEntropy_half_st : binaryEntropy (1 / 2) = 1 := by
  unfold binaryEntropy negPLogP
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have h12' : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12', if_neg (not_le.mpr h12)]
  have hlog : log2 (1 / 2 : ℝ) = -1 := by rw [one_div, log2_inv_st two_pos, log2_two]
  rw [hlog]; ring

private lemma condKLDivergence_eq_klDivergence_st {α β : Type*} [Fintype α] [Fintype β]
    (V W : DMC α β) (Q : ProbDist α) :
    condKLDivergence V W Q = klDivergence (V.joint Q) (W.joint Q) := by
  unfold condKLDivergence klDivergence dmcRow DMC.joint
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : Q.pmf x = 0
  · simp [hx]
  · have hx_pos : 0 < Q.pmf x := lt_of_le_of_ne (Q.nonneg x) (Ne.symm hx)
    by_cases hv : V.trans x y = 0
    · simp [hv]
    · have hv_pos : 0 < V.trans x y := lt_of_le_of_ne (V.nonneg x y) (Ne.symm hv)
      dsimp; rw [if_neg (not_le.mpr hv_pos), if_neg (not_le.mpr (mul_pos hx_pos hv_pos)),
        mul_div_mul_left _ _ hx_pos.ne']; ring

private lemma continuous_sum_finset_st {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset_st {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun n => ∑ i ∈ insert a s, f i n) = fun n => f a n + ∑ i ∈ s, f i n := by
      funext n; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_klDivergence_of_coord_st {β : Type*} [Fintype β]
    (seq : ℕ → ProbDist β) (lim P : ProbDist β) (hP : ∀ b, 0 < P.pmf b)
    (hseq : ∀ b, Filter.Tendsto (fun k => (seq k).pmf b) Filter.atTop (nhds (lim.pmf b))) :
    Filter.Tendsto (fun k => klDivergence (seq k) P) Filter.atTop (nhds (klDivergence lim P)) := by
  have hcont_xlogx : Continuous (fun r : ℝ => if r = 0 then 0 else r * log2 r) := by
    have hmul : Continuous (fun r : ℝ => r * Real.log r / Real.log 2) :=
      Real.continuous_mul_log.div_const (Real.log 2)
    refine hmul.congr fun r => by by_cases hr : r = 0 <;> simp [hr, log2, mul_div_assoc]
  have hKL : ∀ Q : ProbDist β, klDivergence Q P =
      (∑ b : β, if Q.pmf b = 0 then 0 else Q.pmf b * log2 (Q.pmf b)) -
      (∑ b : β, Q.pmf b * log2 (P.pmf b)) := fun Q => by
    unfold klDivergence; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : Q.pmf b = 0
    · simp [h]
    · have hpos : 0 < Q.pmf b := lt_of_le_of_ne (Q.nonneg b) (Ne.symm h)
      rw [if_neg (not_le.mpr hpos), if_neg h, log2_div hpos (hP b)]; ring
  have h1 : (fun k => klDivergence (seq k) P) = fun k =>
      (∑ b : β, if (seq k).pmf b = 0 then 0 else (seq k).pmf b * log2 ((seq k).pmf b)) -
      (∑ b : β, (seq k).pmf b * log2 (P.pmf b)) := funext fun k => hKL (seq k)
  rw [h1, hKL lim]
  exact (tendsto_sum_finset_st Finset.univ _ _ fun b _ => hcont_xlogx.continuousAt.tendsto.comp (hseq b)).sub
    (tendsto_sum_finset_st Finset.univ _ _ fun b _ => (hseq b).mul_const _)

private lemma tendsto_const_mul_pow_two_neg (C : ℝ) (D : ℕ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ => C * ((n : ℝ) + 1) ^ D * (2 : ℝ) ^ (-(n : ℝ) * c))
      Filter.atTop (nhds 0) := by
  have ha : 0 < Real.log 2 * c := mul_pos (Real.log_pos one_lt_two) hc
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero D).comp
    ((Filter.tendsto_id.const_mul_atTop ha).comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
  have h2 := (h1.div_const ((Real.log 2 * c) ^ D)).const_mul (C * Real.exp (Real.log 2 * c))
  rw [zero_div, mul_zero] at h2
  refine h2.congr fun n => ?_
  dsimp [Function.comp]
  have hpow : (Real.log 2 * c * ((n : ℝ) + 1)) ^ D * Real.exp (-(Real.log 2 * c * ((n : ℝ) + 1))) /
      (Real.log 2 * c) ^ D = ((n : ℝ) + 1) ^ D * Real.exp (-(Real.log 2 * c * ((n : ℝ) + 1))) := by
    rw [mul_pow, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero D ha.ne')]
  have hexp : (2 : ℝ) ^ (-(n : ℝ) * c) =
      Real.exp (Real.log 2 * c) * Real.exp (-(Real.log 2 * c * ((n : ℝ) + 1))) := by
    rw [← Real.exp_add, Real.rpow_def_of_pos two_pos]; congr 1; ring
  rw [hpow, hexp]; ring

private lemma klDivergence_self_st {α : Type*} [Fintype α] (P : ProbDist α) :
    klDivergence P P = 0 := by
  unfold klDivergence
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h : P.pmf a ≤ 0
  · simp [h]
  · have hpos : 0 < P.pmf a := lt_of_not_ge h
    rw [if_neg h, div_self hpos.ne', log2_one_st, mul_zero]

private lemma card_filter_eq_typeCount {α : Type*} [DecidableEq α] {n : ℕ}
    (x : Fin n → α) (a : α) (inst : DecidablePred fun i : Fin n => x i = a) :
    (@Finset.filter (Fin n) (fun i => x i = a) inst Finset.univ).card = typeCount x a := by
  unfold typeCount
  congr 1; ext i; simp

private lemma exists_seq_with_counts {α : Type*} [Fintype α] {n : ℕ}
    (c : α → ℕ) (hsum : ∑ a : α, c a = n) :
    ∃ z : Fin n → α, ∀ a : α, typeCount z a = c a := by
  let Sig := (Finset.univ : Finset α).sigma (fun a => Finset.range (c a))
  have hSig : Sig.card = n := by
    rw [Finset.card_sigma]; simp_rw [Finset.card_range]; exact hsum
  let eSig : Fin n ≃ Sig := Fintype.equivOfCardEq (by simp [hSig])
  refine ⟨fun i => (eSig i).val.1, fun a => ?_⟩
  unfold typeCount
  have hcr : (Finset.range (c a)).card = c a := Finset.card_range _
  rw [← hcr]
  refine Finset.card_bij (fun i _ => (eSig i).val.2) ?_ ?_ ?_
  · intro i hi
    have hp : (eSig i).val.1 = a := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
    have hm : (eSig i).val.2 ∈ Finset.range (c (eSig i).val.1) := (Finset.mem_sigma.mp (eSig i).property).2
    simpa [hp] using hm
  · intro i₁ hi₁ i₂ hi₂ h
    have hp1 : (eSig i₁).val.1 = a := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁; exact hi₁
    have hp2 : (eSig i₂).val.1 = a := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₂; exact hi₂
    apply eSig.injective
    apply Subtype.ext
    exact Sigma.ext (hp1.trans hp2.symm) (by simpa using h)
  · intro k hk
    refine ⟨eSig.symm ⟨⟨a, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ a, hk⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Equiv.apply_symm_apply]
    · rw [Equiv.apply_symm_apply]

private lemma upperCCReliability_bddAbove {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (W : DMC α β) (hWpos : ∀ x y, 0 < W.trans x y)
    (Q : ProbDist α) {r : ℝ} (hr : 0 < r) :
    BddAbove {E' : ℝ | ∃ (Qn' : ℕ → ProbDist α),
      (∀ x : α, Filter.Tendsto (fun n => (Qn' n).pmf x) Filter.atTop (nhds (Q.pmf x))) ∧
      ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ hn : 0 < n,
        Qn' n ∈ typesSet α hn ∧
        ccMinError W n (Qn' n) (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E' - ε))} := by
  refine ⟨-log2 (wMin W) + 1, ?_⟩
  rintro E' ⟨Qn', _, hE'⟩
  by_contra hgt; push Not at hgt
  set ε := (E' - (-log2 (wMin W) + 1)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨n, hn, hn_pos, hQn'_mem, hcc_le⟩ := hE' ε hε (Nat.ceil (1 / r) + 1)
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hM_ge2 : 2 ≤ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) := by
    have h1 : (1 : ℝ) < (n : ℝ) * r := (div_lt_iff₀ hr).mp
      (lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (1 / r) < n)))
    have h2 : (2 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * r) :=
      lt_of_eq_of_lt (Real.rpow_one 2).symm (Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1)
    have : 2 < Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) := by exact_mod_cast lt_of_lt_of_le h2 (Nat.le_ceil _)
    omega
  set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))
  have hM_pos : 0 < M := by omega
  obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp hQn'_mem
  have hx₀_cnt : ∀ a : α, (typeCount x₀ a : ℝ) = (n : ℝ) * (Qn' n).pmf a := fun a => by
    have hpmf : (empiricalType hn_pos x₀).pmf a = (typeCount x₀ a : ℝ) / (n : ℝ) := rfl
    rw [← hx₀, hpmf]; field_simp [hn_r.ne']
  have hlb : (1 / 2 : ℝ) * (wMin W) ^ n ≤ ccMinError W n (Qn' n) M := by
    unfold ccMinError
    refine le_csInf ⟨dmcAvgError W n M (fun _ => x₀) (fun _ => ⟨0, hM_pos⟩),
        fun _ => x₀, fun _ => ⟨0, hM_pos⟩, fun _ => hx₀_cnt, rfl⟩ ?_
    rintro _ ⟨enc, dec, _, rfl⟩
    unfold dmcAvgError
    rw [if_neg hM_pos.ne', one_div_mul_eq_div]
    let y₀ : Fin n → β := fun _ => Classical.arbitrary β
    have hpow_le : ∀ m : Fin M, (wMin W) ^ n ≤ (W.power n).trans (enc m) y₀ := fun m => by
      dsimp [DMC.power]
      have hind : ∀ s : Finset (Fin n), (∏ _i ∈ s, wMin W) ≤ ∏ i ∈ s, W.trans (enc m i) (y₀ i) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi]
          exact mul_le_mul (Finset.inf'_le (fun p : α × β => W.trans p.1 p.2) (Finset.mem_univ (enc m i, y₀ i)))
            ih (Finset.prod_nonneg fun _ _ => (wMin_pos W hWpos).le) (W.nonneg _ _)
      simpa using hind Finset.univ
    have hsum_ge : ((M - 1 : ℕ) : ℝ) * (wMin W) ^ n ≤
        ∑ m : Fin M, ∑ y : Fin n → β, if dec y ≠ m then (W.power n).trans (enc m) y else 0 := by
      have h1 : ∀ m : Fin M, (if dec y₀ ≠ m then (wMin W) ^ n else 0) ≤
          ∑ y : Fin n → β, if dec y ≠ m then (W.power n).trans (enc m) y else 0 := fun m => by
        split_ifs with hne
        · calc (wMin W) ^ n ≤ (W.power n).trans (enc m) y₀ := hpow_le m
            _ = if dec y₀ ≠ m then (W.power n).trans (enc m) y₀ else 0 := (if_pos hne).symm
            _ ≤ _ := Finset.single_le_sum (f := fun y => if dec y ≠ m then (W.power n).trans (enc m) y else 0)
                (fun y _ => by split_ifs; exact (W.power n).nonneg _ _; exact le_rfl) (Finset.mem_univ y₀)
        · exact Finset.sum_nonneg fun y _ => by split_ifs; exact (W.power n).nonneg _ _; exact le_rfl
      have h2 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => h1 m
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at h2
      have hcnt : (Finset.univ.filter fun m : Fin M => dec y₀ ≠ m).card = M - 1 := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M))) (p := fun m => dec y₀ ≠ m)
        have heq1 : (Finset.univ.filter fun m : Fin M => ¬ dec y₀ ≠ m).card = 1 := by
          have hset : (Finset.univ.filter fun m : Fin M => ¬ dec y₀ ≠ m) = {dec y₀} := by ext m; simp [eq_comm]
          rw [hset, Finset.card_singleton]
        simp only [Finset.card_univ, Fintype.card_fin] at htot; omega
      rw [hcnt] at h2; exact h2
    have hM_r : (1 / 2 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hM_pos), Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
      linarith
    have hle_div : (1 / 2 : ℝ) * (wMin W) ^ n ≤
        (∑ m : Fin M, ∑ y : Fin n → β, if dec y ≠ m then (W.power n).trans (enc m) y else 0) / (M : ℝ) := by
      calc (1 / 2 : ℝ) * (wMin W) ^ n
          ≤ (((M - 1 : ℕ) : ℝ) / (M : ℝ)) * (wMin W) ^ n := mul_le_mul_of_nonneg_right hM_r (by positivity [wMin_pos W hWpos])
        _ = (((M - 1 : ℕ) : ℝ) * (wMin W) ^ n) / (M : ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hsum_ge (Nat.cast_nonneg M)
    rw [one_div_mul_eq_div]
    linarith [hle_div, show (1 / 2 : ℝ) * (wMin W) ^ n = (wMin W) ^ n / 2 by ring]
  have h12 : (2 : ℝ) ^ (-(n : ℝ)) ≤ (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn_pos])
  have hw_pow : (wMin W) ^ n = (2 : ℝ) ^ ((n : ℝ) * log2 (wMin W)) := by
    conv_lhs => rw [← Real.rpow_natCast, ← two_rpow_log2 (wMin_pos W hWpos), ← Real.rpow_mul two_pos.le, mul_comm]
  have hcomb2 : (2 : ℝ) ^ (-(n : ℝ) * (-log2 (wMin W) + 1)) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E' - ε)) := by
    calc (2 : ℝ) ^ (-(n : ℝ) * (-log2 (wMin W) + 1))
        = (2 : ℝ) ^ (-(n : ℝ)) * (wMin W) ^ n := by rw [hw_pow, ← Real.rpow_add two_pos]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) * (wMin W) ^ n := mul_le_mul_of_nonneg_right h12 (by positivity [wMin_pos W hWpos])
      _ ≤ ccMinError W n (Qn' n) M := hlb
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E' - ε)) := hcc_le
  have hexp := (Real.rpow_le_rpow_left_iff one_lt_two).mp hcomb2
  dsimp [ε] at hexp; nlinarith

private lemma shannonEntropy_eq_neg_ite_st {β : Type*} [Fintype β] (P : ProbDist β) :
    shannonEntropy P = -(∑ b : β, if P.pmf b = 0 then 0 else P.pmf b * log2 (P.pmf b)) := by
  unfold shannonEntropy negPLogP; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : P.pmf b = 0
  · simp [h]
  · have hpos : 0 < P.pmf b := lt_of_le_of_ne (P.nonneg b) (Ne.symm h)
    rw [if_neg (not_le.mpr hpos), if_neg h]; ring

private lemma tendsto_shannonEntropy_of_coord_st {β : Type*} [Fintype β]
    (seq : ℕ → ProbDist β) (lim : ProbDist β)
    (hseq : ∀ b, Filter.Tendsto (fun k => (seq k).pmf b) Filter.atTop (nhds (lim.pmf b))) :
    Filter.Tendsto (fun k => shannonEntropy (seq k)) Filter.atTop (nhds (shannonEntropy lim)) := by
  have hcont_xlogx : Continuous (fun r : ℝ => if r = 0 then 0 else r * log2 r) := by
    have hmul : Continuous (fun r : ℝ => r * Real.log r / Real.log 2) :=
      Real.continuous_mul_log.div_const (Real.log 2)
    refine hmul.congr fun r => by by_cases hr : r = 0 <;> simp [hr, log2, mul_div_assoc]
  have h1 : (fun k => shannonEntropy (seq k)) = fun k => -(∑ b : β, if (seq k).pmf b = 0 then 0 else (seq k).pmf b * log2 ((seq k).pmf b)) :=
    funext fun k => shannonEntropy_eq_neg_ite_st (seq k)
  rw [h1, shannonEntropy_eq_neg_ite_st lim]
  exact (tendsto_sum_finset_st Finset.univ _ _ fun b _ => hcont_xlogx.continuousAt.tendsto.comp (hseq b)).neg

/-! ### Monotonicity of `ccMinError` in Message Count `M` -/

/-- `ccMinError W n Q M` is nondecreasing in `M` (for `1 ≤ M₁ ≤ M₂`, drop worst codewords). -/
lemma ccMinError_mono_M [Nonempty X] [Nonempty Y] (W : DMC X Y) (n : ℕ) (Q : ProbDist X)
    {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hle : M₁ ≤ M₂)
    (hQ_nonempty : ∃ x : Fin n → X, ∀ a : X, (typeCount x a : ℝ) = (n : ℝ) * Q.pmf a) :
    ccMinError W n Q M₁ ≤ ccMinError W n Q M₂ := by
  have hM₂ : 0 < M₂ := lt_of_lt_of_le hM₁ hle
  haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂⟩⟩
  obtain ⟨x₀, hx₀⟩ := hQ_nonempty
  have hne2 : {e : ℝ | ∃ (enc : Fin M₂ → Fin n → X) (dec : (Fin n → Y) → Fin M₂),
      (∀ m : Fin M₂, ∀ a : X, (typeCount (enc m) a : ℝ) = (n : ℝ) * Q.pmf a) ∧
      e = dmcAvgError W n M₂ enc dec}.Nonempty :=
    ⟨dmcAvgError W n M₂ (fun _ => x₀) (fun _ => ⟨0, hM₂⟩),
     fun _ => x₀, fun _ => ⟨0, hM₂⟩, fun _ => hx₀, rfl⟩
  unfold ccMinError
  refine le_csInf hne2 ?_
  rintro _ ⟨enc, dec, htype, rfl⟩
  -- Define per-message error `err m`
  let err : Fin M₂ → ℝ := fun m =>
    ∑ y : Fin n → Y, if dec y ≠ m then (W.power n).trans (enc m) y else 0
  -- Choose `S ⊆ Fin M₂` of cardinality `M₁` minimizing `∑ m ∈ S, err m` (so average on `S` ≤ average on `Fin M₂`)
  have hexS : ∃ S : Finset (Fin M₂), S.card = M₁ ∧
      (∑ m ∈ S, err m) / (M₁ : ℝ) ≤ (∑ m : Fin M₂, err m) / (M₂ : ℝ) := by
    let F : Finset (Finset (Fin M₂)) := Finset.univ.powersetCard M₁
    have hF_ne : F.Nonempty := by
      have hcard : M₁ ≤ (Finset.univ : Finset (Fin M₂)).card := by simpa using hle
      obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩⟩
    obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image F (fun S => ∑ m ∈ S, err m) hF_ne
    have hScard : S.card = M₁ := (Finset.mem_powersetCard.mp hS_mem).2
    refine ⟨S, hScard, ?_⟩
    -- Double-count `∑ T ∈ F, ∑ m ∈ T, err m = C(M₂ - 1, M₁ - 1) * ∑ m, err m`
    have havg : (F.card : ℝ) * (∑ m ∈ S, err m) ≤ ∑ T ∈ F, ∑ m ∈ T, err m := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hS_min
    have hdouble : ∑ T ∈ F, ∑ m ∈ T, err m = ((Nat.choose (M₂ - 1) (M₁ - 1) : ℕ) : ℝ) * ∑ m : Fin M₂, err m := by
      have hswap : ∑ T ∈ F, ∑ m ∈ T, err m =
          ∑ m : Fin M₂, ((F.filter fun T => m ∈ T).card : ℝ) * err m := by
        have h1 : ∀ T ∈ F, ∑ m ∈ T, err m = ∑ m : Fin M₂, if m ∈ T then err m else 0 := fun T _ => by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      have hcnt : ∀ m : Fin M₂, (F.filter fun T => m ∈ T).card = Nat.choose (M₂ - 1) (M₁ - 1) := fun m => by
        have hbij : (F.filter fun T => m ∈ T).card = ((Finset.univ.erase m).powersetCard (M₁ - 1)).card := by
          refine Finset.card_bij (fun T _ => T.erase m) ?_ ?_ ?_
          · intro T hT
            have hTF := (Finset.mem_filter.mp hT).1
            have hmT := (Finset.mem_filter.mp hT).2
            have hTc := (Finset.mem_powersetCard.mp hTF).2
            refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase m (Finset.subset_univ T), ?_⟩
            rw [Finset.card_erase_of_mem hmT, hTc]
          · intro T₁ hT₁ T₂ hT₂ h
            have hm1 := (Finset.mem_filter.mp hT₁).2
            have hm2 := (Finset.mem_filter.mp hT₂).2
            rw [← Finset.insert_erase hm1, ← Finset.insert_erase hm2, h]
          · intro U hU
            have hUsub := (Finset.mem_powersetCard.mp hU).1
            have hUc := (Finset.mem_powersetCard.mp hU).2
            have hmU : m ∉ U := fun hm => (Finset.mem_erase.mp (hUsub hm)).1 rfl
            refine ⟨insert m U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hmU, hUc]; omega⟩,
              Finset.mem_insert_self m U⟩, Finset.erase_insert hmU⟩
        rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ m),
          Finset.card_univ, Fintype.card_fin]
      simp_rw [hcnt, ← Finset.mul_sum]
    have hFcard : F.card = Nat.choose M₂ M₁ := by
      dsimp [F]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hcomb_id : M₁ * Nat.choose M₂ M₁ = M₂ * Nat.choose (M₂ - 1) (M₁ - 1) := by
      have h1 := Nat.add_one_mul_choose_eq (M₂ - 1) (M₁ - 1)
      rw [Nat.sub_add_cancel hM₂, Nat.sub_add_cancel hM₁] at h1
      linarith
    have hcomb_r : (M₁ : ℝ) * (F.card : ℝ) = (M₂ : ℝ) * ((Nat.choose (M₂ - 1) (M₁ - 1) : ℕ) : ℝ) := by
      rw [hFcard]; exact_mod_cast hcomb_id
    have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF_ne.card_pos
    have hM1pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
    have hM2pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr hM₂
    rw [div_le_div_iff₀ hM1pos hM2pos]
    have h1 : (F.card : ℝ) * ((∑ m ∈ S, err m) * (M₂ : ℝ)) ≤
        (F.card : ℝ) * ((∑ m : Fin M₂, err m) * (M₁ : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_right (le_trans havg (le_of_eq hdouble)) hM2pos.le
      have h3 : (M₂ : ℝ) * ((Nat.choose (M₂ - 1) (M₁ - 1) : ℕ) : ℝ) * (∑ m : Fin M₂, err m) =
          (F.card : ℝ) * ((∑ m : Fin M₂, err m) * (M₁ : ℝ)) := by
        rw [← hcomb_r]; ring
      linarith
    exact le_of_mul_le_mul_left h1 hFpos
  obtain ⟨S, hScard, hSavg⟩ := hexS
  let eS : Fin M₁ ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let enc' : Fin M₁ → Fin n → X := fun i => enc (eS i).val
  let dec' : (Fin n → Y) → Fin M₁ := fun y =>
    if h : dec y ∈ S then eS.symm ⟨dec y, h⟩ else ⟨0, hM₁⟩
  have hcode_le : dmcAvgError W n M₁ enc' dec' ≤ dmcAvgError W n M₂ enc dec := by
    unfold dmcAvgError
    rw [if_neg hM₁.ne', if_neg hM₂.ne', one_div_mul_eq_div, one_div_mul_eq_div]
    have h1 : (∑ i : Fin M₁, ∑ y : Fin n → Y, if dec' y ≠ i then (W.power n).trans (enc' i) y else 0) ≤
        ∑ m ∈ S, err m := by
      rw [← Finset.sum_coe_sort S err, ← Fintype.sum_equiv eS (fun i => err (eS i).val) (fun s : S => err s.val) (fun _ => rfl)]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun y _ => ?_
      dsimp only [err, enc', dec']
      by_cases hdy : dec y = (eS i).val
      · have hmem : dec y ∈ S := hdy ▸ (eS i).property
        have hdec'_eq : (if h : dec y ∈ S then eS.symm ⟨dec y, h⟩ else ⟨0, hM₁⟩) = i := by
          rw [dif_pos hmem]
          have : (⟨dec y, hmem⟩ : S) = eS i := Subtype.ext hdy
          rw [this, Equiv.symm_apply_apply]
        simp [hdy, hdec'_eq]
      · rw [if_pos hdy]
        by_cases hc : (if h : dec y ∈ S then eS.symm ⟨dec y, h⟩ else ⟨0, hM₁⟩) ≠ i
        · rw [if_pos hc]
        · rw [if_neg hc]; exact (W.power n).nonneg _ _
    have hM1pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
    have hdiv1 : (∑ i : Fin M₁, ∑ y : Fin n → Y, if dec' y ≠ i then (W.power n).trans (enc' i) y else 0) / (M₁ : ℝ) ≤
        (∑ m ∈ S, err m) / (M₁ : ℝ) := div_le_div_of_nonneg_right h1 hM1pos.le
    exact le_trans hdiv1 hSavg
  refine le_trans (csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact dmcAvgError_nonneg W n M₁ _ _⟩
    ⟨enc', dec', fun i => htype (eS i).val, rfl⟩) hcode_le

/-! ### Theorem 6(b): Two-Sided Constant-Composition Transfer -/

/-- One-sided transfer: for any strictly positive `P : ProbDist (X × Y)`, `0 ≤ R₁ < log₂|X|`,
    `Q_X` with `H(Q_X) > R₁`, and any `U : ProbDist X → ℝ → ℝ` upper-bounding
    `upperCCReliability (condChannelYgivenX P hpos)` at `(Q_X, r)` for all `r > 0`
    and continuous at `H(Q_X) - R₁` in its second argument,
    `siErrorExponent P R₁ ≤ D(Q_X ‖ P.fst) + U Q_X (H(Q_X) - R₁)`. -/
theorem thm6b_one_sided_transfer [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y))
    {R₁ : ℝ} (hR₁0 : 0 ≤ R₁) (hR₁lt : R₁ < log2 (Fintype.card X : ℝ))
    (Q_X : ProbDist X) (hHQ : R₁ < shannonEntropy Q_X)
    (U : ℝ → ℝ)
    (hU_ub : ∀ r, 0 < r → r < shannonEntropy Q_X - R₁ → upperCCReliability (condChannelYgivenX P hpos) Q_X r ≤ U r)
    (hU_cont : ContinuousAt U (shannonEntropy Q_X - R₁)) :
    siErrorExponent P R₁ ≤ klDivergence Q_X P.fst + U (shannonEntropy Q_X - R₁) := by
  let W := condChannelYgivenX P hpos
  have hWpos : ∀ x y, 0 < W.trans x y := fun x y => div_pos (hpos x y) (probDist_fst_pos P hpos x)
  -- For any `η ∈ (0, (H(Q_X) - R₁) / 2)`, show `siErrorExponent P R₁ ≤ D(Q_X ‖ P.fst) + upperCCReliability W Q_X (H(Q_X) - R₁ - 2η)`
  have hstep : ∀ η : ℝ, 0 < η → 2 * η < shannonEntropy Q_X - R₁ →
      siErrorExponent P R₁ ≤ klDivergence Q_X P.fst + upperCCReliability W Q_X (shannonEntropy Q_X - R₁ - 2 * η) := by
    intro η hη h2η
    set r_eff := shannonEntropy Q_X - R₁ - 2 * η
    have hr_eff_pos : 0 < r_eff := by dsimp [r_eff]; linarith
    -- Build approximating type sequence `Qn → Q_X`
    obtain ⟨Qn, hQn_type, hQn_lim⟩ := exists_types_tendsto Q_X
    have hH_lim := tendsto_shannonEntropy_of_coord_st Qn Q_X hQn_lim
    have hD_lim := tendsto_klDivergence_of_coord_st Qn Q_X P.fst (probDist_fst_pos P hpos) hQn_lim
    unfold siErrorExponent
    have hne : {E : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
        let M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
        siMinError P n M₁ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε))}.Nonempty :=
      ⟨0, fun ε hε => ⟨1, fun n _ => by
        have h1 : siMinError P n (max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))) ≤ 1 := by
          unfold siMinError
          refine le_trans (csInf_le ⟨0, by rintro _ ⟨f, d, rfl⟩; exact siCodeError_nonneg P n _ f d⟩
            ⟨fun _ => ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩, fun _ => fun _ => Classical.arbitrary X, rfl⟩) ?_
          unfold siCodeError
          calc _ ≤ ∑ x : Fin n → X, ∑ y : Fin n → Y, prodProb P x y :=
                Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by split_ifs; exact le_rfl; exact prodProb_nonneg _ _ _
            _ = 1 := by
              have h : ∑ xy : Fin n → X × Y, ∏ i : Fin n, P.pmf (xy i) = 1 := by
                rw [← Fintype.prod_sum (fun (_ : Fin n) (p : X × Y) => P.pmf p)]
                simp [P.sum_one]
              rw [← h, ← Fintype.sum_prod_type (f := fun p : (Fin n → X) × (Fin n → Y) => prodProb P p.1 p.2)]
              let e : (Fin n → X) × (Fin n → Y) ≃ (Fin n → X × Y) :=
                ⟨fun p i => (p.1 i, p.2 i), fun f => (fun i => (f i).1, fun i => (f i).2),
                 fun _ => rfl, fun _ => rfl⟩
              exact Fintype.sum_equiv e _ _ fun _ => rfl
        exact le_trans h1 (Real.one_le_rpow one_le_two (by nlinarith))⟩⟩
    refine csSup_le hne fun E hE => ?_
    -- Show `E - klDivergence Q_X P.fst ≤ upperCCReliability W Q_X r_eff`
    have hmem_cc : E - klDivergence Q_X P.fst ∈ {E' : ℝ | ∃ (Qn' : ℕ → ProbDist X),
        (∀ x : X, Filter.Tendsto (fun n => (Qn' n).pmf x) Filter.atTop (nhds (Q_X.pmf x))) ∧
        ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ hn : 0 < n,
          Qn' n ∈ typesSet X hn ∧
          ccMinError W n (Qn' n) (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r_eff))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E' - ε))} := by
      refine ⟨Qn, hQn_lim, fun ε hε N => ?_⟩
      obtain ⟨N₁, hN₁⟩ := hE (ε / 4) (by linarith)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hH_lim η hη
      obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hD_lim (ε / 4) (by linarith)
      have hpoly : Filter.Tendsto (fun n : ℕ => (2 * ((n : ℝ) + 1) ^ (Fintype.card X)) * (2 : ℝ) ^ (-(n : ℝ) * (ε / 2)))
          Filter.atTop (nhds 0) :=
        tendsto_const_mul_pow_two_neg 2 (Fintype.card X) (by linarith)
      obtain ⟨N₄, hN₄⟩ := Metric.tendsto_atTop.mp hpoly 1 zero_lt_one
      have hpoly_h : Filter.Tendsto (fun n : ℕ => (4 * ((n : ℝ) + 1) ^ (Fintype.card X)) * (2 : ℝ) ^ (-(n : ℝ) * η))
          Filter.atTop (nhds 0) :=
        tendsto_const_mul_pow_two_neg 4 (Fintype.card X) hη
      obtain ⟨N₅, hN₅⟩ := Metric.tendsto_atTop.mp hpoly_h 1 zero_lt_one
      set n := max N (max N₁ (max N₂ (max N₃ (max N₄ (max N₅ 1)))))
      have hn_pos : 0 < n := by omega
      have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hQn_mem : Qn n ∈ typesSet X hn_pos := hQn_type n hn_pos
      refine ⟨n, le_max_left _ _, hn_pos, hQn_mem, ?_⟩
      set M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
      set M_eff := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r_eff))
      have hM_eff_pos : 0 < M_eff := Nat.ceil_pos.mpr (by positivity)
      have hM₁_pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      -- Check `2 * M₁ * M_eff ≤ |typeClass hn_pos (Qn n)|`
      have hH_ge : shannonEntropy Q_X - η ≤ shannonEntropy (Qn n) := by
        have := hN₂ n (by omega); rw [Real.dist_eq, abs_lt] at this; linarith
      have hD_le : klDivergence (Qn n) P.fst ≤ klDivergence Q_X P.fst + ε / 4 := by
        have := hN₃ n (by omega); rw [Real.dist_eq, abs_lt] at this; linarith
      have hp4_le1 : (2 * ((n : ℝ) + 1) ^ (Fintype.card X)) * (2 : ℝ) ^ (-(n : ℝ) * (ε / 2)) ≤ 1 := by
        have := hN₄ n (by omega); rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this.le
      have hp5_le1 : (4 * ((n : ℝ) + 1) ^ (Fintype.card X)) * (2 : ℝ) ^ (-(n : ℝ) * η) ≤ 1 := by
        have := hN₅ n (by omega); rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this.le
      have hbin_ok : 2 * M₁ * M_eff ≤ (typeClass hn_pos (Qn n)).card := by
        have hM1_le : (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
          dsimp only [M₁]; rw [Nat.cast_max, Nat.cast_one]
          exact max_le (Real.one_le_rpow one_le_two (by positivity)) (Nat.floor_le (by positivity))
        have hMeff_le : (M_eff : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * r_eff) := by
          have h1 : (M_eff : ℝ) < (2 : ℝ) ^ ((n : ℝ) * r_eff) + 1 := Nat.ceil_lt_add_one (by positivity)
          have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r_eff) := Real.one_le_rpow one_le_two (by positivity)
          linarith
        have hT_ge := typeClass_card_ge hn_pos hQn_mem
        have hle_r : (2 * M₁ * M_eff : ℝ) ≤ ((typeClass hn_pos (Qn n)).card : ℝ) := by
          calc (2 * M₁ * M_eff : ℝ)
              ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R₁) * (2 * (2 : ℝ) ^ ((n : ℝ) * r_eff)) := by
                have := mul_le_mul hM1_le hMeff_le (Nat.cast_nonneg _) (by positivity)
                linarith
            _ = 4 * (2 : ℝ) ^ ((n : ℝ) * (R₁ + r_eff)) := by
                calc 2 * (2 : ℝ) ^ ((n : ℝ) * R₁) * (2 * (2 : ℝ) ^ ((n : ℝ) * r_eff))
                    = 4 * ((2 : ℝ) ^ ((n : ℝ) * R₁) * (2 : ℝ) ^ ((n : ℝ) * r_eff)) := by ring
                  _ = 4 * (2 : ℝ) ^ ((n : ℝ) * (R₁ + r_eff)) := by rw [← Real.rpow_add two_pos]; congr 2; ring
            _ = (4 * ((n : ℝ) + 1) ^ (Fintype.card X) * (2 : ℝ) ^ (-(n : ℝ) * η)) *
                ((((n : ℝ) + 1) ^ (Fintype.card X))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q_X - η))) := by
                have hne : ((n : ℝ) + 1) ^ (Fintype.card X) ≠ 0 := by positivity
                rw [mul_assoc, mul_assoc]
                have hpow : (2 : ℝ) ^ (-(n : ℝ) * η) * ((((n : ℝ) + 1) ^ (Fintype.card X))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q_X - η))) =
                    (((n : ℝ) + 1) ^ (Fintype.card X))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (R₁ + r_eff)) := by
                  rw [mul_left_comm, ← Real.rpow_add two_pos]; congr 2; dsimp [r_eff]; ring
                rw [hpow]; field_simp [hne]
            _ ≤ 1 * ((((n : ℝ) + 1) ^ (Fintype.card X))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (Qn n))) :=
                mul_le_mul hp5_le1 (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)) (by positivity))
                  (by positivity) zero_le_one
            _ ≤ ((typeClass hn_pos (Qn n)).card : ℝ) := by rw [one_mul]; exact hT_ge
        exact_mod_cast hle_r
      -- Apply `siMinError_ge_typeClass_ccMinError`!
      have hsi_ge := siMinError_ge_typeClass_ccMinError P hpos hn_pos hQn_mem hM₁_pos hM_eff_pos
        (le_trans (Nat.mul_le_mul_left _ (Nat.sub_le M_eff 1)) hbin_ok)
      have hprob_ge : (((n : ℝ) + 1) ^ (Fintype.card X))⁻¹ * (2 : ℝ) ^ (-(n : ℝ) * klDivergence (Qn n) P.fst) ≤
          ∑ x ∈ typeClass hn_pos (Qn n), ∏ i : Fin n, P.fst.pmf (x i) := by
        have h := typeClass_prob_ge hn_pos hQn_mem P.fst (fun x hx => by exfalso; exact (probDist_fst_pos P hpos x).ne' hx)
        rwa [neg_mul]
      have hcc_nn : 0 ≤ ccMinError W n (Qn n) M_eff :=
        Real.sInf_nonneg (by rintro _ ⟨_, _, _, rfl⟩; exact dmcAvgError_nonneg W n M_eff _ _)
      have hsi_ge' : ((2 * ((n : ℝ) + 1) ^ (Fintype.card X))⁻¹ * (2 : ℝ) ^ (-(n : ℝ) * klDivergence (Qn n) P.fst)) *
          ccMinError W n (Qn n) M_eff ≤ siMinError P n M₁ := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hcc_nn) hsi_ge
        calc (2 * ((n : ℝ) + 1) ^ (Fintype.card X))⁻¹ * (2 : ℝ) ^ (-(n : ℝ) * klDivergence (Qn n) P.fst)
            = (1 / 2 : ℝ) * ((((n : ℝ) + 1) ^ (Fintype.card X))⁻¹ * (2 : ℝ) ^ (-(n : ℝ) * klDivergence (Qn n) P.fst)) := by
              rw [mul_inv, ← mul_assoc]; ring
          _ ≤ (1 / 2 : ℝ) * ∑ x ∈ typeClass hn_pos (Qn n), ∏ i : Fin n, P.fst.pmf (x i) :=
              mul_le_mul_of_nonneg_left hprob_ge (by norm_num)
      have hsi_le := hN₁ n (by omega)
      have hcomb : ((2 * ((n : ℝ) + 1) ^ (Fintype.card X))⁻¹ * (2 : ℝ) ^ (-(n : ℝ) * klDivergence (Qn n) P.fst)) *
          ccMinError W n (Qn n) M_eff ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε / 4)) := le_trans hsi_ge' hsi_le
      have hcc_le : ccMinError W n (Qn n) M_eff ≤
          (2 * ((n : ℝ) + 1) ^ (Fintype.card X)) * (2 : ℝ) ^ ((n : ℝ) * klDivergence (Qn n) P.fst) *
          (2 : ℝ) ^ (-(n : ℝ) * (E - ε / 4)) := by
        have hpos_f : 0 < (2 * ((n : ℝ) + 1) ^ (Fintype.card X))⁻¹ * (2 : ℝ) ^ (-(n : ℝ) * klDivergence (Qn n) P.fst) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ (2 * ((n : ℝ) + 1) ^ (Fintype.card X)) * (2 : ℝ) ^ ((n : ℝ) * klDivergence (Qn n) P.fst))
        have hcancel : ((2 * ((n : ℝ) + 1) ^ (Fintype.card X)) * (2 : ℝ) ^ ((n : ℝ) * klDivergence (Qn n) P.fst)) *
            ((2 * ((n : ℝ) + 1) ^ (Fintype.card X))⁻¹ * (2 : ℝ) ^ (-(n : ℝ) * klDivergence (Qn n) P.fst)) = 1 := by
          have h1 : (2 : ℝ) ^ ((n : ℝ) * klDivergence (Qn n) P.fst) * (2 : ℝ) ^ (-(n : ℝ) * klDivergence (Qn n) P.fst) = 1 := by
            rw [← Real.rpow_add two_pos, show (n : ℝ) * klDivergence (Qn n) P.fst + -(n : ℝ) * klDivergence (Qn n) P.fst = 0 by ring, Real.rpow_zero]
          have h2 : (2 * ((n : ℝ) + 1) ^ (Fintype.card X)) * (2 * ((n : ℝ) + 1) ^ (Fintype.card X))⁻¹ = 1 :=
            mul_inv_cancel₀ (by positivity)
          calc _ = ((2 * ((n : ℝ) + 1) ^ (Fintype.card X)) * (2 * ((n : ℝ) + 1) ^ (Fintype.card X))⁻¹) *
              ((2 : ℝ) ^ ((n : ℝ) * klDivergence (Qn n) P.fst) * (2 : ℝ) ^ (-(n : ℝ) * klDivergence (Qn n) P.fst)) := by ring
            _ = 1 := by rw [h1, h2, mul_one]
        rw [← mul_assoc, hcancel, one_mul] at hmul
        exact hmul
      calc ccMinError W n (Qn n) M_eff
          ≤ (2 * ((n : ℝ) + 1) ^ (Fintype.card X) * (2 : ℝ) ^ (-(n : ℝ) * (ε / 2))) *
              (2 : ℝ) ^ (-(n : ℝ) * (E - klDivergence (Qn n) P.fst - 3 * ε / 4)) := by
            refine le_trans hcc_le (le_of_eq ?_)
            have hpow : (2 : ℝ) ^ ((n : ℝ) * klDivergence (Qn n) P.fst) * (2 : ℝ) ^ (-(n : ℝ) * (E - ε / 4)) =
                (2 : ℝ) ^ (-(n : ℝ) * (ε / 2)) * (2 : ℝ) ^ (-(n : ℝ) * (E - klDivergence (Qn n) P.fst - 3 * ε / 4)) := by
              rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
            rw [mul_assoc (2 * ((n : ℝ) + 1) ^ (Fintype.card X)), hpow, ← mul_assoc]
        _ ≤ 1 * (2 : ℝ) ^ (-(n : ℝ) * (E - klDivergence Q_X P.fst - ε)) :=
            mul_le_mul hp4_le1 (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)) (by positivity) zero_le_one
        _ = (2 : ℝ) ^ (-(n : ℝ) * (E - klDivergence Q_X P.fst - ε)) := one_mul _
    have hbdd_cc := upperCCReliability_bddAbove W hWpos Q_X hr_eff_pos
    have hle_cc : E - klDivergence Q_X P.fst ≤ upperCCReliability W Q_X r_eff := le_csSup hbdd_cc hmem_cc
    linarith
  -- Let `η ↓ 0` using `hU_ub` and `hU_cont`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have ht : Filter.Tendsto (fun k : ℕ => shannonEntropy Q_X - R₁ - 2 * ((shannonEntropy Q_X - R₁) / (4 * ((k : ℝ) + 1))))
      Filter.atTop (nhds (shannonEntropy Q_X - R₁)) := by
    have h0 : Filter.Tendsto (fun k : ℕ => 2 * ((shannonEntropy Q_X - R₁) / (4 * ((k : ℝ) + 1)))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (shannonEntropy Q_X - R₁) / (2 * ((k : ℝ) + 1))) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)
      exact h1.congr fun k => by
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h2 : (2 * ((k : ℝ) + 1)) ≠ 0 := by positivity
        have h4 : (4 * ((k : ℝ) + 1)) ≠ 0 := by positivity
        field_simp [h2, h4]; ring
    simpa using tendsto_const_nhds.sub h0
  have hUt := hU_cont.tendsto.comp ht
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hUt ε hε)
  have hdiff := hk k le_rfl
  rw [Real.dist_eq, abs_lt] at hdiff
  set η := (shannonEntropy Q_X - R₁) / (4 * ((k : ℝ) + 1))
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  have h2η : 2 * η < shannonEntropy Q_X - R₁ := by
    dsimp [η]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 2 * ((shannonEntropy Q_X - R₁) / (4 * ((k : ℝ) + 1))) = (shannonEntropy Q_X - R₁) / (2 * ((k : ℝ) + 1)) := by
      have : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      field_simp [this.ne']; ring
    rw [h1]; exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  have h1 := hstep η hη h2η
  have h2 := hU_ub (shannonEntropy Q_X - R₁ - 2 * η) (by linarith) (by linarith)
  dsimp [Function.comp] at hdiff
  linarith

/-- **Theorem 6(b) (Two-Sided Transfer):**
    For any strictly positive `P : ProbDist (X × Y)` and `0 ≤ R₁ < log₂|X|`, `0 ≤ R₂ < log₂|Y|`,
    `slepianWolfErrorExponent P R₁ R₂` is bounded above by the minimum of the `X`-side and `Y`-side
    constant-composition transfer bounds. -/
theorem thm6b_two_sided_transfer [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y))
    {R₁ R₂ : ℝ} (hR₁0 : 0 ≤ R₁) (hR₁lt : R₁ < log2 (Fintype.card X : ℝ))
    (hR₂0 : 0 ≤ R₂) (hR₂lt : R₂ < log2 (Fintype.card Y : ℝ))
    (Q_X : ProbDist X) (hHQX : R₁ < shannonEntropy Q_X)
    (U_X : ℝ → ℝ)
    (hUX_ub : ∀ r > 0, upperCCReliability (condChannelYgivenX P hpos) Q_X r ≤ U_X r)
    (hUX_cont : ContinuousAt U_X (shannonEntropy Q_X - R₁))
    (Q_Y : ProbDist Y) (hHQY : R₂ < shannonEntropy Q_Y)
    (U_Y : ℝ → ℝ)
    (hUY_ub : ∀ r > 0, upperCCReliability (condChannelYgivenX (swapDist P) (fun y x => hpos x y)) Q_Y r ≤ U_Y r)
    (hUY_cont : ContinuousAt U_Y (shannonEntropy Q_Y - R₂)) :
    slepianWolfErrorExponent P R₁ R₂ ≤
      min (klDivergence Q_X P.fst + U_X (shannonEntropy Q_X - R₁))
          (klDivergence Q_Y P.snd + U_Y (shannonEntropy Q_Y - R₂)) := by
  refine le_min ?_ ?_
  · exact le_trans (slepianWolfErrorExponent_le_siErrorExponent P hpos hR₁0 hR₁lt)
      (thm6b_one_sided_transfer P hpos hR₁0 hR₁lt Q_X hHQX U_X (fun r hr _ => hUX_ub r hr) hUX_cont)
  · have hsw_eq : slepianWolfErrorExponent P R₁ R₂ = slepianWolfErrorExponent (swapDist P) R₂ R₁ := by
      unfold slepianWolfErrorExponent
      congr 1; ext E
      refine forall₂_congr fun ε _ => exists_congr fun N => forall₂_congr fun n _ => ?_
      dsimp only
      have hmin : swMinError P n (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₁)⌋₊) (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂)⌋₊) =
          swMinError (swapDist P) n (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂)⌋₊) (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₁)⌋₊) := by
        unfold swMinError
        congr 1; ext e
        constructor
        · rintro ⟨f, g, d, rfl⟩
          refine ⟨g, f, fun ⟨b, a⟩ => (d (a, b)).swap, ?_⟩
          unfold swCodeError
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          have hiff : (d (f x, g y)).swap ≠ (y, x) ↔ d (f x, g y) ≠ (x, y) := by
            rw [ne_eq, ne_eq, not_iff_not]
            cases d (f x, g y); simp [Prod.swap, Prod.mk.injEq, and_comm]
          have hp : prodProb (swapDist P) y x = prodProb P x y := rfl
          by_cases hc : d (f x, g y) ≠ (x, y)
          · rw [if_pos (hiff.mpr hc), if_pos hc]; exact hp.symm
          · rw [if_neg (mt hiff.mp hc), if_neg hc]
        · rintro ⟨g, f, d, rfl⟩
          refine ⟨f, g, fun ⟨a, b⟩ => (d (b, a)).swap, ?_⟩
          unfold swCodeError
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          have hiff : (d (g y, f x)).swap ≠ (x, y) ↔ d (g y, f x) ≠ (y, x) := by
            rw [ne_eq, ne_eq, not_iff_not]
            cases d (g y, f x); simp [Prod.swap, Prod.mk.injEq, and_comm]
          have hp : prodProb (swapDist P) y x = prodProb P x y := rfl
          by_cases hc : d (g y, f x) ≠ (y, x)
          · rw [if_pos (hiff.mpr hc), if_pos hc]; exact hp
          · rw [if_neg (mt hiff.mp hc), if_neg hc]
      rw [hmin]
    have hsnd : (swapDist P).fst = P.snd := by apply probDist_eq_of_pmf_eq''; intro y; rfl
    rw [hsw_eq, ← hsnd]
    exact le_trans (slepianWolfErrorExponent_le_siErrorExponent (swapDist P) (fun y x => hpos x y) hR₂0 hR₂lt)
      (thm6b_one_sided_transfer (swapDist P) (fun y x => hpos x y) hR₂0 hR₂lt Q_Y hHQY U_Y (fun r hr _ => hUY_ub r hr) hUY_cont)

/-! ### Theorem 6(a): Generalized Constant-Composition Straight-Line Bound (Appendix A) -/

/-- Uniform channel `V₀(y | x) = 1 / |Y|`. -/
noncomputable def uniformDMC [Nonempty Y] : DMC X Y where
  trans := fun _ _ => 1 / (Fintype.card Y : ℝ)
  nonneg := fun _ _ => by positivity
  sum_one := fun _ => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Convex combination `(1 - θ) V₁ + θ V₂` of two DMCs. -/
noncomputable def mixDMC (V₁ V₂ : DMC X Y) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : DMC X Y where
  trans := fun x y => (1 - θ) * V₁.trans x y + θ * V₂.trans x y
  nonneg := fun x y => add_nonneg (mul_nonneg (by linarith) (V₁.nonneg x y)) (mul_nonneg h0 (V₂.nonneg x y))
  sum_one := fun x => by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, V₁.sum_one x, V₂.sum_one x]; ring

/-- Convexity of mutual information in the channel `V` for fixed input `Q`:
    `I(Q, (1 - θ) V₁ + θ V₂) ≤ (1 - θ) I(Q, V₁) + θ I(Q, V₂)`. -/
lemma dmc_mutualInfo_convex [Nonempty Y] (Q : ProbDist X) (V₁ V₂ : DMC X Y)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (mixDMC V₁ V₂ θ h0 h1).mutualInfo Q ≤ (1 - θ) * V₁.mutualInfo Q + θ * V₂.mutualInfo Q := by
  -- Use `I(Q, V) = ∑ x, Q(x) D(V(·|x) ‖ Q V)` and log-sum inequality `a log(a/b) + c log(c/d) ≥ (a+c) log((a+c)/(b+d))`
  let V := mixDMC V₁ V₂ θ h0 h1
  let P₁ : ProbDist Y := (V₁.joint Q).snd
  let P₂ : ProbDist Y := (V₂.joint Q).snd
  let P : ProbDist Y := (V.joint Q).snd
  have hP_eq : ∀ y : Y, P.pmf y = (1 - θ) * P₁.pmf y + θ * P₂.pmf y := fun y => by
    dsimp [P, P₁, P₂, ProbDist.snd, DMC.joint, mixDMC, V]
    calc ∑ a : X, Q.pmf a * ((1 - θ) * V₁.trans a y + θ * V₂.trans a y)
        = ∑ a : X, ((1 - θ) * (Q.pmf a * V₁.trans a y) + θ * (Q.pmf a * V₂.trans a y)) :=
          Finset.sum_congr rfl fun a _ => by ring
      _ = (1 - θ) * (∑ a : X, Q.pmf a * V₁.trans a y) + θ * (∑ a : X, Q.pmf a * V₂.trans a y) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Pointwise log-sum inequality for nonnegative reals `a, b, c, d`:
  -- `(a + c) log₂((a + c) / (b + d)) ≤ a log₂(a / b) + c log₂(c / d)` (with `0 log₂ 0 = 0`, `a = 0` when `b = 0`).
  have hlogsum : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      (b = 0 → a = 0) → (d = 0 → c = 0) →
      (if a + c = 0 then 0 else (a + c) * log2 ((a + c) / (b + d))) ≤
        (if a = 0 then 0 else a * log2 (a / b)) + (if c = 0 then 0 else c * log2 (c / d)) := by
    intro a b c d ha hb hc hd hab hcd
    by_cases ha0 : a = 0
    · by_cases hc0 : c = 0
      · simp [ha0, hc0]
      · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        have hd_pos : 0 < d := lt_of_le_of_ne hd (fun h => hc0 (hcd h.symm))
        simp only [ha0, zero_add, ↓reduceIte, if_neg hc0]
        refine mul_le_mul_of_nonneg_left (log2_le_log2 (div_pos hc_pos (by linarith)) ?_) hc_pos.le
        exact div_le_div_of_nonneg_left hc_pos.le hd_pos (by linarith)
    · by_cases hc0 : c = 0
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (fun h => ha0 (hab h.symm))
        simp only [hc0, add_zero, ↓reduceIte, if_neg ha0]
        refine mul_le_mul_of_nonneg_left (log2_le_log2 (div_pos ha_pos (by linarith)) ?_) ha_pos.le
        exact div_le_div_of_nonneg_left ha_pos.le hb_pos (by linarith)
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (fun h => ha0 (hab h.symm))
        have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        have hd_pos : 0 < d := lt_of_le_of_ne hd (fun h => hc0 (hcd h.symm))
        have hac_pos : 0 < a + c := by linarith
        have hbd_pos : 0 < b + d := by linarith
        simp only [if_neg hac_pos.ne', if_neg ha0, if_neg hc0]
        -- Use `ln x ≤ x - 1` on `x = (b / a) * ((a + c) / (b + d))` and `y = (d / c) * ((a + c) / (b + d))`!
        have hx : Real.log ((b / a) * ((a + c) / (b + d))) ≤ (b / a) * ((a + c) / (b + d)) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have hy : Real.log ((d / c) * ((a + c) / (b + d))) ≤ (d / c) * ((a + c) / (b + d)) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have hsum_ln : a * Real.log ((b / a) * ((a + c) / (b + d))) + c * Real.log ((d / c) * ((a + c) / (b + d))) ≤ 0 := by
          have h1 := mul_le_mul_of_nonneg_left hx ha_pos.le
          have h2 := mul_le_mul_of_nonneg_left hy hc_pos.le
          have hcancel : a * ((b / a) * ((a + c) / (b + d)) - 1) + c * ((d / c) * ((a + c) / (b + d)) - 1) = 0 := by
            field_simp [ha_pos.ne', hc_pos.ne', hbd_pos.ne']; ring
          linarith
        have hln_a : Real.log ((b / a) * ((a + c) / (b + d))) = Real.log ((a + c) / (b + d)) - Real.log (a / b) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_div hb_pos.ne' ha_pos.ne',
            Real.log_div ha_pos.ne' hb_pos.ne']; ring
        have hln_c : Real.log ((d / c) * ((a + c) / (b + d))) = Real.log ((a + c) / (b + d)) - Real.log (c / d) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_div hd_pos.ne' hc_pos.ne',
            Real.log_div hc_pos.ne' hd_pos.ne']; ring
        rw [hln_a, hln_c] at hsum_ln
        unfold log2
        have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hdiv : ((a + c) * Real.log ((a + c) / (b + d))) / Real.log 2 ≤
            (a * Real.log (a / b) + c * Real.log (c / d)) / Real.log 2 :=
          div_le_div_of_nonneg_right (by linarith) hln2_pos.le
        linarith [show (a + c) * (Real.log ((a + c) / (b + d)) / Real.log 2) =
          ((a + c) * Real.log ((a + c) / (b + d))) / Real.log 2 by ring,
          show a * (Real.log (a / b) / Real.log 2) + c * (Real.log (c / d) / Real.log 2) =
          (a * Real.log (a / b) + c * Real.log (c / d)) / Real.log 2 by ring]
  -- Rewrite `DMC.mutualInfo` as `∑ x, ∑ y, if Q(x)*V(y|x) = 0 then 0 else Q(x)*V(y|x) * log₂(V(y|x) / (Q V)(y))`
  have hmi_eq : ∀ W' : DMC X Y, W'.mutualInfo Q =
      ∑ x : X, ∑ y : Y, if Q.pmf x * W'.trans x y = 0 then 0
        else Q.pmf x * W'.trans x y * log2 ((Q.pmf x * W'.trans x y) / (Q.pmf x * (W'.joint Q).snd.pmf y)) := fun W' => by
    unfold DMC.mutualInfo mutualInfo
    have hfst : (W'.joint Q).fst = Q := by
      apply probDist_eq_of_pmf_eq''; intro x; dsimp [ProbDist.fst, DMC.joint]; rw [← Finset.mul_sum, W'.sum_one x, mul_one]
    rw [hfst, shannonEntropy_eq_neg_ite_st, shannonEntropy_eq_neg_ite_st, shannonEntropy_eq_neg_ite_st]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ x : X, ∀ y : Y,
        (if Q.pmf x * W'.trans x y = 0 then 0
          else Q.pmf x * W'.trans x y * log2 ((Q.pmf x * W'.trans x y) / (Q.pmf x * (W'.joint Q).snd.pmf y))) =
        (if Q.pmf x * W'.trans x y = 0 then 0 else Q.pmf x * W'.trans x y * log2 (Q.pmf x * W'.trans x y)) -
        (if Q.pmf x = 0 then 0 else Q.pmf x * W'.trans x y * log2 (Q.pmf x)) -
        (if (W'.joint Q).snd.pmf y = 0 then 0 else Q.pmf x * W'.trans x y * log2 ((W'.joint Q).snd.pmf y)) := fun x y => by
      by_cases hxy : Q.pmf x * W'.trans x y = 0
      · simp [hxy]
      · have hxy_pos : 0 < Q.pmf x * W'.trans x y := lt_of_le_of_ne (mul_nonneg (Q.nonneg x) (W'.nonneg x y)) (Ne.symm hxy)
        have hx_pos : 0 < Q.pmf x := lt_of_le_of_ne (Q.nonneg x) (fun h => hxy (by rw [← h, zero_mul]))
        have hy_pos : 0 < (W'.joint Q).snd.pmf y := lt_of_lt_of_le hxy_pos
          (Finset.single_le_sum (f := fun a => Q.pmf a * W'.trans a y) (fun a _ => mul_nonneg (Q.nonneg a) (W'.nonneg a y)) (Finset.mem_univ x))
        simp only [if_neg hxy, if_neg hx_pos.ne', if_neg hy_pos.ne']
        rw [log2_div hxy_pos (mul_pos hx_pos hy_pos), log2_mul hx_pos hy_pos]; ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hS1 : (∑ x : X, ∑ y : Y, if Q.pmf x = 0 then 0 else Q.pmf x * W'.trans x y * log2 (Q.pmf x)) =
        ∑ x : X, if Q.pmf x = 0 then 0 else Q.pmf x * log2 (Q.pmf x) :=
      Finset.sum_congr rfl fun x _ => by
        by_cases hx : Q.pmf x = 0
        · simp [hx]
        · simp only [if_neg hx, ← Finset.sum_mul, ← Finset.mul_sum, W'.sum_one x, mul_one]
    have hS2 : (∑ x : X, ∑ y : Y, if (W'.joint Q).snd.pmf y = 0 then 0 else Q.pmf x * W'.trans x y * log2 ((W'.joint Q).snd.pmf y)) =
        ∑ y : Y, if (W'.joint Q).snd.pmf y = 0 then 0 else (W'.joint Q).snd.pmf y * log2 ((W'.joint Q).snd.pmf y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : (W'.joint Q).snd.pmf y = 0
      · simp [hy]
      · simp only [if_neg hy, ← Finset.sum_mul]; rfl
    have hJ_pmf : ∀ x y, (W'.joint Q).pmf (x, y) = Q.pmf x * W'.trans x y := fun _ _ => rfl
    simp_rw [hJ_pmf]
    rw [hS1, hS2]; ring
  rw [hmi_eq V, hmi_eq V₁, hmi_eq V₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have h1 := hlogsum ((1 - θ) * (Q.pmf x * V₁.trans x y)) ((1 - θ) * (Q.pmf x * P₁.pmf y))
    (θ * (Q.pmf x * V₂.trans x y)) (θ * (Q.pmf x * P₂.pmf y))
    (by positivity [Q.nonneg x, V₁.nonneg x y, show 0 ≤ 1 - θ by linarith])
    (by positivity [Q.nonneg x, P₁.nonneg y, show 0 ≤ 1 - θ by linarith])
    (by positivity [Q.nonneg x, V₂.nonneg x y])
    (by positivity [Q.nonneg x, P₂.nonneg y])
    (fun hb => by
      rcases mul_eq_zero.mp hb with h1' | h2'
      · simp [h1']
      · rcases mul_eq_zero.mp h2' with hx0 | hp0
        · simp [hx0]
        · have hle : Q.pmf x * V₁.trans x y ≤ P₁.pmf y :=
            Finset.single_le_sum (f := fun a => Q.pmf a * V₁.trans a y) (fun a _ => mul_nonneg (Q.nonneg a) (V₁.nonneg a y)) (Finset.mem_univ x)
          have h0' : Q.pmf x * V₁.trans x y = 0 := le_antisymm (hp0 ▸ hle) (mul_nonneg (Q.nonneg x) (V₁.nonneg x y))
          simp [h0'])
    (fun hd => by
      rcases mul_eq_zero.mp hd with h1' | h2'
      · simp [h1']
      · rcases mul_eq_zero.mp h2' with hx0 | hp0
        · simp [hx0]
        · have hle : Q.pmf x * V₂.trans x y ≤ P₂.pmf y :=
            Finset.single_le_sum (f := fun a => Q.pmf a * V₂.trans a y) (fun a _ => mul_nonneg (Q.nonneg a) (V₂.nonneg a y)) (Finset.mem_univ x)
          have h0' : Q.pmf x * V₂.trans x y = 0 := le_antisymm (hp0 ▸ hle) (mul_nonneg (Q.nonneg x) (V₂.nonneg x y))
          simp [h0'])
  have hsum_num : (1 - θ) * (Q.pmf x * V₁.trans x y) + θ * (Q.pmf x * V₂.trans x y) = Q.pmf x * V.trans x y := by
    dsimp [V, mixDMC]; ring
  have hsum_den : (1 - θ) * (Q.pmf x * P₁.pmf y) + θ * (Q.pmf x * P₂.pmf y) = Q.pmf x * P.pmf y := by
    rw [hP_eq y]; ring
  have hterm1 : (if (1 - θ) * (Q.pmf x * V₁.trans x y) = 0 then 0
      else (1 - θ) * (Q.pmf x * V₁.trans x y) * log2 (((1 - θ) * (Q.pmf x * V₁.trans x y)) / ((1 - θ) * (Q.pmf x * P₁.pmf y)))) =
      (1 - θ) * (if Q.pmf x * V₁.trans x y = 0 then 0
        else Q.pmf x * V₁.trans x y * log2 ((Q.pmf x * V₁.trans x y) / (Q.pmf x * P₁.pmf y))) := by
    by_cases hθ1 : 1 - θ = 0
    · simp [hθ1]
    · by_cases hxy : Q.pmf x * V₁.trans x y = 0
      · simp [hxy]
      · rw [if_neg (mul_ne_zero hθ1 hxy), if_neg hxy, mul_div_mul_left _ _ hθ1]; ring
  have hterm2 : (if θ * (Q.pmf x * V₂.trans x y) = 0 then 0
      else θ * (Q.pmf x * V₂.trans x y) * log2 ((θ * (Q.pmf x * V₂.trans x y)) / (θ * (Q.pmf x * P₂.pmf y)))) =
      θ * (if Q.pmf x * V₂.trans x y = 0 then 0
        else Q.pmf x * V₂.trans x y * log2 ((Q.pmf x * V₂.trans x y) / (Q.pmf x * P₂.pmf y))) := by
    by_cases hθ0 : θ = 0
    · simp [hθ0]
    · by_cases hxy : Q.pmf x * V₂.trans x y = 0
      · simp [hxy]
      · rw [if_neg (mul_ne_zero hθ0 hxy), if_neg hxy, mul_div_mul_left _ _ hθ0]; ring
  rw [hsum_num, hsum_den, hterm1, hterm2] at h1
  exact h1

/-- Uniform channel has zero mutual information: `(uniformDMC : DMC X Y).mutualInfo Q = 0`. -/
lemma uniformDMC_mutualInfo [Nonempty Y] (Q : ProbDist X) :
    (uniformDMC : DMC X Y).mutualInfo Q = 0 := by
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hjoint : (uniformDMC : DMC X Y).joint Q = ProbDist.prod Q ProbDist.uniform := by
    apply probDist_eq_of_pmf_eq''; rintro ⟨x, y⟩; rfl
  unfold DMC.mutualInfo mutualInfo
  have hfst : ((uniformDMC : DMC X Y).joint Q).fst = Q := by
    apply probDist_eq_of_pmf_eq''; intro x; dsimp [ProbDist.fst, DMC.joint, uniformDMC]
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one_div_cancel hYpos.ne', mul_one]
  have hsnd : ((uniformDMC : DMC X Y).joint Q).snd = ProbDist.uniform := by
    apply probDist_eq_of_pmf_eq''; intro y; dsimp [ProbDist.snd, DMC.joint, uniformDMC, ProbDist.uniform]
    rw [← Finset.sum_mul, Q.sum_one, one_mul]
  rw [hfst, hsnd, hjoint, shannonEntropy_prod]; ring

/-- Joint upper semicontinuity / strict-feasibility perturbation of `ccSpherePackingExp W Q r₂`
    for `r₂ > 0`: for any `ε > 0`, there exist a channel `V : DMC X Y` and `δ > 0` such that
    for EVERY `Q' : ProbDist X` with `∑ x, |Q'.pmf x - Q.pmf x| ≤ δ`, we have
    `V.mutualInfo Q' < r₂ - δ` and `condKLDivergence V W Q' < ccSpherePackingExp W Q r₂ + ε`. -/
lemma exists_strict_feasible_channel [Nonempty X] [Nonempty Y]
    (W : DMC X Y) (hWpos : ∀ x y, 0 < W.trans x y)
    (Q : ProbDist X) {r₂ : ℝ} (hr₂ : 0 < r₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : DMC X Y) (δ : ℝ), 0 < δ ∧
      ∀ Q' : ProbDist X, (∑ x : X, |Q'.pmf x - Q.pmf x|) ≤ δ →
        V.mutualInfo Q' < r₂ - δ ∧ condKLDivergence V W Q' < ccSpherePackingExp W Q r₂ + ε := by
  have hne : {v : ℝ | ∃ V : DMC X Y, V.mutualInfo Q ≤ r₂ ∧ v = condKLDivergence V W Q}.Nonempty :=
    ⟨condKLDivergence uniformDMC W Q, uniformDMC, by rw [uniformDMC_mutualInfo]; exact hr₂.le, rfl⟩
  have hlt_inf : ccSpherePackingExp W Q r₂ < ccSpherePackingExp W Q r₂ + ε / 2 := by linarith
  obtain ⟨_, ⟨Vstar, hVstar_mi, rfl⟩, hVstar_kl⟩ := exists_lt_of_csInf_lt hne hlt_inf
  -- Continuity of `θ ↦ condKLDivergence (mixDMC Vstar uniformDMC θ ...) W Q` at `θ = 0`
  have hcont_xlogx : Continuous (fun r : ℝ => if r = 0 then 0 else r * log2 r) := by
    have hmul : Continuous (fun r : ℝ => r * Real.log r / Real.log 2) :=
      Real.continuous_mul_log.div_const (Real.log 2)
    refine hmul.congr fun r => by by_cases hr : r = 0 <;> simp [hr, log2, mul_div_assoc]
  have hcont_theta : Continuous (fun θ : ℝ => ∑ x : X, Q.pmf x * ∑ y : Y,
      ((if (1 - θ) * Vstar.trans x y + θ * (1 / (Fintype.card Y : ℝ)) = 0 then 0
        else ((1 - θ) * Vstar.trans x y + θ * (1 / (Fintype.card Y : ℝ))) *
          log2 ((1 - θ) * Vstar.trans x y + θ * (1 / (Fintype.card Y : ℝ)))) -
       ((1 - θ) * Vstar.trans x y + θ * (1 / (Fintype.card Y : ℝ))) * log2 (W.trans x y))) := by
    refine continuous_sum_finset_st _ _ fun x _ => continuous_const.mul (continuous_sum_finset_st _ _ fun y _ => ?_)
    have hlin : Continuous (fun θ : ℝ => (1 - θ) * Vstar.trans x y + θ * (1 / (Fintype.card Y : ℝ))) :=
      ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
    exact (hcont_xlogx.comp hlin).sub (hlin.mul continuous_const)
  have hkl_val : ∀ (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1),
      condKLDivergence (mixDMC Vstar uniformDMC θ h0 h1) W Q =
      ∑ x : X, Q.pmf x * ∑ y : Y,
        ((if (1 - θ) * Vstar.trans x y + θ * (1 / (Fintype.card Y : ℝ)) = 0 then 0
          else ((1 - θ) * Vstar.trans x y + θ * (1 / (Fintype.card Y : ℝ))) *
            log2 ((1 - θ) * Vstar.trans x y + θ * (1 / (Fintype.card Y : ℝ)))) -
         ((1 - θ) * Vstar.trans x y + θ * (1 / (Fintype.card Y : ℝ))) * log2 (W.trans x y)) := fun θ h0 h1 => by
    unfold condKLDivergence klDivergence dmcRow mixDMC uniformDMC
    refine Finset.sum_congr rfl fun x _ => congrArg (Q.pmf x * ·) (Finset.sum_congr rfl fun y _ => ?_)
    set p := (1 - θ) * Vstar.trans x y + θ * (1 / (Fintype.card Y : ℝ))
    have hp_nn : 0 ≤ p := add_nonneg (mul_nonneg (by linarith) (Vstar.nonneg x y)) (mul_nonneg h0 (by positivity))
    by_cases hp : p = 0
    · dsimp; rw [if_pos hp.le, if_pos hp, hp]; ring
    · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp)
      dsimp; rw [if_neg (not_le.mpr hp_pos), if_neg hp, log2_div hp_pos (hWpos x y)]; ring
  have hval0 : (∑ x : X, Q.pmf x * ∑ y : Y,
      ((if (1 - (0 : ℝ)) * Vstar.trans x y + (0 : ℝ) * (1 / (Fintype.card Y : ℝ)) = 0 then 0
        else ((1 - (0 : ℝ)) * Vstar.trans x y + (0 : ℝ) * (1 / (Fintype.card Y : ℝ))) *
          log2 ((1 - (0 : ℝ)) * Vstar.trans x y + (0 : ℝ) * (1 / (Fintype.card Y : ℝ)))) -
       ((1 - (0 : ℝ)) * Vstar.trans x y + (0 : ℝ) * (1 / (Fintype.card Y : ℝ))) * log2 (W.trans x y))) =
      condKLDivergence Vstar W Q := by
    have := hkl_val 0 le_rfl zero_le_one
    have hV0 : mixDMC Vstar uniformDMC 0 le_rfl zero_le_one = Vstar := by
      apply dmc_eq_of_trans_eq; intro x y; dsimp [mixDMC]; ring
    rw [hV0] at this; exact this.symm
  obtain ⟨ηθ, hηθ_pos, hηθ_spec⟩ := Metric.continuousAt_iff.mp hcont_theta.continuousAt (ε / 4) (by linarith)
  set θ := min (1 / 2 : ℝ) (ηθ / 2)
  have hθ0 : 0 < θ := lt_min (by norm_num) (by linarith)
  have hθ1 : θ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  let V := mixDMC Vstar uniformDMC θ hθ0.le hθ1
  have hV_mi : V.mutualInfo Q < r₂ := by
    have hconv := dmc_mutualInfo_convex Q Vstar uniformDMC hθ0.le hθ1
    rw [uniformDMC_mutualInfo, mul_zero, add_zero] at hconv
    nlinarith [hVstar_mi, hθ0, hr₂]
  have hV_kl : condKLDivergence V W Q < ccSpherePackingExp W Q r₂ + 3 * ε / 4 := by
    have hdist : dist θ 0 < ηθ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ0]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have h1 := hηθ_spec hdist
    rw [← hkl_val θ hθ0.le hθ1, hval0, Real.dist_eq, abs_lt] at h1
    linarith
  -- Continuity of `q ↦ (V.mutualInfo q, condKLDivergence V W q)` in `q : X → ℝ` at `Q.pmf`
  have hcont_mi : Continuous (fun q : X → ℝ =>
      (-(∑ y : Y, (if (∑ x : X, q x * V.trans x y) = 0 then 0 else (∑ x : X, q x * V.trans x y) * log2 (∑ x : X, q x * V.trans x y)))) -
      (-(∑ x : X, q x * ∑ y : Y, (if V.trans x y = 0 then 0 else V.trans x y * log2 (V.trans x y))))) := by
    have h1 : Continuous (fun q : X → ℝ => ∑ y : Y, (if (∑ x : X, q x * V.trans x y) = 0 then 0
        else (∑ x : X, q x * V.trans x y) * log2 (∑ x : X, q x * V.trans x y))) :=
      continuous_sum_finset_st _ _ fun y _ => hcont_xlogx.comp (continuous_sum_finset_st _ _ fun x _ => (continuous_apply x).mul continuous_const)
    have h2 : Continuous (fun q : X → ℝ => ∑ x : X, q x * ∑ y : Y, (if V.trans x y = 0 then 0 else V.trans x y * log2 (V.trans x y))) :=
      continuous_sum_finset_st _ _ fun x _ => (continuous_apply x).mul continuous_const
    exact h1.neg.sub h2.neg
  have hmi_formula : ∀ q : ProbDist X, V.mutualInfo q =
      (-(∑ y : Y, (if (∑ x : X, q.pmf x * V.trans x y) = 0 then 0 else (∑ x : X, q.pmf x * V.trans x y) * log2 (∑ x : X, q.pmf x * V.trans x y)))) -
      (-(∑ x : X, q.pmf x * ∑ y : Y, (if V.trans x y = 0 then 0 else V.trans x y * log2 (V.trans x y)))) := fun q => by
    unfold DMC.mutualInfo mutualInfo
    have hfst : (V.joint q).fst = q := by
      apply probDist_eq_of_pmf_eq''; intro x; dsimp [ProbDist.fst, DMC.joint]; rw [← Finset.mul_sum, V.sum_one x, mul_one]
    rw [hfst, shannonEntropy_eq_neg_ite_st, shannonEntropy_eq_neg_ite_st, shannonEntropy_eq_neg_ite_st, Fintype.sum_prod_type]
    have hsplit : ∑ x : X, ∑ y : Y, (if q.pmf x * V.trans x y = 0 then 0 else q.pmf x * V.trans x y * log2 (q.pmf x * V.trans x y)) =
        (∑ x : X, if q.pmf x = 0 then 0 else q.pmf x * log2 (q.pmf x)) +
        ∑ x : X, q.pmf x * ∑ y : Y, (if V.trans x y = 0 then 0 else V.trans x y * log2 (V.trans x y)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : q.pmf x = 0
      · simp [hx]
      · have hx_pos : 0 < q.pmf x := lt_of_le_of_ne (q.nonneg x) (Ne.symm hx)
        rw [if_neg hx, Finset.mul_sum]
        have hterm : ∀ y : Y, (if q.pmf x * V.trans x y = 0 then 0 else q.pmf x * V.trans x y * log2 (q.pmf x * V.trans x y)) =
            q.pmf x * V.trans x y * log2 (q.pmf x) + q.pmf x * (if V.trans x y = 0 then 0 else V.trans x y * log2 (V.trans x y)) := fun y => by
          by_cases hv : V.trans x y = 0
          · simp [hv]
          · have hv_pos : 0 < V.trans x y := lt_of_le_of_ne (V.nonneg x y) (Ne.symm hv)
            rw [if_neg (mul_ne_zero hx hv), if_neg hv, log2_mul hx_pos hv_pos]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, V.sum_one x, mul_one]
    have hjoint_eq : (∑ x : X, ∑ y : Y, if (V.joint q).pmf (x, y) = 0 then 0 else (V.joint q).pmf (x, y) * log2 ((V.joint q).pmf (x, y))) =
        (∑ x : X, if q.pmf x = 0 then 0 else q.pmf x * log2 (q.pmf x)) +
        ∑ x : X, q.pmf x * ∑ y : Y, (if V.trans x y = 0 then 0 else V.trans x y * log2 (V.trans x y)) := hsplit
    rw [hjoint_eq]; dsimp [ProbDist.snd, DMC.joint]; ring
  have hcont_kl : Continuous (fun q : X → ℝ => ∑ x : X, q x * klDivergence (dmcRow V x) (dmcRow W x)) :=
    continuous_sum_finset_st _ _ fun x _ => (continuous_apply x).mul continuous_const
  set gap_r := (r₂ - V.mutualInfo Q) / 2
  have hgap_r : 0 < gap_r := by dsimp [gap_r]; linarith
  obtain ⟨δ₁, hδ₁, hspec₁⟩ := Metric.continuousAt_iff.mp hcont_mi.continuousAt (gap_r / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, hspec₂⟩ := Metric.continuousAt_iff.mp hcont_kl.continuousAt (ε / 4) (by linarith)
  set δ := min (min (δ₁ / 2) (δ₂ / 2)) (gap_r / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  refine ⟨V, δ, hδ_pos, fun Q' hQ' => ?_⟩
  have hdist_le : dist Q'.pmf Q.pmf ≤ δ := by
    rw [dist_pi_le_iff hδ_pos.le]
    intro x; rw [Real.dist_eq]
    exact le_trans (Finset.single_le_sum (f := fun a => |Q'.pmf a - Q.pmf a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)) hQ'
  have h1 := hspec₁ (lt_of_le_of_lt hdist_le (lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)))
  have h2 := hspec₂ (lt_of_le_of_lt hdist_le (lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)))
  rw [← hmi_formula Q', ← hmi_formula Q, Real.dist_eq, abs_lt] at h1
  rw [Real.dist_eq, abs_lt] at h2
  have hδ_le_gap : δ ≤ gap_r / 2 := min_le_right _ _
  exact ⟨by dsimp [gap_r] at *; linarith [h1.2], by unfold condKLDivergence at hV_kl ⊢; linarith [h2.2, hV_kl]⟩

/-- Constant-composition list sphere-packing lower bound (Appendix A Step 3):
    given any `M`-message code `enc : Fin M → Fin n → X` in `T_n(Q)` (`0 < M`), any list-of-`L`
    decoder `S : (Fin n → Y) → Finset (Fin M)` (`∀ y, (S y).card ≤ L`), and any channel `V : DMC X Y`,
    quantizing `Q × V` yields a joint type `J` with `|J(x, y) - Q(x) V(y|x)| ≤ 1 / n` such that
    whenever `(L / M) * (n + 1)^{|X||Y|} * 2^{n * I(J)} ≤ 1 / 2`, the average list error satisfies
    `(1 / 2) * (n + 1)^{-|X||Y|} * 2^{-n * D(J ‖ Q × W)} ≤ (1/M) ∑_m ∑_{y : m ∉ S y} W^n(y | enc m)`. -/
lemma cc_list_sphere_packing [Nonempty X] [Nonempty Y]
    (W : DMC X Y) (hWpos : ∀ x y, 0 < W.trans x y)
    {n M L : ℕ} (hn : 0 < n) (hM : 0 < M)
    (Q : ProbDist X) (hQ_mem : Q ∈ typesSet X hn)
    (enc : Fin M → Fin n → X) (henc : ∀ m : Fin M, enc m ∈ typeClass hn Q)
    (S : (Fin n → Y) → Finset (Fin M)) (hS_card : ∀ y, (S y).card ≤ L)
    (V : DMC X Y) :
    ∃ J : ProbDist (X × Y),
      J ∈ typesSet (X × Y) hn ∧ J.fst = Q ∧
      (∀ x y, |J.pmf (x, y) - Q.pmf x * V.trans x y| ≤ 1 / (n : ℝ)) ∧
      ((L : ℝ) / (M : ℝ) * ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) * (2 : ℝ) ^ ((n : ℝ) * mutualInfo J) ≤ 1 / 2 →
        (1 / 2 : ℝ) * (((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y))⁻¹ *
          (2 : ℝ) ^ (-(n : ℝ) * klDivergence J (W.joint Q)) ≤
          (∑ m : Fin M, ∑ y : Fin n → Y, if m ∉ S y then (W.power n).trans (enc m) y else 0) / (M : ℝ)) := by
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  -- Columnwise quantize `n * Q(x) * V(y|x)` to integers `N(y, x)` with `∑_y N(y, x) = n * Q(x)`
  let eY : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
  obtain ⟨x_rep, _, hx_rep⟩ := Finset.mem_image.mp hQ_mem
  let c_x : X → ℕ := fun x => (Finset.univ.filter fun i : Fin n => x_rep i = x).card
  have hcx_eq : ∀ x, (c_x x : ℝ) = (n : ℝ) * Q.pmf x := fun x => by
    have hpmf : (empiricalType hn x_rep).pmf x = (c_x x : ℝ) / (n : ℝ) := by
      dsimp [empiricalType, c_x]
      rw [card_filter_eq_typeCount x_rep x]
    rw [← hx_rep, hpmf]; field_simp [hn_pos_r.ne']
  obtain ⟨N, hN_col, hN_err⟩ := exists_quantized_joint_counts (K := Fintype.card Y) Fintype.card_pos
    (fun j x => (n : ℝ) * Q.pmf x * V.trans x (eY.symm j))
    (fun j x => mul_nonneg (mul_nonneg hn_pos_r.le (Q.nonneg x)) (V.nonneg x _))
    c_x
    (fun x => by
      simp_rw [← Finset.mul_sum]
      rw [Fintype.sum_equiv eY.symm _ (fun y => V.trans x y) (fun _ => rfl), V.sum_one x, mul_one, hcx_eq x])
  have hN_tot : ∑ x : X, ∑ y : Y, N (eY y) x = n := by
    have h1 : ∀ x, ∑ y : Y, N (eY y) x = c_x x := fun x => by
      rw [Fintype.sum_equiv eY _ (fun j => N j x) (fun _ => rfl)]; exact hN_col x
    simp_rw [h1]
    have hr : ((∑ x : X, c_x x : ℕ) : ℝ) = (n : ℝ) := by
      rw [Nat.cast_sum]; simp_rw [hcx_eq, ← Finset.mul_sum, Q.sum_one, mul_one]
    exact_mod_cast hr
  let J : ProbDist (X × Y) :=
    { pmf := fun p => (N (eY p.2) p.1 : ℝ) / (n : ℝ)
      nonneg := fun _ => by positivity
      sum_one := by
        rw [Fintype.sum_prod_type]
        have h1 : ∑ x : X, ∑ y : Y, (N (eY y) x : ℝ) / (n : ℝ) = (∑ x : X, ∑ y : Y, (N (eY y) x : ℝ)) / (n : ℝ) := by
          simp_rw [← Finset.sum_div]
        have h2 : (∑ x : X, ∑ y : Y, (N (eY y) x : ℝ)) = (n : ℝ) := by
          have : ∑ x : X, ∑ y : Y, (N (eY y) x : ℝ) = ((∑ x : X, ∑ y : Y, N (eY y) x : ℕ) : ℝ) := by
            push_cast; rfl
          rw [this]; exact_mod_cast hN_tot
        rw [h1, h2, div_self hn_pos_r.ne'] }
  have hJ_fst : J.fst = Q := by
    apply probDist_eq_of_pmf_eq''; intro x; unfold ProbDist.fst; dsimp [J]
    rw [← Finset.sum_div, ← Nat.cast_sum, Fintype.sum_equiv eY _ (fun j => N j x) (fun _ => rfl),
      hN_col x, hcx_eq x, mul_div_cancel_left₀ _ hn_pos_r.ne']
  have hJ_mem : J ∈ typesSet (X × Y) hn := by
    obtain ⟨z, hz⟩ := exists_seq_with_counts (n := n) (fun p : X × Y => N (eY p.2) p.1)
      (by rw [Fintype.sum_prod_type]; exact hN_tot)
    refine Finset.mem_image.mpr ⟨z, Finset.mem_univ z, ?_⟩
    apply probDist_eq_of_pmf_eq''; intro p; dsimp [empiricalType, J]; rw [hz p]
  have hJ_err : ∀ x y, |J.pmf (x, y) - Q.pmf x * V.trans x y| ≤ 1 / (n : ℝ) := fun x y => by
    dsimp [J]
    have h1 : (N (eY y) x : ℝ) / (n : ℝ) - Q.pmf x * V.trans x y =
        ((N (eY y) x : ℝ) - (n : ℝ) * Q.pmf x * V.trans x (eY.symm (eY y))) / (n : ℝ) := by
      rw [Equiv.symm_apply_apply]; field_simp [hn_pos_r.ne']
    rw [h1, abs_div, abs_of_pos hn_pos_r]
    exact div_le_div_of_nonneg_right (hN_err (eY y) x) hn_pos_r.le
  refine ⟨J, hJ_mem, hJ_fst, hJ_err, fun hsmall => ?_⟩
  -- Define conditional shell `F m = {y | emp(enc m, y) = J}`
  let F : Fin M → Finset (Fin n → Y) := fun m =>
    Finset.univ.filter fun y => empiricalType hn (fun i => (enc m i, y i)) = J
  have hF_card : ∀ m : Fin M, (typeClass hn J).card = (typeClass hn Q).card * (F m).card := fun m => by
    have hm' : enc m ∈ typeClass hn J.fst := by rw [hJ_fst]; exact henc m
    have h := card_typeClass_eq_mul_condFiber hn J (x₀ := enc m) hm'
    rwa [hJ_fst] at h
  have hF_pos : ∀ m : Fin M, 0 < (F m).card := fun m => by
    have hJpos : 0 < (typeClass hn J).card := by
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hJ_mem
      exact Finset.card_pos.mpr ⟨z, by simpa [typeClass] using hz⟩
    have h1 := hF_card m
    by_contra h0; push Not at h0; have : (F m).card = 0 := by omega
    rw [this, mul_zero] at h1; omega
  -- All `(F m).card` are equal to `cardF = (F ⟨0, hM⟩).card`
  set cardF := (F ⟨0, hM⟩).card
  have hF_eq : ∀ m : Fin M, (F m).card = cardF := fun m =>
    Nat.eq_of_mul_eq_mul_left (Finset.card_pos.mpr ⟨enc ⟨0, hM⟩, henc ⟨0, hM⟩⟩)
      ((hF_card m).symm.trans (hF_card ⟨0, hM⟩))
  -- Double-count `T_m = {y ∈ F m | m ∈ S y}`: `∑ m, |T_m| ≤ L * |typeClass J.snd|`
  have hTm_sum : ∑ m : Fin M, ((F m).filter fun y => m ∈ S y).card ≤ L * (typeClass hn J.snd).card := by
    have hsub : ∀ m : Fin M, ((F m).filter fun y => m ∈ S y) ⊆ (typeClass hn J.snd).filter fun y => m ∈ S y := fun m y hy => by
      have hyF := (Finset.mem_filter.mp hy).1
      have hmS := (Finset.mem_filter.mp hy).2
      have hJemp : empiricalType hn (fun i => (enc m i, y i)) = J := (Finset.mem_filter.mp hyF).2
      have hySnd : empiricalType hn y = J.snd := by rw [← hJemp, empiricalType_snd hn (enc m) y]
      exact Finset.mem_filter.mpr ⟨by simpa [typeClass] using hySnd, hmS⟩
    calc ∑ m : Fin M, ((F m).filter fun y => m ∈ S y).card
        ≤ ∑ m : Fin M, ((typeClass hn J.snd).filter fun y => m ∈ S y).card :=
          Finset.sum_le_sum fun m _ => Finset.card_le_card (hsub m)
      _ = ∑ y ∈ typeClass hn J.snd, (Finset.univ.filter fun m : Fin M => m ∈ S y).card := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ ≤ ∑ _y ∈ typeClass hn J.snd, L := Finset.sum_le_sum fun y _ => by
          have hsub2 : (Finset.univ.filter fun m : Fin M => m ∈ S y) ⊆ S y := fun m hm => (Finset.mem_filter.mp hm).2
          exact le_trans (Finset.card_le_card hsub2) (hS_card y)
      _ = L * (typeClass hn J.snd).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Average fraction of `F m` outside `S y` is `≥ 1 / 2`
  have hfrac_in : (∑ m : Fin M, (((F m).filter fun y => m ∈ S y).card : ℝ)) / ((M : ℝ) * (cardF : ℝ)) ≤ 1 / 2 := by
    have hcardF_pos : (0 : ℝ) < (cardF : ℝ) := Nat.cast_pos.mpr (hF_pos ⟨0, hM⟩)
    have hcardF_eq : (cardF : ℝ) = ((typeClass hn J).card : ℝ) / ((typeClass hn Q).card : ℝ) := by
      have h1 : ((typeClass hn J).card : ℝ) = ((typeClass hn Q).card : ℝ) * (cardF : ℝ) := by
        exact_mod_cast hF_card ⟨0, hM⟩
      have hQpos : (0 : ℝ) < ((typeClass hn Q).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨enc ⟨0, hM⟩, henc ⟨0, hM⟩⟩)
      rw [h1, mul_div_cancel_left₀ _ hQpos.ne']
    have hJ_ge := typeClass_card_ge hn hJ_mem
    rw [Fintype.card_prod] at hJ_ge
    calc (∑ m : Fin M, (((F m).filter fun y => m ∈ S y).card : ℝ)) / ((M : ℝ) * (cardF : ℝ))
        ≤ ((L : ℝ) * ((typeClass hn J.snd).card : ℝ)) / ((M : ℝ) * (cardF : ℝ)) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hTm_sum) (by positivity)
      _ = ((L : ℝ) / (M : ℝ)) * (((typeClass hn J.snd).card : ℝ) * ((typeClass hn Q).card : ℝ) / ((typeClass hn J).card : ℝ)) := by
          rw [hcardF_eq]; field_simp [hM_pos_r.ne', (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨enc ⟨0, hM⟩, henc ⟨0, hM⟩⟩)).ne']
      _ ≤ ((L : ℝ) / (M : ℝ)) * (((2 : ℝ) ^ ((n : ℝ) * shannonEntropy J.snd) * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy Q)) /
            ((((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy J))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div₀ (by positivity) (mul_le_mul (typeClass_card_le hn J.snd) (typeClass_card_le hn Q) (Nat.cast_nonneg _) (by positivity))
            (by positivity) hJ_ge
      _ = (L : ℝ) / (M : ℝ) * ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) * (2 : ℝ) ^ ((n : ℝ) * mutualInfo J) := by
          unfold mutualInfo; rw [hJ_fst]
          rw [← div_div, div_inv_eq_mul, ← Real.rpow_add two_pos, mul_div_right_comm, ← Real.rpow_sub two_pos]
          have hexp : (n : ℝ) * shannonEntropy J.snd + (n : ℝ) * shannonEntropy Q - (n : ℝ) * shannonEntropy J =
              (n : ℝ) * (shannonEntropy Q + shannonEntropy J.snd - shannonEntropy J) := by ring
          rw [hexp]; ring
      _ ≤ 1 / 2 := hsmall
  have hfrac_out : (1 / 2 : ℝ) * ((M : ℝ) * (cardF : ℝ)) ≤
      ∑ m : Fin M, (((F m).filter fun y => m ∉ S y).card : ℝ) := by
    have hcardF_pos : (0 : ℝ) < (cardF : ℝ) := Nat.cast_pos.mpr (hF_pos ⟨0, hM⟩)
    have hsum_part : ∑ m : Fin M, ((((F m).filter fun y => m ∈ S y).card : ℝ) +
        (((F m).filter fun y => m ∉ S y).card : ℝ)) = (M : ℝ) * (cardF : ℝ) := by
      have h1 : ∀ m : Fin M, (((F m).filter fun y => m ∈ S y).card : ℝ) +
          (((F m).filter fun y => m ∉ S y).card : ℝ) = (cardF : ℝ) := fun m => by
        rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not, hF_eq m]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_add_distrib] at hsum_part
    have h1 := (div_le_iff₀ (mul_pos hM_pos_r hcardF_pos)).mp hfrac_in
    linarith
  -- Every `y ∈ F m` has exact channel probability `(W.power n).trans (enc m) y = 2^(-n * (H(J) - H(Q) + D(J ‖ Q × W)))`
  have hW_prob : ∀ (m : Fin M), ∀ y ∈ F m,
      (W.power n).trans (enc m) y =
        (2 : ℝ) ^ (-(n : ℝ) * (shannonEntropy J - shannonEntropy Q + klDivergence J (W.joint Q))) := fun m y hy => by
    have hJemp : empiricalType hn (fun i => (enc m i, y i)) = J := (Finset.mem_filter.mp hy).2
    have hpos_w : 0 < (W.power n).trans (enc m) y := by
      dsimp [DMC.power]; exact Finset.prod_pos fun i _ => hWpos _ _
    rw [← two_rpow_log2 hpos_w]; congr 1
    dsimp [DMC.power]
    rw [log2_prod Finset.univ _ (fun i _ => hWpos _ _)]
    have hfib : ∑ i : Fin n, log2 (W.trans (enc m i) (y i)) =
        (n : ℝ) * ∑ p : X × Y, J.pmf p * log2 (W.trans p.1 p.2) := by
      have hf := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun i : Fin n => (enc m i, y i)) (fun _ _ => Finset.mem_univ _)
        (fun i => log2 (W.trans (enc m i) (y i)))
      rw [← hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨px, py⟩ _ => ?_
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => (enc m i, y i) = (px, py)), log2 (W.trans (enc m i) (y i)) =
          ((Finset.univ.filter (fun i : Fin n => (enc m i, y i) = (px, py))).card : ℝ) * log2 (W.trans px py) := by
        rw [Finset.sum_congr rfl (fun i hi => by
          have hp := (Finset.mem_filter.mp hi).2
          have hp1 : enc m i = px := congrArg Prod.fst hp
          have hp2 : y i = py := congrArg Prod.snd hp
          rw [hp1, hp2]),
          Finset.sum_const, nsmul_eq_mul]
      have hcnt : (Finset.univ.filter (fun i : Fin n => (enc m i, y i) = (px, py))).card =
          typeCount (fun i => (enc m i, y i)) (px, py) := card_filter_eq_typeCount _ (px, py) _
      have hpmf : (empiricalType hn (fun i => (enc m i, y i))).pmf (px, py) = (typeCount (fun i => (enc m i, y i)) (px, py) : ℝ) / (n : ℝ) := rfl
      rw [h1, hcnt, ← hJemp, hpmf]; field_simp [hn_pos_r.ne']
    have hkl_ident : shannonEntropy J - shannonEntropy Q + klDivergence J (W.joint Q) =
        -(∑ p : X × Y, J.pmf p * log2 (W.trans p.1 p.2)) := by
      rw [shannonEntropy_eq_neg_ite_st J, shannonEntropy_eq_neg_ite_st Q]
      unfold klDivergence DMC.joint
      have hterm : ∀ p : X × Y,
          (if J.pmf p ≤ 0 then 0 else J.pmf p * log2 (J.pmf p / (Q.pmf p.1 * W.trans p.1 p.2))) =
          (if J.pmf p = 0 then 0 else J.pmf p * log2 (J.pmf p)) -
          (if Q.pmf p.1 = 0 then 0 else J.pmf p * log2 (Q.pmf p.1)) -
          J.pmf p * log2 (W.trans p.1 p.2) := fun p => by
        by_cases hp : J.pmf p = 0
        · simp [hp]
        · have hp_pos : 0 < J.pmf p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hp)
          have hqx_pos : 0 < Q.pmf p.1 := by
            rw [← hJ_fst]; exact lt_of_lt_of_le hp_pos
              (Finset.single_le_sum (f := fun b => J.pmf (p.1, b)) (fun _ _ => J.nonneg _) (Finset.mem_univ p.2))
          rw [if_neg (not_le.mpr hp_pos), if_neg hp, if_neg hqx_pos.ne',
            log2_div hp_pos (mul_pos hqx_pos (hWpos p.1 p.2)), log2_mul hqx_pos (hWpos p.1 p.2)]
          ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hS1 : (∑ p : X × Y, if Q.pmf p.1 = 0 then 0 else J.pmf p * log2 (Q.pmf p.1)) =
          ∑ x : X, if Q.pmf x = 0 then 0 else Q.pmf x * log2 (Q.pmf x) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : Q.pmf x = 0
        · simp [hx]
        · simp only [if_neg hx, ← Finset.sum_mul]
          have : ∑ y : Y, J.pmf (x, y) = Q.pmf x := by rw [← hJ_fst]; rfl
          rw [this]
      rw [hS1]; ring
    rw [hfib, hkl_ident]; ring
  -- Lower-bound `(cardF : ℝ) ≥ (n + 1)^{-|X||Y|} * 2^{n * (H(J) - H(Q))}` and combine!
  have hcardF_ge : (((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y))⁻¹ *
      (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy J - shannonEntropy Q)) ≤ (cardF : ℝ) := by
    have hcardF_eq : (cardF : ℝ) = ((typeClass hn J).card : ℝ) / ((typeClass hn Q).card : ℝ) := by
      have h1 : ((typeClass hn J).card : ℝ) = ((typeClass hn Q).card : ℝ) * (cardF : ℝ) := by
        exact_mod_cast hF_card ⟨0, hM⟩
      have hQpos : (0 : ℝ) < ((typeClass hn Q).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨enc ⟨0, hM⟩, henc ⟨0, hM⟩⟩)
      rw [h1, mul_div_cancel_left₀ _ hQpos.ne']
    have hJ_ge := typeClass_card_ge hn hJ_mem
    rw [Fintype.card_prod] at hJ_ge
    rw [hcardF_eq]
    calc (((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy J - shannonEntropy Q))
        = ((((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy J)) /
          (2 : ℝ) ^ ((n : ℝ) * shannonEntropy Q) := by
          rw [mul_div_assoc, ← Real.rpow_sub two_pos]; congr 2; ring
      _ ≤ ((typeClass hn J).card : ℝ) / ((typeClass hn Q).card : ℝ) :=
          div_le_div₀ (by positivity) hJ_ge (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨enc ⟨0, hM⟩, henc ⟨0, hM⟩⟩))
            (typeClass_card_le hn Q)
  have hsum_ge : (∑ m : Fin M, (((F m).filter fun y => m ∉ S y).card : ℝ)) *
      (2 : ℝ) ^ (-(n : ℝ) * (shannonEntropy J - shannonEntropy Q + klDivergence J (W.joint Q))) ≤
      ∑ m : Fin M, ∑ y : Fin n → Y, if m ∉ S y then (W.power n).trans (enc m) y else 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    calc (((F m).filter fun y => m ∉ S y).card : ℝ) *
          (2 : ℝ) ^ (-(n : ℝ) * (shannonEntropy J - shannonEntropy Q + klDivergence J (W.joint Q)))
        = ∑ y ∈ (F m).filter (fun y => m ∉ S y), (W.power n).trans (enc m) y := by
          rw [Finset.sum_congr rfl (fun y hy => hW_prob m y (Finset.mem_filter.mp hy).1),
            Finset.sum_const, nsmul_eq_mul]
      _ = ∑ y ∈ (F m).filter (fun y => m ∉ S y), if m ∉ S y then (W.power n).trans (enc m) y else 0 :=
          Finset.sum_congr rfl fun y hy => (if_pos (Finset.mem_filter.mp hy).2).symm
      _ ≤ ∑ y : Fin n → Y, if m ∉ S y then (W.power n).trans (enc m) y else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun y => by
            by_cases hm : m ∉ S y
            · rw [if_pos hm]; exact (W.power n).nonneg _ _
            · rw [if_neg hm]
  calc (1 / 2 : ℝ) * (((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y))⁻¹ *
        (2 : ℝ) ^ (-(n : ℝ) * klDivergence J (W.joint Q))
      = (1 / 2 : ℝ) * ((((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y))⁻¹ *
          (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy J - shannonEntropy Q))) *
        (2 : ℝ) ^ (-(n : ℝ) * (shannonEntropy J - shannonEntropy Q + klDivergence J (W.joint Q))) := by
        have hpow : (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy J - shannonEntropy Q)) *
            (2 : ℝ) ^ (-(n : ℝ) * (shannonEntropy J - shannonEntropy Q + klDivergence J (W.joint Q))) =
            (2 : ℝ) ^ (-(n : ℝ) * klDivergence J (W.joint Q)) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        rw [← hpow]; ring
    _ ≤ (1 / 2 : ℝ) * (cardF : ℝ) *
        (2 : ℝ) ^ (-(n : ℝ) * (shannonEntropy J - shannonEntropy Q + klDivergence J (W.joint Q))) := by
        gcongr
    _ = ((1 / 2 : ℝ) * ((M : ℝ) * (cardF : ℝ)) *
          (2 : ℝ) ^ (-(n : ℝ) * (shannonEntropy J - shannonEntropy Q + klDivergence J (W.joint Q)))) / (M : ℝ) := by
        field_simp [hM_pos_r.ne']
    _ ≤ ((∑ m : Fin M, (((F m).filter fun y => m ∉ S y).card : ℝ)) *
          (2 : ℝ) ^ (-(n : ℝ) * (shannonEntropy J - shannonEntropy Q + klDivergence J (W.joint Q)))) / (M : ℝ) := by
        gcongr
    _ ≤ (∑ m : Fin M, ∑ y : Fin n → Y, if m ∉ S y then (W.power n).trans (enc m) y else 0) / (M : ℝ) :=
        div_le_div_of_nonneg_right hsum_ge hM_pos_r.le

/-- SGB slice-list inequality (Appendix A Step 2):
    given a code `(enc₁, enc₂, dec)` on `n₁ + n₂` coordinates with per-message error at most `p_max`,
    where `enc₂ m ∈ T_{n₂}(Q₂)` for all `m`, and any `L ≥ 1`, there exists a list-of-`L` decoder
    `S : (Fin n₁ → Y) → Finset (Fin M)` (`∀ y₁, (S y₁).card ≤ L`) such that
    `(1 / 2) * ccMinError W n₂ Q₂ (L + 1) * ((1 / M) ∑_m ∑_{y₁ : m ∉ S y₁} W^{n₁}(y₁ | enc₁ m)) ≤ p_max`. -/
lemma slice_list_inequality [Nonempty X] [Nonempty Y]
    (W : DMC X Y) {n₁ n₂ M L : ℕ} (hM : 0 < M)
    (Q₂ : ProbDist X)
    (enc₁ : Fin M → Fin n₁ → X) (enc₂ : Fin M → Fin n₂ → X)
    (henc₂ : ∀ m : Fin M, ∀ a : X, (typeCount (enc₂ m) a : ℝ) = (n₂ : ℝ) * Q₂.pmf a)
    (dec : (Fin n₁ → Y) × (Fin n₂ → Y) → Fin M)
    {p_max : ℝ}
    (herr : ∀ m : Fin M,
      ∑ y₁ : Fin n₁ → Y, ∑ y₂ : Fin n₂ → Y,
        (if dec (y₁, y₂) ≠ m then (W.power n₁).trans (enc₁ m) y₁ * (W.power n₂).trans (enc₂ m) y₂ else 0) ≤ p_max) :
    ∃ S : (Fin n₁ → Y) → Finset (Fin M),
      (∀ y₁, (S y₁).card ≤ L) ∧
      (1 / 2 : ℝ) * ccMinError W n₂ Q₂ (L + 1) *
        ((∑ m : Fin M, ∑ y₁ : Fin n₁ → Y, if m ∉ S y₁ then (W.power n₁).trans (enc₁ m) y₁ else 0) / (M : ℝ)) ≤ p_max := by
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set α_star := ccMinError W n₂ Q₂ (L + 1)
  have hα_nn : 0 ≤ α_star := by
    unfold α_star ccMinError
    exact Real.sInf_nonneg (by rintro _ ⟨_, _, _, rfl⟩; exact dmcAvgError_nonneg W n₂ (L + 1) _ _)
  by_cases hα0 : α_star = 0
  · refine ⟨fun _ => ∅, fun _ => by simp, ?_⟩
    rw [hα0, mul_zero, zero_mul]
    exact le_trans (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs; exact mul_nonneg ((W.power n₁).nonneg _ _) ((W.power n₂).nonneg _ _); exact le_rfl) (herr ⟨0, hM⟩)
  · have hα_pos : 0 < α_star := lt_of_le_of_ne hα_nn (Ne.symm hα0)
    set α := α_star / 2
    have hα_lt : α < α_star := by dsimp [α]; linarith
    let S : (Fin n₁ → Y) → Finset (Fin M) := fun y₁ =>
      Finset.univ.filter fun m : Fin M =>
        1 - α ≤ ∑ y₂ : Fin n₂ → Y, if dec (y₁, y₂) = m then (W.power n₂).trans (enc₂ m) y₂ else 0
    have hS_card : ∀ y₁, (S y₁).card ≤ L := fun y₁ => by
      by_contra hgt; push Not at hgt
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
      let eT : Fin (L + 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
      let enc' : Fin (L + 1) → Fin n₂ → X := fun i => enc₂ (eT i).val
      let dec' : (Fin n₂ → Y) → Fin (L + 1) := fun y₂ =>
        if h : dec (y₁, y₂) ∈ T then eT.symm ⟨dec (y₁, y₂), h⟩ else ⟨0, Nat.succ_pos L⟩
      have herr_each : ∀ i : Fin (L + 1),
          (∑ y₂ : Fin n₂ → Y, if dec' y₂ ≠ i then (W.power n₂).trans (enc' i) y₂ else 0) ≤ α := fun i => by
        have hmS : (eT i).val ∈ S y₁ := hT_sub (eT i).property
        have hcorr : 1 - α ≤ ∑ y₂ : Fin n₂ → Y, if dec (y₁, y₂) = (eT i).val then (W.power n₂).trans (enc' i) y₂ else 0 :=
          (Finset.mem_filter.mp hmS).2
        have hsum1 : ∑ y₂ : Fin n₂ → Y, (W.power n₂).trans (enc' i) y₂ = 1 := (W.power n₂).sum_one _
        have hcompl : (∑ y₂ : Fin n₂ → Y, if dec' y₂ ≠ i then (W.power n₂).trans (enc' i) y₂ else 0) ≤
            ∑ y₂ : Fin n₂ → Y, if dec (y₁, y₂) ≠ (eT i).val then (W.power n₂).trans (enc' i) y₂ else 0 := by
          refine Finset.sum_le_sum fun y₂ _ => ?_
          by_cases hdy : dec (y₁, y₂) = (eT i).val
          · have hmem : dec (y₁, y₂) ∈ T := hdy ▸ (eT i).property
            have hdec' : dec' y₂ = i := by
              dsimp [dec']; rw [dif_pos hmem]
              have : (⟨dec (y₁, y₂), hmem⟩ : T) = eT i := Subtype.ext hdy
              rw [this, Equiv.symm_apply_apply]
            simp [hdy, hdec']
          · rw [if_pos hdy]; split_ifs; exact le_rfl; exact (W.power n₂).nonneg _ _
        have hsplit : (∑ y₂ : Fin n₂ → Y, if dec (y₁, y₂) = (eT i).val then (W.power n₂).trans (enc' i) y₂ else 0) +
            (∑ y₂ : Fin n₂ → Y, if dec (y₁, y₂) ≠ (eT i).val then (W.power n₂).trans (enc' i) y₂ else 0) = 1 := by
          rw [← Finset.sum_add_distrib, ← hsum1]
          refine Finset.sum_congr rfl fun y₂ _ => by by_cases h : dec (y₁, y₂) = (eT i).val <;> simp [h]
        linarith
      have havg_le : dmcAvgError W n₂ (L + 1) enc' dec' ≤ α := by
        unfold dmcAvgError
        rw [if_neg (Nat.succ_ne_zero L), one_div_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos L))]
        calc _ ≤ ∑ _i : Fin (L + 1), α := Finset.sum_le_sum fun i _ => herr_each i
          _ = α * ((L + 1 : ℕ) : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      have hinf_le : α_star ≤ dmcAvgError W n₂ (L + 1) enc' dec' :=
        csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact dmcAvgError_nonneg W n₂ (L + 1) _ _⟩
          ⟨enc', dec', fun i => henc₂ (eT i).val, rfl⟩
      linarith
    refine ⟨S, hS_card, ?_⟩
    -- For each `m`, if `m ∉ S y₁`, then the slice error on `y₁` is `> α`
    have hmsg : ∀ m : Fin M,
        α * (∑ y₁ : Fin n₁ → Y, if m ∉ S y₁ then (W.power n₁).trans (enc₁ m) y₁ else 0) ≤ p_max := fun m => by
      refine le_trans ?_ (herr m)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y₁ _ => ?_
      by_cases hm : m ∈ S y₁
      · rw [if_neg (not_not.mpr hm), mul_zero]
        exact Finset.sum_nonneg fun y₂ _ => by split_ifs; exact mul_nonneg ((W.power n₁).nonneg _ _) ((W.power n₂).nonneg _ _); exact le_rfl
      · rw [if_pos hm]
        have hlt_corr : (∑ y₂ : Fin n₂ → Y, if dec (y₁, y₂) = m then (W.power n₂).trans (enc₂ m) y₂ else 0) < 1 - α := by
          by_contra hge; push Not at hge
          exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hge⟩)
        have hsum1 : ∑ y₂ : Fin n₂ → Y, (W.power n₂).trans (enc₂ m) y₂ = 1 := (W.power n₂).sum_one _
        have hsplit : (∑ y₂ : Fin n₂ → Y, if dec (y₁, y₂) = m then (W.power n₂).trans (enc₂ m) y₂ else 0) +
            (∑ y₂ : Fin n₂ → Y, if dec (y₁, y₂) ≠ m then (W.power n₂).trans (enc₂ m) y₂ else 0) = 1 := by
          rw [← Finset.sum_add_distrib, ← hsum1]
          refine Finset.sum_congr rfl fun y₂ _ => by by_cases h : dec (y₁, y₂) = m <;> simp [h]
        have herr2 : α ≤ ∑ y₂ : Fin n₂ → Y, if dec (y₁, y₂) ≠ m then (W.power n₂).trans (enc₂ m) y₂ else 0 := by linarith
        have hrew : (∑ y₂ : Fin n₂ → Y, if dec (y₁, y₂) ≠ m then (W.power n₁).trans (enc₁ m) y₁ * (W.power n₂).trans (enc₂ m) y₂ else 0) =
            (W.power n₁).trans (enc₁ m) y₁ * ∑ y₂ : Fin n₂ → Y, if dec (y₁, y₂) ≠ m then (W.power n₂).trans (enc₂ m) y₂ else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y₂ _ => by split_ifs <;> ring
        rw [hrew, mul_comm α]
        exact mul_le_mul_of_nonneg_left herr2 ((W.power n₁).nonneg _ _)
    have hsum_m : α * (∑ m : Fin M, ∑ y₁ : Fin n₁ → Y, if m ∉ S y₁ then (W.power n₁).trans (enc₁ m) y₁ else 0) ≤
        (M : ℝ) * p_max := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ _m : Fin M, p_max := Finset.sum_le_sum fun m _ => hmsg m
        _ = (M : ℝ) * p_max := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (1 / 2 : ℝ) * α_star = α by dsimp [α]; ring, mul_div_assoc']
    exact (div_le_iff₀ hM_pos_r).mpr (by linarith)

set_option maxHeartbeats 1600000 in
/-- **Theorem 6(a) (Generalized Constant-Composition Straight-Line Bound, Appendix A):**
    For any strictly positive `W : DMC X Y`, `Q : ProbDist X`, any `E_u : ProbDist X → ℝ → ℝ`
    upper-bounding `upperCCReliability W` on positive rates and upper semicontinuous at `(Q, r₁)`
    (i.e. `∀ ε > 0, ∃ δ > 0, ∀ Q' r', (∑ x, |Q' x - Q x|) ≤ δ → |r' - r₁| ≤ δ → E_u Q' r' ≤ E_u Q r₁ + ε`),
    and any `0 ≤ r₁ < r < r₂` with `λ = (r - r₁) / (r₂ - r₁)`:
    `upperCCReliability W Q r ≤ (1 - λ) * E_u Q r₁ + λ * ccSpherePackingExp W Q r₂`. -/
theorem thm6a_straight_line_bound [Nonempty X] [Nonempty Y]
    (W : DMC X Y) (hWpos : ∀ x y, 0 < W.trans x y)
    (Q : ProbDist X) (E_u : ProbDist X → ℝ → ℝ)
    (hEu_ub : ∀ Q' : ProbDist X, ∀ r' > 0, upperCCReliability W Q' r' ≤ E_u Q' r')
    {r₁ r r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (h1 : r₁ < r) (h2 : r < r₂)
    (hEu_usc : ∀ ε > 0, ∃ δ > 0, ∀ (Q' : ProbDist X) (r' : ℝ),
      (∑ x : X, |Q'.pmf x - Q.pmf x|) ≤ δ → |r' - r₁| ≤ δ → E_u Q' r' ≤ E_u Q r₁ + ε) :
    let lam := (r - r₁) / (r₂ - r₁)
    upperCCReliability W Q r ≤ (1 - lam) * E_u Q r₁ + lam * ccSpherePackingExp W Q r₂ := by
  intro lam
  have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
  have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hr₂_pos : 0 < r₂ := by linarith
  have h1lam : 0 < 1 - lam := by linarith
  have hr_eq : r = (1 - lam) * r₁ + lam * r₂ := by dsimp [lam]; field_simp [show r₂ - r₁ ≠ 0 by linarith]; ring
  unfold upperCCReliability
  by_cases hne : {E : ℝ | ∃ (Qn : ℕ → ProbDist X),
      (∀ x : X, Filter.Tendsto (fun n => (Qn n).pmf x) Filter.atTop (nhds (Q.pmf x))) ∧
      ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ hn : 0 < n,
        Qn n ∈ typesSet X hn ∧
        ccMinError W n (Qn n) (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε))}.Nonempty
  · refine csSup_le hne ?_
    rintro E ⟨Qn, hQn_lim, hE⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    -- Choose `V` and `δ_sp` from `exists_strict_feasible_channel`, and `δ_u` from `hEu_usc`
    obtain ⟨V, δ_sp, hδsp_pos, hV_spec⟩ := exists_strict_feasible_channel W hWpos Q hr₂_pos (ε := ε / 4) (by linarith)
    obtain ⟨δ_u, hδu_pos, hEu_spec⟩ := hEu_usc (ε / 4) (by linarith)
    -- Pick `η > 0` and `γ > 0` small enough for both `δ_sp` and `δ_u`
    set η := min (δ_sp / 4) (δ_u * (1 - lam) / (8 * lam + 8))
    have hη_pos : 0 < η := lt_min (by linarith) (div_pos (mul_pos hδu_pos h1lam) (by linarith))
    set γ := min (δ_u / 2) (lam * δ_sp / (4 * (1 - lam) + 4))
    have hγ_pos : 0 < γ := lt_min (by linarith) (div_pos (mul_pos hlam0 hδsp_pos) (by linarith))
    set ε_n := ε * (1 - lam) / 8
    have hεn_pos : 0 < ε_n := div_pos (mul_pos hε h1lam) (by norm_num)
    -- Construct a subsequence `n_k → ∞` with `Q_{1,k} → Q₁*` and `Q_{2,k} → Q₂*`
    have hstep_n : ∀ K₀ : ℕ, ∃ n ≥ K₀, ∃ (hn : 0 < n) (n₁ n₂ : ℕ),
        n₁ = Nat.floor (lam * (n : ℝ)) ∧ n₁ + n₂ = n ∧ ∃ (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
        (Q₁ Q₂ : ProbDist X),
          Q₁ ∈ typesSet X hn₁ ∧ Q₂ ∈ typesSet X hn₂ ∧
          (∑ x : X, |Q₁.pmf x - (Qn n).pmf x|) ≤ η ∧
          (∀ x : X, (n₁ : ℝ) * Q₁.pmf x + (n₂ : ℝ) * Q₂.pmf x = (n : ℝ) * (Qn n).pmf x) ∧
          ∃ (J : ProbDist (X × Y)),
            J ∈ typesSet (X × Y) hn₁ ∧ J.fst = Q₁ ∧
            (∀ x y, |J.pmf (x, y) - Q₁.pmf x * V.trans x y| ≤ 1 / (n₁ : ℝ)) ∧
            ((Nat.ceil ((2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ))) : ℝ) /
              ((Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) : ℝ) / (8 * ((n₁ : ℝ) + 1) ^ (Fintype.card X))) *
              ((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) * (2 : ℝ) ^ ((n₁ : ℝ) * mutualInfo J) ≤ 1 / 2 →
              (1 / 4 : ℝ) * ccMinError W n₂ Q₂ (Nat.ceil ((2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ))) + 1) *
                ((((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y))⁻¹ *
                  (2 : ℝ) ^ (-(n₁ : ℝ) * klDivergence J (W.joint Q₁))) ≤
                3 * (2 : ℝ) ^ (-(n : ℝ) * (E - ε_n))) := by
      intro K₀
      set N_min := max K₀ (max (Nat.ceil (4 * (Fintype.card X : ℝ) ^ 3 / (lam * η ^ 2)) + 10)
        (max (Nat.ceil (4 / lam) + 10) (Nat.ceil (4 / (1 - lam)) + 10)))
      obtain ⟨n, hn_ge, hn_pos, hQn_mem, hcc_le⟩ := hE ε_n hεn_pos N_min
      have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      set n₁ := Nat.floor (lam * (n : ℝ))
      set n₂ := n - n₁
      have hn₁_le : n₁ ≤ n := by
        have h1 : (n₁ : ℝ) ≤ lam * (n : ℝ) := Nat.floor_le (by positivity)
        have h2 : lam * (n : ℝ) ≤ (n : ℝ) := by nlinarith
        exact_mod_cast le_trans h1 h2
      have hn₁_pos : 0 < n₁ := by
        have hnat : Nat.ceil (4 / lam) ≤ n :=
          le_trans (Nat.le_add_right _ 10) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge)))
        have h1 : 4 / lam ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hnat)
        have h2 : 4 ≤ lam * (n : ℝ) := by linarith [(div_le_iff₀ hlam0).mp h1]
        have h3 : 3 < (n₁ : ℝ) := by linarith [Nat.lt_floor_add_one (lam * (n : ℝ))]
        have : 3 < n₁ := by exact_mod_cast h3
        omega
      have hn₂_pos : 0 < n₂ := by
        have hnat : Nat.ceil (4 / (1 - lam)) ≤ n :=
          le_trans (Nat.le_add_right _ 10) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge)))
        have h1 : 4 / (1 - lam) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hnat)
        have h2 : 4 ≤ (1 - lam) * (n : ℝ) := by linarith [(div_le_iff₀ h1lam).mp h1]
        have h3 : (n₁ : ℝ) ≤ lam * (n : ℝ) := Nat.floor_le (by positivity)
        have h4 : (4 : ℝ) ≤ (n : ℝ) - (n₁ : ℝ) := by linarith
        have : 4 ≤ n - n₁ := by rw [← Nat.cast_sub hn₁_le] at h4; exact_mod_cast h4
        omega
      set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))
      have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
      -- Pick a code `(enc, dec)` achieving `dmcAvgError ≤ 2 * 2^(-n * (E - ε / 8))` (wait: `≤ (3/2) * ...`!)
      obtain ⟨x_rep, _, hx_rep⟩ := Finset.mem_image.mp hQn_mem
      have hx_cnt : ∀ a : X, (typeCount x_rep a : ℝ) = (n : ℝ) * (Qn n).pmf a := fun a => by
        have hpmf : (empiricalType hn_pos x_rep).pmf a = (typeCount x_rep a : ℝ) / (n : ℝ) := rfl
        rw [← hx_rep, hpmf]; field_simp [hn_pos_r.ne']
      have hne_code : {e : ℝ | ∃ (enc : Fin M → Fin n → X) (dec : (Fin n → Y) → Fin M),
          (∀ m : Fin M, ∀ a : X, (typeCount (enc m) a : ℝ) = (n : ℝ) * (Qn n).pmf a) ∧
          e = dmcAvgError W n M enc dec}.Nonempty :=
        ⟨dmcAvgError W n M (fun _ => x_rep) (fun _ => ⟨0, hM_pos⟩), fun _ => x_rep, fun _ => ⟨0, hM_pos⟩, fun _ => hx_cnt, rfl⟩
      have hlt_pe : ccMinError W n (Qn n) M < (2 : ℝ) ^ (-(n : ℝ) * (E - ε_n)) + (2 : ℝ) ^ (-(n : ℝ) * (E - ε_n)) / 2 := by
        linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ) * (E - ε_n)) by positivity]
      obtain ⟨_, ⟨enc, dec, htype, rfl⟩, hpe_lt⟩ := exists_lt_of_csInf_lt hne_code hlt_pe
      -- Expurgate worst half via `exists_expurgated_subcode`
      let errMsg : Fin M → ℝ := fun m => ∑ y : Fin n → Y, if dec y ≠ m then (W.power n).trans (enc m) y else 0
      haveI : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
      obtain ⟨S_exp, _, hSexp_card, hSexp_err⟩ := exists_expurgated_subcode (Finset.univ : Finset (Fin M)) errMsg
        (fun m _ => Finset.sum_nonneg fun y _ => by split_ifs; exact (W.power n).nonneg _ _; exact le_rfl)
        Finset.univ_nonempty
      have hSexp_ne : S_exp.Nonempty := by
        simp only [Finset.card_univ, Fintype.card_fin] at hSexp_card
        exact Finset.card_pos.mp (by omega)
      -- Step 1: Hypergeometric coordinate splitting via `hypergeom_l1_tail_le`!
      set Subs : Finset (Finset (Fin n)) := Finset.univ.powersetCard n₁
      have hSubs_ne : Subs.Nonempty := by
        obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq (show n₁ ≤ (Finset.univ : Finset (Fin n)).card by simpa using hn₁_le)
        exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩⟩
      -- For each `m ∈ S_exp`, at least half of `S ∈ Subs` have `∑ x, |type_S(enc m)(x) - Qn(x)| ≤ η`
      have hgood_m : ∀ m ∈ S_exp,
          (Subs.card : ℝ) / 2 ≤ ((Subs.filter fun S =>
            (∑ a : X, |(((S.filter fun i => enc m i = a).card : ℝ) / (n₁ : ℝ)) - (Qn n).pmf a|) ≤ η).card : ℝ) := by
        intro m _
        have htail := hypergeom_l1_tail_le (by omega : 1 ≤ n₁) hn₁_le (enc m) hη_pos
        -- Notice `((n₁ : ℝ) * η ^ 2)` is `≥ 2 * |X|^3`!
        have hn1_big : 2 * (Fintype.card X : ℝ) ^ 3 ≤ (n₁ : ℝ) * η ^ 2 := by
          have h1 : 4 * (Fintype.card X : ℝ) ^ 3 / (lam * η ^ 2) ≤ (n : ℝ) :=
            le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_add_right _ 10) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_ge)))
          have h2 : 4 * (Fintype.card X : ℝ) ^ 3 ≤ (lam * (n : ℝ)) * η ^ 2 := by
            have := (div_le_iff₀ (by positivity : 0 < lam * η ^ 2)).mp h1; linarith
          have h3 : lam * (n : ℝ) / 2 ≤ (n₁ : ℝ) := by
            have h4 : 4 ≤ lam * (n : ℝ) := by
              have h5 : 4 / lam ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_add_right _ 10) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge))))
              linarith [(div_le_iff₀ hlam0).mp h5]
            linarith [Nat.lt_floor_add_one (lam * (n : ℝ))]
          nlinarith [sq_nonneg η]
        have hbad_le : ((Subs.filter fun S =>
            η < ∑ a : X, |(((S.filter fun i => enc m i = a).card : ℝ) / (n₁ : ℝ)) - (Qn n).pmf a|).card : ℝ) ≤
            (Subs.card : ℝ) / 2 := by
          have hrew : ∀ S : Finset (Fin n),
              (∑ a : X, |(((S.filter fun i => enc m i = a).card : ℝ) / (n₁ : ℝ)) - (Qn n).pmf a|) =
              ∑ a : X, |(((S.filter fun i => enc m i = a).card : ℝ) / (n₁ : ℝ)) - ((typeCount (enc m) a : ℝ) / (n : ℝ))| := fun S =>
            Finset.sum_congr rfl fun a _ => by rw [htype m a, mul_div_cancel_left₀ _ hn_pos_r.ne']
          simp_rw [hrew]
          have htail_mul : ((Subs.filter fun S =>
              η < ∑ a : X, |(((S.filter fun i => enc m i = a).card : ℝ) / (n₁ : ℝ)) - ((typeCount (enc m) a : ℝ) / (n : ℝ))|).card : ℝ) ≤
              ((Fintype.card X : ℝ) ^ 3 / (4 * (n₁ : ℝ) * η ^ 2)) * (Subs.card : ℝ) :=
            (div_le_iff₀ (Nat.cast_pos.mpr hSubs_ne.card_pos)).mp htail
          calc _ ≤ ((Fintype.card X : ℝ) ^ 3 / (4 * (n₁ : ℝ) * η ^ 2)) * (Subs.card : ℝ) := htail_mul
            _ ≤ (1 / 2 : ℝ) * (Subs.card : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
                rw [div_le_iff₀ (by positivity)]; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card X)) 3]
            _ = (Subs.card : ℝ) / 2 := by ring
        have hpart := Finset.card_filter_add_card_filter_not (s := Subs)
          (p := fun S => (∑ a : X, |(((S.filter fun i => enc m i = a).card : ℝ) / (n₁ : ℝ)) - (Qn n).pmf a|) ≤ η)
        have hnot_eq : (Subs.filter fun S => ¬ (∑ a : X, |(((S.filter fun i => enc m i = a).card : ℝ) / (n₁ : ℝ)) - (Qn n).pmf a|) ≤ η) =
            Subs.filter fun S => η < ∑ a : X, |(((S.filter fun i => enc m i = a).card : ℝ) / (n₁ : ℝ)) - (Qn n).pmf a| := by
          ext S; simp [not_le]
        rw [hnot_eq] at hpart
        have hpart_r : ((Subs.filter fun S => (∑ a : X, |(((S.filter fun i => enc m i = a).card : ℝ) / (n₁ : ℝ)) - (Qn n).pmf a|) ≤ η).card : ℝ) +
            ((Subs.filter fun S => η < ∑ a : X, |(((S.filter fun i => enc m i = a).card : ℝ) / (n₁ : ℝ)) - (Qn n).pmf a|).card : ℝ) = (Subs.card : ℝ) := by
          exact_mod_cast hpart
        linarith
      -- Average over `S ∈ Subs` to pick a coordinate subset `S_star` with `|S_good| ≥ |S_exp| / 2`
      obtain ⟨S_star, hSstar_mem, hSstar_card⟩ : ∃ S ∈ Subs,
          (S_exp.card : ℝ) / 2 ≤ ((S_exp.filter fun m =>
            (∑ a : X, |(((S.filter fun i => enc m i = a).card : ℝ) / (n₁ : ℝ)) - (Qn n).pmf a|) ≤ η).card : ℝ) := by
        by_contra hall; push Not at hall
        have hlt := Finset.sum_lt_sum_of_nonempty hSubs_ne hall
        rw [Finset.sum_const, nsmul_eq_mul] at hlt
        have hswap : ∑ S ∈ Subs, ((S_exp.filter fun m =>
            (∑ a : X, |(((S.filter fun i => enc m i = a).card : ℝ) / (n₁ : ℝ)) - (Qn n).pmf a|) ≤ η).card : ℝ) =
            ∑ m ∈ S_exp, ((Subs.filter fun S =>
            (∑ a : X, |(((S.filter fun i => enc m i = a).card : ℝ) / (n₁ : ℝ)) - (Qn n).pmf a|) ≤ η).card : ℝ) := by
          simp_rw [Finset.card_filter, Nat.cast_sum]; exact Finset.sum_comm
        have hge : (S_exp.card : ℝ) * ((Subs.card : ℝ) / 2) ≤
            ∑ m ∈ S_exp, ((Subs.filter fun S =>
            (∑ a : X, |(((S.filter fun i => enc m i = a).card : ℝ) / (n₁ : ℝ)) - (Qn n).pmf a|) ≤ η).card : ℝ) := by
          calc _ = ∑ _m ∈ S_exp, (Subs.card : ℝ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum hgood_m
        linarith
      -- Identify `S_star ≃ Fin n₁` and `S_starᶜ ≃ Fin n₂`, and pigeonhole over types `Q₁ ∈ typesSet X hn₁_pos`
      have hSstar_c : S_star.card = n₁ := (Finset.mem_powersetCard.mp hSstar_mem).2
      have hScompl_c : S_starᶜ.card = n₂ := by
        rw [Finset.card_compl, Fintype.card_fin, hSstar_c]
      let e1 : Fin n₁ ≃ {i : Fin n // i ∈ S_star} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSstar_c])).symm
      let e2 : Fin n₂ ≃ {i : Fin n // i ∈ S_starᶜ} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScompl_c])).symm
      let split1 : (Fin n → X) → (Fin n₁ → X) := fun x j => x (e1 j).val
      let split2 : (Fin n → X) → (Fin n₂ → X) := fun x j => x (e2 j).val
      set S_good := S_exp.filter fun m =>
        (∑ a : X, |(((S_star.filter fun i => enc m i = a).card : ℝ) / (n₁ : ℝ)) - (Qn n).pmf a|) ≤ η
      have hSgood_ne : S_good.Nonempty := by
        have hpos_r : (0 : ℝ) < (S_good.card : ℝ) := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hSexp_ne.card_pos) two_pos) hSstar_card
        exact Finset.card_pos.mp (by exact_mod_cast hpos_r)
      -- Pigeonhole over `typesSet X hn₁_pos` to pick `Q₁` with `|S_final| ≥ |S_good| / (n₁ + 1)^|X|`
      have hpart_Q1 : S_good.card = ∑ Q₁ ∈ typesSet X hn₁_pos, (S_good.filter fun m => empiricalType hn₁_pos (split1 (enc m)) = Q₁).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun m => empiricalType hn₁_pos (split1 (enc m)))
          (t := typesSet X hn₁_pos) (fun m _ => Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)]
      have htypes_ne : (typesSet X hn₁_pos).Nonempty := by
        obtain ⟨m₀, _⟩ := hSgood_ne
        exact ⟨empiricalType hn₁_pos (split1 (enc m₀)), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
      obtain ⟨Q₁, hQ1_mem, hQ1_card⟩ : ∃ Q₁ ∈ typesSet X hn₁_pos,
          (S_good.card : ℝ) / (((n₁ : ℝ) + 1) ^ (Fintype.card X)) ≤
            ((S_good.filter fun m => empiricalType hn₁_pos (split1 (enc m)) = Q₁).card : ℝ) := by
        by_contra hall; push Not at hall
        have hlt := Finset.sum_lt_sum_of_nonempty htypes_ne hall
        rw [Finset.sum_const, nsmul_eq_mul] at hlt
        have hcard_le : ((typesSet X hn₁_pos).card : ℝ) ≤ ((n₁ : ℝ) + 1) ^ (Fintype.card X) := by
          exact_mod_cast card_typesSet_le X hn₁_pos
        have hsum_eq : (S_good.card : ℝ) = ∑ Q₁ ∈ typesSet X hn₁_pos,
            ((S_good.filter fun m => empiricalType hn₁_pos (split1 (enc m)) = Q₁).card : ℝ) := by
          exact_mod_cast hpart_Q1
        have hmul : ((typesSet X hn₁_pos).card : ℝ) * ((S_good.card : ℝ) / (((n₁ : ℝ) + 1) ^ (Fintype.card X))) ≤ (S_good.card : ℝ) := by
          rw [mul_div_assoc']; exact (div_le_iff₀ (by positivity)).mpr (by
            rw [mul_comm ((S_good.card : ℝ))]
            exact mul_le_mul_of_nonneg_right hcard_le (Nat.cast_nonneg _))
        linarith
      set S_fin := S_good.filter fun m => empiricalType hn₁_pos (split1 (enc m)) = Q₁
      have hSfin_ne : S_fin.Nonempty := by
        have hpos_r : (0 : ℝ) < (S_fin.card : ℝ) := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hSgood_ne.card_pos) (by positivity)) hQ1_card
        exact Finset.card_pos.mp (by exact_mod_cast hpos_r)
      obtain ⟨m₀, hm₀_fin⟩ := hSfin_ne
      set Q₂ := empiricalType hn₂_pos (split2 (enc m₀))
      have hQ2_mem : Q₂ ∈ typesSet X hn₂_pos := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      -- Check `Q₁` is within `η` of `Qn n`, and every `m ∈ S_fin` has `split2 (enc m)` of type `Q₂`!
      have hcnt1_eq : ∀ m : Fin M, ∀ a : X,
          (Finset.univ.filter fun j : Fin n₁ => split1 (enc m) j = a).card =
          (S_star.filter fun i => enc m i = a).card := fun m a => by
        refine Finset.card_bij (fun j _ => (e1 j).val)
          (fun j hj => Finset.mem_filter.mpr ⟨(e1 j).property, (Finset.mem_filter.mp hj).2⟩)
          (fun j₁ _ j₂ _ h => e1.injective (Subtype.ext h))
          (fun i hi => ⟨e1.symm ⟨i, (Finset.mem_filter.mp hi).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp [split1]; rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hi).2⟩, by simp⟩)
      have hcnt2_eq : ∀ m : Fin M, ∀ a : X,
          (Finset.univ.filter fun j : Fin n₂ => split2 (enc m) j = a).card =
          (S_starᶜ.filter fun i => enc m i = a).card := fun m a => by
        refine Finset.card_bij (fun j _ => (e2 j).val)
          (fun j hj => Finset.mem_filter.mpr ⟨(e2 j).property, (Finset.mem_filter.mp hj).2⟩)
          (fun j₁ _ j₂ _ h => e2.injective (Subtype.ext h))
          (fun i hi => ⟨e2.symm ⟨i, (Finset.mem_filter.mp hi).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp [split2]; rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hi).2⟩, by simp⟩)
      have hcnt_add : ∀ m : Fin M, ∀ a : X,
          (Finset.univ.filter fun j : Fin n₁ => split1 (enc m) j = a).card +
          (Finset.univ.filter fun j : Fin n₂ => split2 (enc m) j = a).card = typeCount (enc m) a := fun m a => by
        rw [hcnt1_eq m a, hcnt2_eq m a]
        unfold typeCount
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i hi1 hi2 =>
          (Finset.mem_compl.mp (Finset.mem_filter.mp hi2).1) (Finset.mem_filter.mp hi1).1)]
        congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
        by_cases h : i ∈ S_star <;> simp [h]
      have hQ1_close : (∑ a : X, |Q₁.pmf a - (Qn n).pmf a|) ≤ η := by
        have hm₀_good := (Finset.mem_filter.mp hm₀_fin).1
        have hm₀_Q1 : empiricalType hn₁_pos (split1 (enc m₀)) = Q₁ := (Finset.mem_filter.mp hm₀_fin).2
        have h1 := (Finset.mem_filter.mp hm₀_good).2
        refine le_trans (le_of_eq ?_) h1
        refine Finset.sum_congr rfl fun a _ => ?_
        have hpmf : (empiricalType hn₁_pos (split1 (enc m₀))).pmf a = (typeCount (split1 (enc m₀)) a : ℝ) / (n₁ : ℝ) := rfl
        have htc : typeCount (split1 (enc m₀)) a = (S_star.filter fun i => enc m₀ i = a).card := by
          rw [← hcnt1_eq m₀ a, card_filter_eq_typeCount]
        rw [← hm₀_Q1, hpmf, htc]
      have hbal : ∀ a : X, (n₁ : ℝ) * Q₁.pmf a + (n₂ : ℝ) * Q₂.pmf a = (n : ℝ) * (Qn n).pmf a := fun a => by
        have hm₀_Q1 : empiricalType hn₁_pos (split1 (enc m₀)) = Q₁ := (Finset.mem_filter.mp hm₀_fin).2
        have hpmf1 : (empiricalType hn₁_pos (split1 (enc m₀))).pmf a = (typeCount (split1 (enc m₀)) a : ℝ) / (n₁ : ℝ) := rfl
        have hpmf2 : Q₂.pmf a = (typeCount (split2 (enc m₀)) a : ℝ) / (n₂ : ℝ) := rfl
        have htc_add : typeCount (split1 (enc m₀)) a + typeCount (split2 (enc m₀)) a = typeCount (enc m₀) a := by
          rw [← card_filter_eq_typeCount (split1 (enc m₀)) a, ← card_filter_eq_typeCount (split2 (enc m₀)) a]
          exact hcnt_add m₀ a
        rw [← hm₀_Q1, hpmf1, hpmf2]
        have hn1r : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁_pos
        have hn2r : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂_pos
        rw [mul_div_cancel₀ _ hn1r.ne', mul_div_cancel₀ _ hn2r.ne', ← Nat.cast_add, htc_add, htype m₀ a]
      -- Build the subcode on `Fin S_fin.card` and apply `slice_list_inequality` + `cc_list_sphere_packing`!
      have hSfin_pos : 0 < S_fin.card := Finset.card_pos.mpr ⟨m₀, hm₀_fin⟩
      let eFin : Fin S_fin.card ≃ S_fin := (Fintype.equivFinOfCardEq (by simp)).symm
      let enc₁ : Fin S_fin.card → Fin n₁ → X := fun i => split1 (enc (eFin i).val)
      let enc₂ : Fin S_fin.card → Fin n₂ → X := fun i => split2 (enc (eFin i).val)
      -- Recombine `(y₁, y₂)` into `y : Fin n → Y` via `e1, e2`
      let combY : (Fin n₁ → Y) × (Fin n₂ → Y) → (Fin n → Y) := fun ⟨y₁, y₂⟩ i =>
        if hi : i ∈ S_star then y₁ (e1.symm ⟨i, hi⟩) else y₂ (e2.symm ⟨i, Finset.mem_compl.mpr hi⟩)
      have hcombY_bij : Function.Bijective combY := by
        let invY : (Fin n → Y) → (Fin n₁ → Y) × (Fin n₂ → Y) :=
          fun y => (fun j => y (e1 j).val, fun j => y (e2 j).val)
        refine Function.bijective_iff_has_inverse.mpr ⟨invY, fun ⟨y₁, y₂⟩ => ?_, fun y => ?_⟩
        · ext j
          · dsimp [invY, combY]; rw [dif_pos (e1 j).property, Equiv.symm_apply_apply]
          · dsimp [invY, combY]; rw [dif_neg (Finset.mem_compl.mp (e2 j).property), Equiv.symm_apply_apply]
        · funext i; dsimp [invY, combY]
          by_cases hi : i ∈ S_star
          · rw [dif_pos hi]; simp
          · rw [dif_neg hi]; simp
      let eCombY : ((Fin n₁ → Y) × (Fin n₂ → Y)) ≃ (Fin n → Y) := Equiv.ofBijective combY hcombY_bij
      let dec' : (Fin n₁ → Y) × (Fin n₂ → Y) → Fin S_fin.card := fun p =>
        if h : dec (combY p) ∈ S_fin then eFin.symm ⟨dec (combY p), h⟩ else ⟨0, hSfin_pos⟩
      have hW_split : ∀ (i : Fin S_fin.card) (y₁ : Fin n₁ → Y) (y₂ : Fin n₂ → Y),
          (W.power n₁).trans (enc₁ i) y₁ * (W.power n₂).trans (enc₂ i) y₂ =
          (W.power n).trans (enc (eFin i).val) (combY (y₁, y₂)) := fun i y₁ y₂ => by
        dsimp [DMC.power]
        have h1 : ∏ j : Fin n₁, W.trans (enc₁ i j) (y₁ j) =
            ∏ k ∈ S_star, W.trans (enc (eFin i).val k) (combY (y₁, y₂) k) := by
          rw [← Finset.prod_coe_sort S_star (fun k => W.trans (enc (eFin i).val k) (combY (y₁, y₂) k))]
          refine Fintype.prod_equiv e1 _ _ fun j => ?_
          dsimp [enc₁, split1, combY]; rw [dif_pos (e1 j).property, Equiv.symm_apply_apply]
        have h2 : ∏ j : Fin n₂, W.trans (enc₂ i j) (y₂ j) =
            ∏ k ∈ S_starᶜ, W.trans (enc (eFin i).val k) (combY (y₁, y₂) k) := by
          rw [← Finset.prod_coe_sort S_starᶜ (fun k => W.trans (enc (eFin i).val k) (combY (y₁, y₂) k))]
          refine Fintype.prod_equiv e2 _ _ fun j => ?_
          dsimp [enc₂, split2, combY]; rw [dif_neg (Finset.mem_compl.mp (e2 j).property), Equiv.symm_apply_apply]
        rw [h1, h2, Finset.prod_mul_prod_compl]
      have herr_each : ∀ i : Fin S_fin.card,
          ∑ y₁ : Fin n₁ → Y, ∑ y₂ : Fin n₂ → Y,
            (if dec' (y₁, y₂) ≠ i then (W.power n₁).trans (enc₁ i) y₁ * (W.power n₂).trans (enc₂ i) y₂ else 0) ≤
          3 * (2 : ℝ) ^ (-(n : ℝ) * (E - ε_n)) := fun i => by
        have hm_exp : (eFin i).val ∈ S_exp := (Finset.mem_filter.mp (Finset.mem_filter.mp (eFin i).property).1).1
        have herr_m : errMsg (eFin i).val ≤ 3 * (2 : ℝ) ^ (-(n : ℝ) * (E - ε_n)) := by
          have h1 := hSexp_err (eFin i).val hm_exp
          simp only [Finset.card_univ, Fintype.card_fin] at h1
          have havg_eq : (∑ m : Fin M, errMsg m) / (M : ℝ) = dmcAvgError W n M enc dec := by
            unfold dmcAvgError; rw [if_neg hM_pos.ne', one_div_mul_eq_div]
          linarith
        refine le_trans ?_ herr_m
        rw [← Fintype.sum_prod_type', Fintype.sum_equiv eCombY
          (fun p => if dec' p ≠ i then (W.power n₁).trans (enc₁ i) p.1 * (W.power n₂).trans (enc₂ i) p.2 else 0)
          (fun y => if dec' (eCombY.symm y) ≠ i then (W.power n).trans (enc (eFin i).val) y else 0)
          (fun ⟨y₁, y₂⟩ => by
            have hsym : eCombY.symm (eCombY (y₁, y₂)) = (y₁, y₂) := eCombY.symm_apply_apply _
            rw [hsym, hW_split i y₁ y₂]; rfl)]
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hdy : dec y = (eFin i).val
        · have hdec' : dec' (eCombY.symm y) = i := by
            have hcy : combY (eCombY.symm y) = y := eCombY.apply_symm_apply y
            dsimp [dec']; rw [hcy, dif_pos (hdy ▸ (eFin i).property)]
            have : (⟨dec y, hdy ▸ (eFin i).property⟩ : S_fin) = eFin i := Subtype.ext hdy
            rw [this, Equiv.symm_apply_apply]
          simp [hdy, hdec']
        · rw [if_pos hdy]
          by_cases hc : dec' (eCombY.symm y) ≠ i
          · rw [if_pos hc]
          · rw [if_neg hc]; exact (W.power n).nonneg _ _
      have henc₂_type : ∀ i : Fin S_fin.card, ∀ a : X, (typeCount (enc₂ i) a : ℝ) = (n₂ : ℝ) * Q₂.pmf a := fun i a => by
        have hi_Q1 : empiricalType hn₁_pos (enc₁ i) = Q₁ := (Finset.mem_filter.mp (eFin i).property).2
        have hn1r : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁_pos
        have hpmf1 : (empiricalType hn₁_pos (enc₁ i)).pmf a = (typeCount (enc₁ i) a : ℝ) / (n₁ : ℝ) := rfl
        have h1 : (typeCount (enc₁ i) a : ℝ) = (n₁ : ℝ) * Q₁.pmf a := by
          rw [← hi_Q1, hpmf1]; field_simp [hn1r.ne']
        have htc_add : typeCount (enc₁ i) a + typeCount (enc₂ i) a = typeCount (enc (eFin i).val) a := by
          rw [← card_filter_eq_typeCount (enc₁ i) a, ← card_filter_eq_typeCount (enc₂ i) a]
          exact hcnt_add (eFin i).val a
        have hadd : (typeCount (enc₁ i) a : ℝ) + (typeCount (enc₂ i) a : ℝ) = (n : ℝ) * (Qn n).pmf a := by
          rw [← Nat.cast_add, htc_add, htype (eFin i).val a]
        linarith [hbal a]
      set L := Nat.ceil ((2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ)))
      obtain ⟨S_list, hSlist_card, hslice⟩ := slice_list_inequality W hSfin_pos Q₂ enc₁ enc₂ henc₂_type dec' herr_each
      obtain ⟨J, hJ_mem, hJ_fst, hJ_err, hsp⟩ := cc_list_sphere_packing W hWpos hn₁_pos hSfin_pos Q₁ hQ1_mem enc₁
        (fun i => by simpa [typeClass] using (Finset.mem_filter.mp (eFin i).property).2) S_list hSlist_card V
      refine ⟨n, le_trans (le_max_left _ _) hn_ge, hn_pos, n₁, n₂, rfl, Nat.add_sub_of_le hn₁_le, hn₁_pos, hn₂_pos,
        Q₁, Q₂, hQ1_mem, hQ2_mem, hQ1_close, hbal, J, hJ_mem, hJ_fst, hJ_err, fun hsmall => ?_⟩
      -- Check `S_fin.card ≥ M / (8 * (n₁ + 1)^|X|)` so `hsmall` implies `hsp`'s hypothesis!
      have hSfin_ge : (M : ℝ) / (8 * ((n₁ : ℝ) + 1) ^ (Fintype.card X)) ≤ (S_fin.card : ℝ) := by
        have h1 : (M : ℝ) / 2 ≤ (S_exp.card : ℝ) := by
          simp only [Finset.card_univ, Fintype.card_fin] at hSexp_card
          have : M ≤ 2 * S_exp.card := by omega
          have hr : (M : ℝ) ≤ 2 * (S_exp.card : ℝ) := by exact_mod_cast this
          linarith
        have h2 : (M : ℝ) / 4 ≤ (S_good.card : ℝ) := by linarith
        have h3 : (M : ℝ) / (4 * ((n₁ : ℝ) + 1) ^ (Fintype.card X)) ≤ (S_good.card : ℝ) / (((n₁ : ℝ) + 1) ^ (Fintype.card X)) := by
          rw [← div_div]; exact div_le_div_of_nonneg_right h2 (by positivity)
        have h4 : (M : ℝ) / (8 * ((n₁ : ℝ) + 1) ^ (Fintype.card X)) ≤ (M : ℝ) / (4 * ((n₁ : ℝ) + 1) ^ (Fintype.card X)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) (by nlinarith [show (0 : ℝ) < ((n₁ : ℝ) + 1) ^ (Fintype.card X) by positivity])
        linarith
      have hsmall' : (L : ℝ) / (S_fin.card : ℝ) * ((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) * (2 : ℝ) ^ ((n₁ : ℝ) * mutualInfo J) ≤ 1 / 2 := by
        refine le_trans ?_ hsmall
        gcongr
      have hsp_lb := hsp hsmall'
      have hcc_nn : 0 ≤ ccMinError W n₂ Q₂ (L + 1) :=
        Real.sInf_nonneg (by rintro _ ⟨_, _, _, rfl⟩; exact dmcAvgError_nonneg W n₂ (L + 1) _ _)
      have hcomb := le_trans (mul_le_mul_of_nonneg_left hsp_lb (by positivity : 0 ≤ (1 / 2 : ℝ) * ccMinError W n₂ Q₂ (L + 1))) hslice
      linarith
    -- Extract a sequence `k ↦ (n k, n₁ k, n₂ k, Q₁ k, Q₂ k, J k)` with `n k ≥ k + 1`, pass to a
    -- convergent subsequence of `Q₁ k, Q₂ k` by compactness, and compare exponents!
    choose n_seq hn_ge hn_pos n1_seq n2_seq hn1_eq hadd_seq hn1_pos hn2_pos Q1_seq Q2_seq hQ1_m hQ2_m hQ1_cl hbal_seq J_seq hJ_m hJ_f hJ_e hmain_seq using hstep_n
    -- Compactness of `(X → ℝ) × (X → ℝ)` gives a convergent subsequence `φ` with `Q1_seq (φ k) → Q₁*`, `Q2_seq (φ k) → Q₂*`
    let S_pair : Set ((X → ℝ) × (X → ℝ)) :=
      {p | ((∀ x, 0 ≤ p.1 x ∧ p.1 x ≤ 1) ∧ ∑ x : X, p.1 x = 1) ∧
           ((∀ x, 0 ≤ p.2 x ∧ p.2 x ≤ 1) ∧ ∑ x : X, p.2 x = 1)}
    have hSp_compact : IsCompact S_pair := by
      have hS1 : IsCompact {f : X → ℝ | (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ ∑ x : X, f x = 1} := by
        have hbox : IsCompact {f : X → ℝ | ∀ x, f x ∈ Set.Icc (0 : ℝ) 1} := by
          simpa [Set.pi] using isCompact_univ_pi (fun _ : X => isCompact_Icc (a := (0 : ℝ)) (b := 1))
        exact hbox.inter_right (isClosed_eq (continuous_sum_finset_st Finset.univ _ fun x _ => continuous_apply x) continuous_const)
      exact hS1.prod hS1
    obtain ⟨⟨f1, f2⟩, hf_mem, φ, hφ_mono, hφ_lim⟩ := hSp_compact.tendsto_subseq
      (x := fun k => ((Q1_seq k).pmf, (Q2_seq k).pmf))
      (fun k => ⟨⟨fun x => ⟨(Q1_seq k).nonneg x, pmf_le_one_st _ _⟩, (Q1_seq k).sum_one⟩,
                 ⟨fun x => ⟨(Q2_seq k).nonneg x, pmf_le_one_st _ _⟩, (Q2_seq k).sum_one⟩⟩)
    let Q1Star : ProbDist X := ⟨f1, fun x => (hf_mem.1.1 x).1, hf_mem.1.2⟩
    let Q2Star : ProbDist X := ⟨f2, fun x => (hf_mem.2.1 x).1, hf_mem.2.2⟩
    have hQ1_lim : ∀ x : X, Filter.Tendsto (fun k => (Q1_seq (φ k)).pmf x) Filter.atTop (nhds (Q1Star.pmf x)) :=
      fun x => ((continuous_apply x).comp continuous_fst).continuousAt.tendsto.comp hφ_lim
    have hQ2_lim : ∀ x : X, Filter.Tendsto (fun k => (Q2_seq (φ k)).pmf x) Filter.atTop (nhds (Q2Star.pmf x)) :=
      fun x => ((continuous_apply x).comp continuous_snd).continuousAt.tendsto.comp hφ_lim
    have hn_inf : Filter.Tendsto (fun k => n_seq (φ k)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun k => le_trans (StrictMono.id_le hφ_mono k) (hn_ge (φ k))) Filter.tendsto_id
    -- Check `∑ |Q1Star - Q| ≤ η ≤ δ_sp` and `∑ |Q2Star - Q| ≤ (lam / (1 - lam)) * η ≤ δ_u`
    have hQ1Star_close : ∑ x : X, |Q1Star.pmf x - Q.pmf x| ≤ η := by
      have ht : Filter.Tendsto (fun k => ∑ x : X, |(Q1_seq (φ k)).pmf x - (Qn (n_seq (φ k))).pmf x|)
          Filter.atTop (nhds (∑ x : X, |Q1Star.pmf x - Q.pmf x|)) :=
        tendsto_sum_finset_st Finset.univ _ _ fun x _ => ((hQ1_lim x).sub ((hQn_lim x).comp hn_inf)).abs
      exact le_of_tendsto ht (Filter.Eventually.of_forall fun k => hQ1_cl (φ k))
    have hQ2Star_close : ∑ x : X, |Q2Star.pmf x - Q.pmf x| ≤ δ_u := by
      -- From `n₁ Q₁ + n₂ Q₂ = n Qn`, dividing by `n`: `(n₁/n) Q₁ + (n₂/n) Q₂ = Qn → lam Q₁* + (1 - lam) Q₂* = Q`!
      have hn1_ratio : Filter.Tendsto (fun k => (n1_seq (φ k) : ℝ) / (n_seq (φ k) : ℝ)) Filter.atTop (nhds lam) := by
        rw [Metric.tendsto_atTop]; intro τ hτ
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hn_inf (Nat.ceil (2 / τ) + 1))
        refine ⟨K, fun k hk => ?_⟩
        rw [Real.dist_eq]
        have hn_r : (0 : ℝ) < (n_seq (φ k) : ℝ) := Nat.cast_pos.mpr (hn_pos (φ k))
        have hfl1 : lam * (n_seq (φ k) : ℝ) - 1 < (n1_seq (φ k) : ℝ) := by
          rw [hn1_eq (φ k)]; linarith [Nat.lt_floor_add_one (lam * (n_seq (φ k) : ℝ))]
        have hfl2 : (n1_seq (φ k) : ℝ) ≤ lam * (n_seq (φ k) : ℝ) := by
          rw [hn1_eq (φ k)]; exact Nat.floor_le (by positivity)
        have h1 : lam - 1 / (n_seq (φ k) : ℝ) < (n1_seq (φ k) : ℝ) / (n_seq (φ k) : ℝ) := by
          rw [lt_div_iff₀ hn_r]; field_simp [hn_r.ne']; linarith
        have h2 : (n1_seq (φ k) : ℝ) / (n_seq (φ k) : ℝ) ≤ lam := (div_le_iff₀ hn_r).mpr hfl2
        have h3 : 1 / (n_seq (φ k) : ℝ) < τ := by
          have hk_ge := hK k hk
          have hk' : 2 / τ < (n_seq (φ k) : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (2 / τ) < n_seq (φ k)))
          rw [div_lt_iff₀ hn_r]; have := (div_lt_iff₀ hτ).mp hk'; linarith
        rw [abs_lt]; constructor <;> linarith
      have hconv_eq : ∀ x : X, lam * Q1Star.pmf x + (1 - lam) * Q2Star.pmf x = Q.pmf x := fun x => by
        have ht1 : Filter.Tendsto (fun k => ((n1_seq (φ k) : ℝ) / (n_seq (φ k) : ℝ)) * (Q1_seq (φ k)).pmf x +
            (1 - (n1_seq (φ k) : ℝ) / (n_seq (φ k) : ℝ)) * (Q2_seq (φ k)).pmf x)
            Filter.atTop (nhds (lam * Q1Star.pmf x + (1 - lam) * Q2Star.pmf x)) :=
          (hn1_ratio.mul (hQ1_lim x)).add ((tendsto_const_nhds.sub hn1_ratio).mul (hQ2_lim x))
        have heq_k : ∀ k : ℕ, ((n1_seq (φ k) : ℝ) / (n_seq (φ k) : ℝ)) * (Q1_seq (φ k)).pmf x +
            (1 - (n1_seq (φ k) : ℝ) / (n_seq (φ k) : ℝ)) * (Q2_seq (φ k)).pmf x = (Qn (n_seq (φ k))).pmf x := fun k => by
          have hn_r : (0 : ℝ) < (n_seq (φ k) : ℝ) := Nat.cast_pos.mpr (hn_pos (φ k))
          have hadd_r : (n1_seq (φ k) : ℝ) + (n2_seq (φ k) : ℝ) = (n_seq (φ k) : ℝ) := by exact_mod_cast hadd_seq (φ k)
          have h1 : 1 - (n1_seq (φ k) : ℝ) / (n_seq (φ k) : ℝ) = (n2_seq (φ k) : ℝ) / (n_seq (φ k) : ℝ) := by
            field_simp [hn_r.ne']; linarith
          rw [h1, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hbal_seq (φ k) x, mul_div_cancel_left₀ _ hn_r.ne']
        simp_rw [heq_k] at ht1
        exact tendsto_nhds_unique ht1 ((hQn_lim x).comp hn_inf)
      have hsum_eq : ∑ x : X, |Q2Star.pmf x - Q.pmf x| = (lam / (1 - lam)) * ∑ x : X, |Q1Star.pmf x - Q.pmf x| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : Q2Star.pmf x - Q.pmf x = -(lam / (1 - lam)) * (Q1Star.pmf x - Q.pmf x) := by
          have := hconv_eq x; field_simp [h1lam.ne']; linarith
        rw [h1, abs_mul, abs_neg, abs_of_pos (div_pos hlam0 h1lam)]
      rw [hsum_eq]
      have hη_le : η ≤ δ_u * (1 - lam) / (8 * lam + 8) := min_le_right _ _
      calc (lam / (1 - lam)) * ∑ x : X, |Q1Star.pmf x - Q.pmf x|
          ≤ (lam / (1 - lam)) * (δ_u * (1 - lam) / (8 * lam + 8)) := mul_le_mul_of_nonneg_left (le_trans hQ1Star_close hη_le) (by positivity)
        _ = δ_u * (lam / (8 * lam + 8)) := by field_simp [h1lam.ne']
        _ ≤ δ_u * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hδu_pos.le
        _ = δ_u := mul_one _
    -- Apply `hV_spec` to `Q1Star` and `hEu_spec` to `(Q2Star, r₁ + γ)`!
    have hV_Q1 := hV_spec Q1Star (le_trans hQ1Star_close (le_trans (min_le_left _ _) (by linarith)))
    have hEu_Q2 : E_u Q2Star (r₁ + γ) ≤ E_u Q r₁ + ε / 4 :=
      hEu_spec Q2Star (r₁ + γ) hQ2Star_close (by rw [add_sub_cancel_left, abs_of_pos hγ_pos]; exact le_trans (min_le_left _ _) (by linarith))
    have hEu_ub_Q2 : upperCCReliability W Q2Star (r₁ + γ) ≤ E_u Q2Star (r₁ + γ) := hEu_ub Q2Star (r₁ + γ) (by linarith)
    -- Therefore `E_target := (E - lam * (ccSpherePackingExp W Q r₂ + ε / 2)) / (1 - lam) - ε / 4` cannot exceed `upperCCReliability W Q2Star (r₁ + γ)`!
    -- Wait: let's prove `(E - lam * (ccSpherePackingExp W Q r₂ + ε / 2)) / (1 - lam) - ε / 4 ≤ upperCCReliability W Q2Star (r₁ + γ)` directly!
    set E_sp_ub := ccSpherePackingExp W Q r₂ + ε / 2
    set E2_cand := (E - lam * E_sp_ub) / (1 - lam) - ε / 4
    have hmem_E2 : E2_cand ∈ {E' : ℝ | ∃ (Qn' : ℕ → ProbDist X),
        (∀ x : X, Filter.Tendsto (fun n => (Qn' n).pmf x) Filter.atTop (nhds (Q2Star.pmf x))) ∧
        ∀ τ > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ hn : 0 < n,
          Qn' n ∈ typesSet X hn ∧
          ccMinError W n (Qn' n) (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * (r₁ + γ)))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E' - τ))} := by
      -- Extract a sub-subsequence `ψ` along which `n2_seq (φ (ψ k))` is strictly increasing!
      have hn2_inf : Filter.Tendsto (fun k => n2_seq (φ k)) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop]; intro B; rw [Filter.eventually_atTop]
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hn_inf (Nat.ceil ((B : ℝ) / (1 - lam)) + 2))
        refine ⟨K, fun k hk => ?_⟩
        have h1 : (n1_seq (φ k) : ℝ) ≤ lam * (n_seq (φ k) : ℝ) := by rw [hn1_eq (φ k)]; exact Nat.floor_le (by positivity)
        have h2 : (B : ℝ) ≤ (1 - lam) * (n_seq (φ k) : ℝ) := by
          have : (B : ℝ) / (1 - lam) ≤ (n_seq (φ k) : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_add_right _ 2) (hK k hk))
          linarith [(div_le_iff₀ h1lam).mp this]
        have h3 : (n1_seq (φ k) : ℝ) + (n2_seq (φ k) : ℝ) = (n_seq (φ k) : ℝ) := by exact_mod_cast hadd_seq (φ k)
        have h4 : (B : ℝ) ≤ (n2_seq (φ k) : ℝ) := by linarith
        exact_mod_cast h4
      have hex_next : ∀ m : ℕ, ∃ j > m, n2_seq (φ m) < n2_seq (φ j) := fun m => by
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hn2_inf (n2_seq (φ m) + 1))
        exact ⟨max K (m + 1), by omega, by have := hK (max K (m + 1)) (le_max_left _ _); omega⟩
      let ψ : ℕ → ℕ := Nat.rec 0 (fun _ prev => Classical.choose (hex_next prev))
      have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun k => (Classical.choose_spec (hex_next (ψ k))).1
      have hn2ψ_strict : StrictMono (fun k => n2_seq (φ (ψ k))) :=
        strictMono_nat_of_lt_succ fun k => (Classical.choose_spec (hex_next (ψ k))).2
      let Qn' : ℕ → ProbDist X := fun m =>
        if h : ∃ k : ℕ, n2_seq (φ (ψ k)) = m then Q2_seq (φ (ψ (Classical.choose h))) else Q2Star
      have hQn'_at : ∀ k : ℕ, Qn' (n2_seq (φ (ψ k))) = Q2_seq (φ (ψ k)) := fun k => by
        dsimp only [Qn']; rw [dif_pos ⟨k, rfl⟩]
        have heq : Classical.choose (⟨k, rfl⟩ : ∃ j : ℕ, n2_seq (φ (ψ j)) = n2_seq (φ (ψ k))) = k :=
          hn2ψ_strict.injective (Classical.choose_spec (⟨k, rfl⟩ : ∃ j : ℕ, n2_seq (φ (ψ j)) = n2_seq (φ (ψ k))))
        rw [heq]
      have hQn'_lim : ∀ x : X, Filter.Tendsto (fun m => (Qn' m).pmf x) Filter.atTop (nhds (Q2Star.pmf x)) := fun x => by
        rw [Metric.tendsto_atTop]; intro τ hτ
        obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp ((hQ2_lim x).comp hψ_strict.tendsto_atTop) τ hτ
        let M₀ := (Finset.range K₁).sup (fun k => n2_seq (φ (ψ k))) + 1
        refine ⟨M₀, fun m hm => ?_⟩
        dsimp only [Qn']
        by_cases h : ∃ k : ℕ, n2_seq (φ (ψ k)) = m
        · rw [dif_pos h]
          set k := Classical.choose h
          have hk_eq : n2_seq (φ (ψ k)) = m := Classical.choose_spec h
          have hk_ge : K₁ ≤ k := by
            by_contra hlt; push Not at hlt
            have hle : n2_seq (φ (ψ k)) ≤ (Finset.range K₁).sup (fun j => n2_seq (φ (ψ j))) :=
              Finset.le_sup (f := fun j => n2_seq (φ (ψ j))) (Finset.mem_range.mpr hlt)
            omega
          exact hK₁ k hk_ge
        · rw [dif_neg h, dist_self]; exact hτ
      refine ⟨Qn', hQn'_lim, fun τ hτ N => ?_⟩
      -- Choose `k` large enough that `n2_seq (φ k) ≥ N`, `J_seq (φ k)` has `mutualInfo` close to `V.mutualInfo Q1Star` and `klDivergence` close to `condKLDivergence V W Q1Star`, and polynomial factors vanish!
      -- Continuity of `mutualInfo` and `klDivergence · (W.joint ·)` at `(Q1Star × V, Q1Star)`
      have hJ_lim : ∀ p : X × Y, Filter.Tendsto (fun k => (J_seq (φ k)).pmf p) Filter.atTop (nhds ((V.joint Q1Star).pmf p)) := fun ⟨x, y⟩ => by
        rw [Metric.tendsto_atTop]; intro σ hσ
        obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (hQ1_lim x) (σ / 2) (by linarith)
        have hn1_inf : Filter.Tendsto (fun k => n1_seq (φ k)) Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop]; intro B; rw [Filter.eventually_atTop]
          obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hn_inf (Nat.ceil (((B : ℝ) + 1) / lam) + 2))
          refine ⟨K, fun k hk => ?_⟩
          have h1 : ((B : ℝ) + 1) / lam ≤ (n_seq (φ k) : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_add_right _ 2) (hK k hk))
          have h2 : (B : ℝ) + 1 ≤ lam * (n_seq (φ k) : ℝ) := by linarith [(div_le_iff₀ hlam0).mp h1]
          have h3 : (B : ℝ) < (n1_seq (φ k) : ℝ) := by rw [hn1_eq (φ k)]; linarith [Nat.lt_floor_add_one (lam * (n_seq (φ k) : ℝ))]
          exact_mod_cast h3.le
        obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hn1_inf (Nat.ceil (2 / σ) + 1))
        refine ⟨max K₁ K₂, fun k hk => ?_⟩
        rw [Real.dist_eq]; dsimp [DMC.joint]
        have h1 := hJ_e (φ k) x y
        have h2 := hK₁ k (le_trans (le_max_left _ _) hk)
        rw [Real.dist_eq] at h2
        have h3 : 1 / (n1_seq (φ k) : ℝ) < σ / 2 := by
          have hk2 := hK₂ k (le_trans (le_max_right _ _) hk)
          have hk' : 2 / σ < (n1_seq (φ k) : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (2 / σ) < n1_seq (φ k)))
          rw [div_lt_iff₀ (Nat.cast_pos.mpr (hn1_pos (φ k)))]; have := (div_lt_iff₀ hσ).mp hk'; linarith
        have hV_le1 : V.trans x y ≤ 1 := by
          calc V.trans x y ≤ ∑ y' : Y, V.trans x y' := Finset.single_le_sum (fun _ _ => V.nonneg _ _) (Finset.mem_univ y)
            _ = 1 := V.sum_one x
        have htri : |(J_seq (φ k)).pmf (x, y) - Q1Star.pmf x * V.trans x y| ≤
            |(J_seq (φ k)).pmf (x, y) - (Q1_seq (φ k)).pmf x * V.trans x y| +
            |(Q1_seq (φ k)).pmf x - Q1Star.pmf x| * V.trans x y := by
          have hsplit : (J_seq (φ k)).pmf (x, y) - Q1Star.pmf x * V.trans x y =
              ((J_seq (φ k)).pmf (x, y) - (Q1_seq (φ k)).pmf x * V.trans x y) +
              ((Q1_seq (φ k)).pmf x - Q1Star.pmf x) * V.trans x y := by ring
          rw [hsplit]; refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul, abs_of_nonneg (V.nonneg x y)]
        have hmul_le : |(Q1_seq (φ k)).pmf x - Q1Star.pmf x| * V.trans x y ≤ |(Q1_seq (φ k)).pmf x - Q1Star.pmf x| := by
          nlinarith [abs_nonneg ((Q1_seq (φ k)).pmf x - Q1Star.pmf x), V.nonneg x y]
        linarith
      -- `mutualInfo (J_seq (φ k)) → V.mutualInfo Q1Star` and `klDivergence (J_seq (φ k)) (W.joint (Q1_seq (φ k))) → condKLDivergence V W Q1Star`
      have hcont_xlogx : Continuous (fun r : ℝ => if r = 0 then 0 else r * log2 r) := by
        have hmul : Continuous (fun r : ℝ => r * Real.log r / Real.log 2) := Real.continuous_mul_log.div_const (Real.log 2)
        refine hmul.congr fun r => by by_cases hr : r = 0 <;> simp [hr, log2, mul_div_assoc]
      have hmi_lim : Filter.Tendsto (fun k => mutualInfo (J_seq (φ k))) Filter.atTop (nhds (V.mutualInfo Q1Star)) := by
        unfold DMC.mutualInfo mutualInfo
        have h1 : Filter.Tendsto (fun k => shannonEntropy (J_seq (φ k)).fst)
            Filter.atTop (nhds (shannonEntropy (V.joint Q1Star).fst)) :=
          tendsto_shannonEntropy_of_coord_st (fun k => (J_seq (φ k)).fst) (V.joint Q1Star).fst
            (fun x => tendsto_sum_finset_st Finset.univ _ _ fun y _ => hJ_lim (x, y))
        have h2 : Filter.Tendsto (fun k => shannonEntropy (J_seq (φ k)).snd)
            Filter.atTop (nhds (shannonEntropy (V.joint Q1Star).snd)) :=
          tendsto_shannonEntropy_of_coord_st (fun k => (J_seq (φ k)).snd) (V.joint Q1Star).snd
            (fun y => tendsto_sum_finset_st Finset.univ _ _ fun x _ => hJ_lim (x, y))
        have h3 : Filter.Tendsto (fun k => shannonEntropy (J_seq (φ k)))
            Filter.atTop (nhds (shannonEntropy (V.joint Q1Star))) :=
          tendsto_shannonEntropy_of_coord_st (fun k => J_seq (φ k)) (V.joint Q1Star) hJ_lim
        exact (h1.add h2).sub h3
      have hkl_lim : Filter.Tendsto (fun k => klDivergence (J_seq (φ k)) (W.joint (Q1_seq (φ k))))
          Filter.atTop (nhds (condKLDivergence V W Q1Star)) := by
        -- Rewrite `klDivergence J (W.joint J.fst) = -shannonEntropy J + shannonEntropy J.fst - ∑ J(x,y) log₂ W(y|x)`
        have hkl_rew : ∀ (J : ProbDist (X × Y)),
            klDivergence J (W.joint J.fst) =
            (∑ p : X × Y, if J.pmf p = 0 then 0 else J.pmf p * log2 (J.pmf p)) -
            (∑ x : X, if J.fst.pmf x = 0 then 0 else J.fst.pmf x * log2 (J.fst.pmf x)) -
            (∑ p : X × Y, J.pmf p * log2 (W.trans p.1 p.2)) := fun J => by
          unfold klDivergence DMC.joint
          have hterm : ∀ p : X × Y,
              (if J.pmf p ≤ 0 then 0 else J.pmf p * log2 (J.pmf p / (J.fst.pmf p.1 * W.trans p.1 p.2))) =
              (if J.pmf p = 0 then 0 else J.pmf p * log2 (J.pmf p)) -
              (if J.fst.pmf p.1 = 0 then 0 else J.pmf p * log2 (J.fst.pmf p.1)) -
              J.pmf p * log2 (W.trans p.1 p.2) := fun p => by
            by_cases hp : J.pmf p = 0
            · simp [hp]
            · have hp_pos : 0 < J.pmf p := lt_of_le_of_ne (J.nonneg p) (Ne.symm hp)
              have hx_pos : 0 < J.fst.pmf p.1 := lt_of_lt_of_le hp_pos
                (Finset.single_le_sum (f := fun b => J.pmf (p.1, b)) (fun _ _ => J.nonneg _) (Finset.mem_univ p.2))
              rw [if_neg (not_le.mpr hp_pos), if_neg hp, if_neg hx_pos.ne',
                log2_div hp_pos (mul_pos hx_pos (hWpos p.1 p.2)), log2_mul hx_pos (hWpos p.1 p.2)]; ring
          simp_rw [hterm, Finset.sum_sub_distrib]
          have hS : (∑ p : X × Y, if J.fst.pmf p.1 = 0 then 0 else J.pmf p * log2 (J.fst.pmf p.1)) =
              ∑ x : X, if J.fst.pmf x = 0 then 0 else J.fst.pmf x * log2 (J.fst.pmf x) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => by
              by_cases hx : J.fst.pmf x = 0
              · simp [hx]
              · simp only [if_neg hx, ← Finset.sum_mul]; rfl
          rw [hS]
        have hcond_eq : condKLDivergence V W Q1Star = klDivergence (V.joint Q1Star) (W.joint (V.joint Q1Star).fst) := by
          have hfst : (V.joint Q1Star).fst = Q1Star := by
            apply probDist_eq_of_pmf_eq''; intro x; dsimp [ProbDist.fst, DMC.joint]; rw [← Finset.mul_sum, V.sum_one x, mul_one]
          rw [hfst]; unfold condKLDivergence klDivergence DMC.joint dmcRow
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hx : Q1Star.pmf x = 0
          · simp [hx]
          · have hx_pos : 0 < Q1Star.pmf x := lt_of_le_of_ne (Q1Star.nonneg x) (Ne.symm hx)
            by_cases hv : V.trans x y = 0
            · simp [hv]
            · have hv_pos : 0 < V.trans x y := lt_of_le_of_ne (V.nonneg x y) (Ne.symm hv)
              rw [if_neg (not_le.mpr hv_pos), if_neg (not_le.mpr (mul_pos hx_pos hv_pos)),
                mul_div_mul_left _ _ hx_pos.ne']; ring
        rw [hcond_eq, hkl_rew]
        have hcongr : ∀ k, klDivergence (J_seq (φ k)) (W.joint (Q1_seq (φ k))) =
            (∑ p : X × Y, if (J_seq (φ k)).pmf p = 0 then 0 else (J_seq (φ k)).pmf p * log2 ((J_seq (φ k)).pmf p)) -
            (∑ x : X, if (J_seq (φ k)).fst.pmf x = 0 then 0 else (J_seq (φ k)).fst.pmf x * log2 ((J_seq (φ k)).fst.pmf x)) -
            (∑ p : X × Y, (J_seq (φ k)).pmf p * log2 (W.trans p.1 p.2)) := fun k => by
          rw [← hJ_f (φ k)]; exact hkl_rew (J_seq (φ k))
        simp_rw [hcongr]
        have h1 := tendsto_sum_finset_st (Finset.univ : Finset (X × Y)) _ _ fun p _ => hcont_xlogx.continuousAt.tendsto.comp (hJ_lim p)
        have h2 := tendsto_sum_finset_st (Finset.univ : Finset X) _ _ fun x _ =>
          hcont_xlogx.continuousAt.tendsto.comp (tendsto_sum_finset_st Finset.univ _ _ fun y _ => hJ_lim (x, y))
        have h3 := tendsto_sum_finset_st (Finset.univ : Finset (X × Y)) _ _ fun p _ => (hJ_lim p).mul_const (log2 (W.trans p.1 p.2))
        exact (h1.sub h2).sub h3
      -- Pick `k` sufficiently large so all asymptotic inequalities hold!
      set gap_sp := (r₂ - δ_sp - V.mutualInfo Q1Star) / 2
      have hgap_sp_pos : 0 < gap_sp := by dsimp [gap_sp]; linarith [hV_Q1.1]
      -- `r₂' = r₂ - ((1 - lam) / lam) * γ > r₂ - δ_sp / 2` since `γ ≤ lam * δ_sp / (4 * (1 - lam) + 4)`!
      have hmi_margin : V.mutualInfo Q1Star + gap_sp < r₂ - ((1 - lam) / lam) * γ := by
        have hγ_le : γ ≤ lam * δ_sp / (4 * (1 - lam) + 4) := min_le_right _ _
        have h1 : ((1 - lam) / lam) * γ ≤ δ_sp / 4 := by
          calc ((1 - lam) / lam) * γ ≤ ((1 - lam) / lam) * (lam * δ_sp / (4 * (1 - lam) + 4)) :=
                mul_le_mul_of_nonneg_left hγ_le (by positivity)
            _ = δ_sp * ((1 - lam) / (4 * (1 - lam) + 4)) := by field_simp [hlam0.ne']
            _ ≤ δ_sp * (1 / 4) := mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)) hδsp_pos.le
            _ = δ_sp / 4 := by ring
        dsimp [gap_sp]; linarith [hV_Q1.1]
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hmi_lim (gap_sp / 2) (by linarith)
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hkl_lim (ε / 4) (by linarith)
      obtain ⟨K₃, hK₃⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hn2_inf N)
      -- Also require `n_seq (φ k)` large enough that polynomial & rounding factors are absorbed into `gap_sp / 4` and `τ / 2`!
      set c_sl := min (gap_sp / 4) (min (τ * (1 - lam) / 4) (ε * (1 - lam) / 16))
      have hc_sl_pos : 0 < c_sl := lt_min (by linarith) (lt_min (by positivity) (by positivity))
      set D_sl := Fintype.card X * Fintype.card Y + Fintype.card X + 2
      have hpoly_sl : Filter.Tendsto (fun m : ℕ => (256 : ℝ) * ((m : ℝ) + 1) ^ D_sl * (2 : ℝ) ^ (-(m : ℝ) * (lam * c_sl)))
          Filter.atTop (nhds 0) :=
        tendsto_const_mul_pow_two_neg 256 D_sl (mul_pos hlam0 hc_sl_pos)
      obtain ⟨N_poly, hNpoly⟩ := Metric.tendsto_atTop.mp hpoly_sl (1 / 2) (by norm_num)
      -- Also ensure `1 / n` rounding of `n₁ = ⌊lam n⌋` is small compared to `τ * (1 - lam) / 4` and `gap_sp / 4`
      set M_const := max (|E_sp_ub| + |E| + |E2_cand| + |r₁| + |r₂| + |γ| + τ + 4) 1
      obtain ⟨K₄, hK₄⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hn_inf (max N_poly (Nat.ceil (8 * M_const / (lam * c_sl)) + 10)))
      set k₀ := max K₁ (max K₂ (max K₃ K₄))
      set k := ψ k₀
      have hk_ge_k0 : k₀ ≤ k := StrictMono.id_le hψ_strict k₀
      set n := n_seq (φ k); set n₁ := n1_seq (φ k); set n₂ := n2_seq (φ k)
      have hn_ge_poly : N_poly ≤ n := le_trans (le_max_left _ _) (hK₄ k (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hk_ge_k0))
      have hn_ge_const : 8 * M_const / (lam * c_sl) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_add_right _ 10) (le_trans (le_max_right _ _) (hK₄ k (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hk_ge_k0))))
      have hpoly_k : (256 : ℝ) * ((n : ℝ) + 1) ^ D_sl * (2 : ℝ) ^ (-(n : ℝ) * (lam * c_sl)) < 1 / 2 := by
        have := hNpoly n hn_ge_poly; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hn_pos (φ k))
      have hn1_r : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (hn1_pos (φ k))
      have hn2_r : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (hn2_pos (φ k))
      have hadd_r : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := by exact_mod_cast hadd_seq (φ k)
      have hn1_le_lam : (n₁ : ℝ) ≤ lam * (n : ℝ) := by dsimp only [n₁, n]; rw [hn1_eq (φ k)]; exact Nat.floor_le (by positivity)
      have hn1_ge_lam : lam * (n : ℝ) - 1 < (n₁ : ℝ) := by dsimp only [n₁, n]; rw [hn1_eq (φ k)]; linarith [Nat.lt_floor_add_one (lam * (n_seq (φ k) : ℝ))]
      have hmi_k : mutualInfo (J_seq (φ k)) < V.mutualInfo Q1Star + gap_sp / 2 := by
        have := hK₁ k (le_trans (le_max_left _ _) hk_ge_k0); rw [Real.dist_eq, abs_lt] at this; linarith
      have hkl_k : klDivergence (J_seq (φ k)) (W.joint (Q1_seq (φ k))) < E_sp_ub := by
        have := hK₂ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk_ge_k0); rw [Real.dist_eq, abs_lt] at this
        dsimp [E_sp_ub]; linarith [hV_Q1.2]
      -- Verify `hsmall` hypothesis of `hmain_seq (φ k)`
      have hsmall_ok : (Nat.ceil ((2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ))) : ℝ) /
          ((Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) : ℝ) / (8 * ((n₁ : ℝ) + 1) ^ (Fintype.card X))) *
          ((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) * (2 : ℝ) ^ ((n₁ : ℝ) * mutualInfo (J_seq (φ k))) ≤ 1 / 2 := by
        have hL_le : (Nat.ceil ((2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ))) : ℝ) ≤ 2 * (2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ)) := by
          have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ)))
          have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ)) := Real.one_le_rpow one_le_two (by positivity)
          linarith
        have hM_ge : (2 : ℝ) ^ ((n : ℝ) * r) ≤ (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) : ℝ) := Nat.le_ceil _
        have hpow_le : (n₁ : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith
        have hexp_diff : (n₂ : ℝ) * (r₁ + γ) - (n : ℝ) * r + (n₁ : ℝ) * mutualInfo (J_seq (φ k)) ≤ -(n : ℝ) * (lam * c_sl) := by
          have hc_le : c_sl ≤ gap_sp / 4 := min_le_left _ _
          have h1 : (n : ℝ) * (lam * c_sl) ≥ 8 * M_const := (div_le_iff₀ (mul_pos hlam0 hc_sl_pos)).mp hn_ge_const
          have hM_ge_terms : |r₁| + |r₂| + |γ| + 4 ≤ M_const := by
            have : |E_sp_ub| ≥ 0 := abs_nonneg _; have : |E| ≥ 0 := abs_nonneg _
            have : |E2_cand| ≥ 0 := abs_nonneg _
            exact le_trans (by linarith) (le_max_left _ _)
          have hr1_abs : r₁ ≤ |r₁| := le_abs_self _; have hr2_abs : r₂ ≤ |r₂| := le_abs_self _; have hγ_abs : γ ≤ |γ| := le_abs_self _
          have hn2_err : (n₂ : ℝ) ≤ (1 - lam) * (n : ℝ) + 1 := by linarith
          have hmi_nn : 0 ≤ mutualInfo (J_seq (φ k)) := mutualInfo_nonneg _
          have hgap_alg : (1 - lam) * (r₁ + γ) - r + lam * (V.mutualInfo Q1Star + gap_sp / 2) ≤ -lam * (gap_sp / 2) := by
            rw [hr_eq]
            have h2 := mul_lt_mul_of_pos_left hmi_margin hlam0
            have h3 : lam * (r₂ - ((1 - lam) / lam) * γ) = lam * r₂ - (1 - lam) * γ := by field_simp [hlam0.ne']
            linarith
          have h1' : (n₂ : ℝ) * (r₁ + γ) ≤ ((1 - lam) * (n : ℝ)) * (r₁ + γ) + (r₁ + γ) := by
            have h0 : 0 ≤ r₁ + γ := by linarith
            nlinarith [hn2_err]
          have h2' : (n₁ : ℝ) * mutualInfo (J_seq (φ k)) ≤ (lam * (n : ℝ)) * (V.mutualInfo Q1Star + gap_sp / 2) := by
            have h_mi_lt : mutualInfo (J_seq (φ k)) ≤ V.mutualInfo Q1Star + gap_sp / 2 := hmi_k.le
            have h_v_nn : 0 ≤ V.mutualInfo Q1Star + gap_sp / 2 := by linarith [hmi_nn, hmi_k]
            calc (n₁ : ℝ) * mutualInfo (J_seq (φ k))
                ≤ (n₁ : ℝ) * (V.mutualInfo Q1Star + gap_sp / 2) := mul_le_mul_of_nonneg_left h_mi_lt hn1_r.le
              _ ≤ (lam * (n : ℝ)) * (V.mutualInfo Q1Star + gap_sp / 2) := mul_le_mul_of_nonneg_right hn1_le_lam h_v_nn
          have h3' : r₁ + γ ≤ M_const := by linarith [hr1_abs, hγ_abs, hM_ge_terms]
          have h4' : M_const ≤ (n : ℝ) * (lam * (gap_sp / 4)) := by
            have : c_sl ≤ gap_sp / 4 := hc_le
            have : (n : ℝ) * (lam * c_sl) ≤ (n : ℝ) * (lam * (gap_sp / 4)) := by nlinarith [hn_r, hlam0]
            linarith [h1, show (0 : ℝ) ≤ M_const by linarith [le_max_right (|E_sp_ub| + |E| + |E2_cand| + |r₁| + |r₂| + |γ| + τ + 4) 1]]
          nlinarith [hgap_alg, hn_r, hlam0, hc_le]
        calc (Nat.ceil ((2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ))) : ℝ) /
              ((Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) : ℝ) / (8 * ((n₁ : ℝ) + 1) ^ (Fintype.card X))) *
              ((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) * (2 : ℝ) ^ ((n₁ : ℝ) * mutualInfo (J_seq (φ k)))
            ≤ (2 * (2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ))) /
              ((2 : ℝ) ^ ((n : ℝ) * r) / (8 * ((n₁ : ℝ) + 1) ^ (Fintype.card X))) *
              ((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) * (2 : ℝ) ^ ((n₁ : ℝ) * mutualInfo (J_seq (φ k))) := by
              gcongr
          _ = 16 * ((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y + Fintype.card X) *
              (2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ) - (n : ℝ) * r + (n₁ : ℝ) * mutualInfo (J_seq (φ k))) := by
              rw [div_div_eq_mul_div, pow_add]
              have h2 : (2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ)) / (2 : ℝ) ^ ((n : ℝ) * r) * (2 : ℝ) ^ ((n₁ : ℝ) * mutualInfo (J_seq (φ k))) =
                  (2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ) - (n : ℝ) * r + (n₁ : ℝ) * mutualInfo (J_seq (φ k))) := by
                rw [← Real.rpow_sub two_pos, ← Real.rpow_add two_pos]
              rw [← h2]; ring
          _ ≤ 256 * ((n : ℝ) + 1) ^ D_sl * (2 : ℝ) ^ (-(n : ℝ) * (lam * c_sl)) := by
              refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_diff) (by positivity) (by positivity)
              have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
              have hpow1 : ((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y + Fintype.card X) ≤ ((n : ℝ) + 1) ^ D_sl :=
                le_trans (pow_le_pow_left₀ (by positivity) hpow_le _) (pow_le_pow_right₀ hge1 (by dsimp [D_sl]; omega))
              nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ D_sl by positivity]
          _ ≤ 1 / 2 := hpoly_k.le
      have hprod_ineq := hmain_seq (φ k) hsmall_ok
      -- Wait: `Qn' n₂` might pick a different `k'` with `n2_seq (φ k') = n₂`!
      -- Instead of `Qn'` by `Classical.choose`, just pass `n₂` and check `Qn' n₂` — wait: if `n2_seq (φ k)` is strictly increasing on a sub-subsequence, `Classical.choose` ALWAYS picks `k`!
      -- Even simpler: refine `φ` to a strictly increasing subsequence of `n2_seq (φ k)`? No, we can define `Qn'` directly as `Q2_seq (φ k)` at `n₂` by picking `φ` with `n2_seq (φ k)` strictly increasing!
      -- Let's check: does `hmain_seq` give `ccMinError W n₂ (Q2_seq (φ k)) (L + 1) ≤ 2^(-n₂ * (E2_cand - τ))`?
      have hcc_L_le : ccMinError W n₂ (Q2_seq (φ k)) (Nat.ceil ((2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ)))) ≤
          (2 : ℝ) ^ (-(n₂ : ℝ) * (E2_cand - τ)) := by
        -- Monotonicity in `M`: `ccMinError ... L ≤ ccMinError ... (L + 1)`
        have hmono : ccMinError W n₂ (Q2_seq (φ k)) (Nat.ceil ((2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ)))) ≤
            ccMinError W n₂ (Q2_seq (φ k)) (Nat.ceil ((2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ))) + 1) := by
          obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp (hQ2_m (φ k))
          exact ccMinError_mono_M W n₂ (Q2_seq (φ k)) (Nat.ceil_pos.mpr (by positivity)) (Nat.le_succ _)
            ⟨x₀, fun a => by
              have hpmf : (Q2_seq (φ k)).pmf a = (typeCount x₀ a : ℝ) / (n₂ : ℝ) := by
                rw [← hx₀]; rfl
              rw [hpmf, mul_div_cancel₀ _ hn2_r.ne']⟩
        refine le_trans hmono ?_
        -- Divide `hprod_ineq` by `(1/4) * (n₁+1)^{-|X||Y|} * 2^{-n₁ D(J ‖ Q₁ × W)}`
        have hcc_ub : ccMinError W n₂ (Q2_seq (φ k)) (Nat.ceil ((2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ))) + 1) ≤
            12 * ((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) *
              (2 : ℝ) ^ ((n₁ : ℝ) * klDivergence (J_seq (φ k)) (W.joint (Q1_seq (φ k))) - (n : ℝ) * (E - ε_n)) := by
          have hpos_d : 0 < (1 / 4 : ℝ) * ((((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y))⁻¹ *
              (2 : ℝ) ^ (-(n₁ : ℝ) * klDivergence (J_seq (φ k)) (W.joint (Q1_seq (φ k))))) := by positivity
          have h1 : ccMinError W n₂ (Q2_seq (φ k)) (Nat.ceil ((2 : ℝ) ^ ((n₂ : ℝ) * (r₁ + γ))) + 1) *
              ((1 / 4 : ℝ) * ((((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y))⁻¹ *
                (2 : ℝ) ^ (-(n₁ : ℝ) * klDivergence (J_seq (φ k)) (W.joint (Q1_seq (φ k)))))) ≤
              3 * (2 : ℝ) ^ (-(n : ℝ) * (E - ε_n)) := by linarith
          have h2 := (le_div_iff₀ hpos_d).mpr h1
          refine le_trans h2 (le_of_eq ?_)
          rw [← div_div, ← div_div, div_inv_eq_mul,
            show 3 * (2 : ℝ) ^ (-(n : ℝ) * (E - ε_n)) / (1 / 4 : ℝ) * ((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) /
              (2 : ℝ) ^ (-(n₁ : ℝ) * klDivergence (J_seq (φ k)) (W.joint (Q1_seq (φ k)))) =
              12 * ((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) *
              ((2 : ℝ) ^ (-(n : ℝ) * (E - ε_n)) / (2 : ℝ) ^ (-(n₁ : ℝ) * klDivergence (J_seq (φ k)) (W.joint (Q1_seq (φ k))))) by ring,
            ← Real.rpow_sub two_pos]
          congr 2; ring
        refine le_trans hcc_ub ?_
        have hpoly_le1 : 12 * ((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) * (2 : ℝ) ^ (-(n : ℝ) * (lam * c_sl)) ≤ 1 := by
          have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
          have hpow1 : ((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) ≤ ((n : ℝ) + 1) ^ D_sl :=
            le_trans (pow_le_pow_left₀ (by positivity) (by linarith) _) (pow_le_pow_right₀ hge1 (by dsimp [D_sl]; omega))
          nlinarith [hpoly_k, show (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * (lam * c_sl)) by positivity]
        have hexp_le : (n₁ : ℝ) * E_sp_ub - (n : ℝ) * (E - ε_n) + (n : ℝ) * (lam * c_sl) ≤ -(n₂ : ℝ) * (E2_cand - τ) := by
          have hc1 : c_sl ≤ τ * (1 - lam) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
          have hc2 : c_sl ≤ ε * (1 - lam) / 16 := le_trans (min_le_right _ _) (min_le_right _ _)
          have h1 : 8 * M_const ≤ (n : ℝ) * (lam * c_sl) := (div_le_iff₀ (mul_pos hlam0 hc_sl_pos)).mp hn_ge_const
          have hE_sp_nn : 0 ≤ E_sp_ub := by
            have hsp_nn : 0 ≤ ccSpherePackingExp W Q r₂ :=
              Real.sInf_nonneg (by rintro _ ⟨V', _, rfl⟩
                                   exact Finset.sum_nonneg fun x _ => mul_nonneg (Q.nonneg x)
                                     (klDivergence_nonneg _ _ (fun y hy => by exfalso; exact (hWpos x y).ne' hy)))
            dsimp [E_sp_ub]; linarith
          have hbase : (lam * (n : ℝ)) * E_sp_ub - (n : ℝ) * (E - ε_n) =
              -((1 - lam) * (n : ℝ)) * (E2_cand + ε / 8) := by
            dsimp [E2_cand, ε_n]; field_simp [h1lam.ne']; ring
          have hdiff_n1 : (n₁ : ℝ) * E_sp_ub ≤ (lam * (n : ℝ)) * E_sp_ub := mul_le_mul_of_nonneg_right hn1_le_lam hE_sp_nn
          have hdiff_n2 : -((1 - lam) * (n : ℝ)) * (E2_cand - τ) - (-(n₂ : ℝ) * (E2_cand - τ)) =
              (lam * (n : ℝ) - (n₁ : ℝ)) * (E2_cand - τ) := by
            have hn2_sub : (n₂ : ℝ) - (1 - lam) * (n : ℝ) = lam * (n : ℝ) - (n₁ : ℝ) := by linarith [hadd_r]
            calc -((1 - lam) * (n : ℝ)) * (E2_cand - τ) - (-(n₂ : ℝ) * (E2_cand - τ))
                = ((n₂ : ℝ) - (1 - lam) * (n : ℝ)) * (E2_cand - τ) := by ring
              _ = (lam * (n : ℝ) - (n₁ : ℝ)) * (E2_cand - τ) := by rw [hn2_sub]
          have hM_ge_E2 : |E2_cand| + τ ≤ M_const := by
            have : |E_sp_ub| ≥ 0 := abs_nonneg _; have : |E| ≥ 0 := abs_nonneg _
            have : |r₁| ≥ 0 := abs_nonneg _; have : |r₂| ≥ 0 := abs_nonneg _; have : |γ| ≥ 0 := abs_nonneg _
            exact le_trans (by linarith) (le_max_left _ _)
          have hrem_le : (lam * (n : ℝ) - (n₁ : ℝ)) * (E2_cand - τ) ≤ M_const := by
            have h01 : 0 ≤ lam * (n : ℝ) - (n₁ : ℝ) ∧ lam * (n : ℝ) - (n₁ : ℝ) ≤ 1 := ⟨by linarith, by linarith⟩
            have hE2_abs : E2_cand - τ ≤ |E2_cand| + τ := by linarith [le_abs_self E2_cand]
            have hM_pos : 0 ≤ M_const := le_trans zero_le_one (le_max_right _ _)
            nlinarith [h01.1, h01.2, hE2_abs, hM_ge_E2]
          have hlam_c : (n : ℝ) * (lam * c_sl) ≤ ((1 - lam) * (n : ℝ)) * (ε / 16) := by
            have hlc : lam * c_sl ≤ (1 - lam) * (ε / 16) := by nlinarith only [hc2, hlam1, hlam0, hc_sl_pos]
            nlinarith only [hlc, hn_r]
          have hrem_c : M_const ≤ ((1 - lam) * (n : ℝ)) * (ε / 16) := by
            have hM_pos : 0 ≤ M_const := le_trans zero_le_one (le_max_right _ _)
            linarith only [h1, hlam_c, hM_pos]
          have hτ_term : 0 ≤ ((1 - lam) * (n : ℝ)) * τ := by positivity
          linarith only [hdiff_n1, hbase, hdiff_n2, hrem_le, hlam_c, hrem_c, hτ_term]
        have hkl_le_exp : (2 : ℝ) ^ ((n₁ : ℝ) * klDivergence (J_seq (φ k)) (W.joint (Q1_seq (φ k))) - (n : ℝ) * (E - ε_n)) ≤
            (2 : ℝ) ^ ((n₁ : ℝ) * E_sp_ub - (n : ℝ) * (E - ε_n)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith only [hkl_k, hn1_r])
        calc 12 * ((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) *
              (2 : ℝ) ^ ((n₁ : ℝ) * klDivergence (J_seq (φ k)) (W.joint (Q1_seq (φ k))) - (n : ℝ) * (E - ε_n))
            ≤ (12 * ((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y) * (2 : ℝ) ^ (-(n : ℝ) * (lam * c_sl))) *
              (2 : ℝ) ^ ((n₁ : ℝ) * E_sp_ub - (n : ℝ) * (E - ε_n) + (n : ℝ) * (lam * c_sl)) := by
              rw [mul_assoc (12 * ((n₁ : ℝ) + 1) ^ (Fintype.card X * Fintype.card Y)), ← Real.rpow_add two_pos,
                show -(n : ℝ) * (lam * c_sl) + ((n₁ : ℝ) * E_sp_ub - (n : ℝ) * (E - ε_n) + (n : ℝ) * (lam * c_sl)) =
                  (n₁ : ℝ) * E_sp_ub - (n : ℝ) * (E - ε_n) by ring]
              exact mul_le_mul_of_nonneg_left hkl_le_exp (by positivity)
          _ ≤ 1 * (2 : ℝ) ^ (-(n₂ : ℝ) * (E2_cand - τ)) :=
              mul_le_mul hpoly_le1 (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le) (by positivity) zero_le_one
          _ = _ := one_mul _
      refine ⟨n₂, hK₃ k (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hk_ge_k0),
        hn2_pos (φ k), ?_, ?_⟩
      · rw [hQn'_at k₀]; exact hQ2_m (φ k)
      · rw [hQn'_at k₀]; exact hcc_L_le
    have hbdd_E2 := upperCCReliability_bddAbove W hWpos Q2Star (by linarith : 0 < r₁ + γ)
    have hE2_le : E2_cand ≤ upperCCReliability W Q2Star (r₁ + γ) := le_csSup hbdd_E2 hmem_E2
    have hcomb : E2_cand ≤ E_u Q r₁ + ε / 4 := le_trans hE2_le (le_trans hEu_ub_Q2 hEu_Q2)
    have hmul := mul_le_mul_of_nonneg_left hcomb h1lam.le
    dsimp only [E2_cand, E_sp_ub] at hmul
    have hcancel : (1 - lam) * ((E - lam * (ccSpherePackingExp W Q r₂ + ε / 2)) / (1 - lam) - ε / 4) =
        E - lam * (ccSpherePackingExp W Q r₂ + ε / 2) - (1 - lam) * (ε / 4) := by field_simp [h1lam.ne']
    rw [hcancel] at hmul
    nlinarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    -- Show `0 ≤ (1 - lam) * E_u Q r₁ + lam * ccSpherePackingExp W Q r₂`?
    -- Wait: if the set is empty, `sSup ∅ = 0`, and `E_u Q r₁ ≥ 0` (since `0 ∈ upperCCReliability W Q (r₁ + ...)`!) and `ccSpherePackingExp ≥ 0`!
    have hsp_nn : 0 ≤ ccSpherePackingExp W Q r₂ :=
      Real.sInf_nonneg (by
        rintro _ ⟨V', _, rfl⟩
        exact Finset.sum_nonneg fun x _ => mul_nonneg (Q.nonneg x)
          (klDivergence_nonneg _ _ (fun y hy => by exfalso; exact (hWpos x y).ne' hy)))
    have hEu_nn : 0 ≤ E_u Q r₁ := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨δ, hδ, hspec⟩ := hEu_usc ε hε
      have h0_mem : (0 : ℝ) ∈ {E : ℝ | ∃ (Qn : ℕ → ProbDist X),
          (∀ x : X, Filter.Tendsto (fun n => (Qn n).pmf x) Filter.atTop (nhds (Q.pmf x))) ∧
          ∀ τ > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ hn : 0 < n,
            Qn n ∈ typesSet X hn ∧
            ccMinError W n (Qn n) (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * (r₁ + δ / 2)))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - τ))} := by
        obtain ⟨Qn, hQn_t, hQn_l⟩ := exists_types_tendsto Q
        refine ⟨Qn, hQn_l, fun τ hτ N => ⟨max N 1, le_max_left _ _, by omega, hQn_t (max N 1) (by omega), ?_⟩⟩
        set n := max N 1; set M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * (r₁ + δ / 2)))
        obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp (hQn_t n (by omega))
        have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
        have hle1 : ccMinError W n (Qn n) M ≤ 1 := by
          unfold ccMinError
          have hx₀_cnt : ∀ a : X, (typeCount x₀ a : ℝ) = (n : ℝ) * (Qn n).pmf a := fun a => by
            have hpmf : (empiricalType (by omega : 0 < n) x₀).pmf a = (typeCount x₀ a : ℝ) / (n : ℝ) := rfl
            rw [← hx₀, hpmf]; field_simp [(Nat.cast_pos.mpr (by omega : 0 < n)).ne']
          refine le_trans (csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact dmcAvgError_nonneg W n M _ _⟩
            ⟨fun _ => x₀, fun _ => ⟨0, hM_pos⟩, fun _ => hx₀_cnt, rfl⟩) ?_
          unfold dmcAvgError
          rw [if_neg hM_pos.ne', one_div_mul_eq_div, div_le_one (Nat.cast_pos.mpr hM_pos)]
          calc _ ≤ ∑ _m : Fin M, (1 : ℝ) := Finset.sum_le_sum fun m _ => by
                calc _ ≤ ∑ y : Fin n → Y, (W.power n).trans x₀ y := Finset.sum_le_sum fun y _ => by split_ifs; exact le_rfl; exact (W.power n).nonneg _ _
                  _ = 1 := (W.power n).sum_one x₀
            _ = (M : ℝ) := by simp
        exact le_trans hle1 (Real.one_le_rpow one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
      have h0_le : 0 ≤ E_u Q (r₁ + δ / 2) := by
        have h1 := hEu_ub Q (r₁ + δ / 2) (by linarith)
        have hbdd0 := upperCCReliability_bddAbove W hWpos Q (by linarith : 0 < r₁ + δ / 2)
        exact le_trans (le_csSup hbdd0 h0_mem) h1
      have h2 := hspec Q (r₁ + δ / 2) (by simp; linarith) (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
      linarith
    nlinarith

/-! ### Theorem 6(c): `DSBS(p)` Closed-Form `E_sp` and MRRW1 Straight-Line Transfer -/

/-- Doubly symmetric binary source `DSBS(p)` with `P(0,0) = P(1,1) = (1 - p) / 2` and
    `P(0,1) = P(1,0) = p / 2`. -/
noncomputable def dsbs (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) : ProbDist (Bool × Bool) where
  pmf := fun xy => if xy.1 = xy.2 then (1 - p) / 2 else p / 2
  nonneg := fun xy => by split_ifs <;> linarith
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_bool]
    ring

lemma dsbs_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∀ x y : Bool, 0 < (dsbs p hp0 hp1).pmf (x, y) := fun x y => by
  dsimp [dsbs]; split_ifs <;> linarith

lemma dsbs_fst {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    (dsbs p hp0 hp1).fst = ProbDist.uniform := by
  apply probDist_eq_of_pmf_eq''; intro x; unfold ProbDist.fst ProbDist.uniform dsbs
  cases x <;> simp [Fintype.sum_bool] <;> ring

lemma dsbs_snd {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    (dsbs p hp0 hp1).snd = ProbDist.uniform := by
  apply probDist_eq_of_pmf_eq''; intro y; unfold ProbDist.snd ProbDist.uniform dsbs
  cases y <;> simp [Fintype.sum_bool] <;> ring

lemma swapDist_dsbs {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    swapDist (dsbs p hp0 hp1) = dsbs p hp0 hp1 := by
  apply probDist_eq_of_pmf_eq''; rintro ⟨x, y⟩; unfold swapDist dsbs
  cases x <;> cases y <;> simp

lemma condChannelYgivenX_dsbs {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    condChannelYgivenX (dsbs p hp0 hp1) (dsbs_pos hp0 hp1) = bsc p hp0.le (by linarith) := by
  apply dmc_eq_of_trans_eq; intro x y; dsimp [condChannelYgivenX, bsc]
  have hfst : (dsbs p hp0 hp1).fst.pmf x = 1 / 2 := by
    rw [dsbs_fst]; simp [ProbDist.uniform]
  rw [hfst]; dsimp [dsbs]; cases x <;> cases y <;> simp <;> ring

lemma shannonEntropy_uniform_bool : shannonEntropy (ProbDist.uniform : ProbDist Bool) = 1 := by
  rw [shannonEntropy_eq_neg_ite_st]
  have hpmf : ∀ b : Bool, (ProbDist.uniform : ProbDist Bool).pmf b = 1 / 2 := fun _ => by
    simp [ProbDist.uniform]
  have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hlog : log2 (1 / 2 : ℝ) = -1 := by rw [one_div, log2_inv_st two_pos, log2_two]
  simp_rw [Fintype.sum_bool, hpmf, if_neg h12, hlog]; ring

/-- Symmetrized binary joint distribution `Q̃(x, y) = a / 2` if `x = y`, `(1 - a) / 2` if `x ≠ y`,
    where `a = Q(false, false) + Q(true, true)`. -/
private noncomputable def symBoolDist (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : ProbDist (Bool × Bool) where
  pmf := fun xy => if xy.1 = xy.2 then a / 2 else (1 - a) / 2
  nonneg := fun xy => by split_ifs <;> linarith
  sum_one := by rw [Fintype.sum_prod_type]; simp [Fintype.sum_bool]; ring

private lemma symBoolDist_fst {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (symBoolDist a ha0 ha1).fst = ProbDist.uniform := by
  apply probDist_eq_of_pmf_eq''; intro x; unfold ProbDist.fst ProbDist.uniform symBoolDist
  cases x <;> simp [Fintype.sum_bool] <;> ring

private lemma symBoolDist_snd {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (symBoolDist a ha0 ha1).snd = ProbDist.uniform := by
  apply probDist_eq_of_pmf_eq''; intro y; unfold ProbDist.snd ProbDist.uniform symBoolDist
  cases y <;> simp [Fintype.sum_bool] <;> ring

private lemma shannonEntropy_symBoolDist {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    shannonEntropy (symBoolDist a ha0 ha1) = 1 + binaryEntropy a := by
  rw [shannonEntropy_eq_neg_ite_st]
  unfold symBoolDist binaryEntropy negPLogP
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  have h1 : (if a / 2 = 0 then (0 : ℝ) else a / 2 * log2 (a / 2)) +
      (if a / 2 = 0 then 0 else a / 2 * log2 (a / 2)) =
      (if a = 0 then 0 else a * log2 a) - a := by
    by_cases ha : a = 0
    · simp [ha]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
      have ha2 : a / 2 ≠ 0 := by positivity
      rw [if_neg ha2, if_neg ha, log2_div ha_pos two_pos, log2_two]; ring
  have h2 : (if (1 - a) / 2 = 0 then (0 : ℝ) else (1 - a) / 2 * log2 ((1 - a) / 2)) +
      (if (1 - a) / 2 = 0 then 0 else (1 - a) / 2 * log2 ((1 - a) / 2)) =
      (if 1 - a = 0 then 0 else (1 - a) * log2 (1 - a)) - (1 - a) := by
    by_cases hb : 1 - a = 0
    · simp [hb]
    · have hb_pos : 0 < 1 - a := lt_of_le_of_ne (by linarith) (Ne.symm hb)
      have hb2 : (1 - a) / 2 ≠ 0 := by positivity
      rw [if_neg hb2, if_neg hb, log2_div hb_pos two_pos, log2_two]; ring
  by_cases ha : a = 0
  · subst ha
    have hlog : log2 (1 / 2 : ℝ) = -1 := by rw [one_div, log2_inv_st two_pos, log2_two]
    norm_num [hlog, log2_one_st]
  · by_cases ha' : a = 1
    · subst ha'
      have hlog : log2 (1 / 2 : ℝ) = -1 := by rw [one_div, log2_inv_st two_pos, log2_two]
      norm_num [hlog, log2_one_st]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
      have hb_pos : 0 < 1 - a := lt_of_le_of_ne (by linarith) (fun h => ha' (by linarith))
      have hsub_ne : 1 - a ≠ 0 := hb_pos.ne'
      rw [if_neg ha] at h1
      rw [if_neg hsub_ne] at h2
      rw [if_neg (not_le.mpr ha_pos), if_neg (not_le.mpr hb_pos)]
      linarith

private lemma kl_symBoolDist_pythagorean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (Q : ProbDist (Bool × Bool)) :
    let a := Q.pmf (false, false) + Q.pmf (true, true)
    have ha0 : 0 ≤ a := add_nonneg (Q.nonneg _) (Q.nonneg _)
    have ha1 : a ≤ 1 := by
      have hsum := Q.sum_one; rw [Fintype.sum_prod_type] at hsum; simp only [Fintype.sum_bool] at hsum
      linarith [Q.nonneg (false, true), Q.nonneg (true, false)]
    let Qtilde := symBoolDist a ha0 ha1
    klDivergence Q Qtilde = shannonEntropy Qtilde - shannonEntropy Q ∧
    klDivergence Q (dsbs p hp0 hp1) = klDivergence Q Qtilde + klDivergence Qtilde (dsbs p hp0 hp1) := by
  intro a ha0 ha1 Qtilde
  have hsumQ := Q.sum_one; rw [Fintype.sum_prod_type] at hsumQ; simp only [Fintype.sum_bool] at hsumQ
  have hb_eq : Q.pmf (false, true) + Q.pmf (true, false) = 1 - a := by dsimp [a]; linarith
  have hQT_pos : ∀ xy : Bool × Bool, 0 < Q.pmf xy → 0 < Qtilde.pmf xy := fun xy hq => by
    rcases xy with ⟨x, y⟩; cases x <;> cases y <;> dsimp [Qtilde, symBoolDist, a]
    · linarith [Q.nonneg (true, true)]
    · linarith [Q.nonneg (true, false)]
    · linarith [Q.nonneg (false, true)]
    · linarith [Q.nonneg (false, false)]
  have hkl_id1 : klDivergence Q Qtilde = shannonEntropy Qtilde - shannonEntropy Q := by
    rw [shannonEntropy_eq_neg_ite_st Qtilde, shannonEntropy_eq_neg_ite_st Q]
    unfold klDivergence
    have h1 : ∑ xy : Bool × Bool, (if Q.pmf xy ≤ 0 then 0 else Q.pmf xy * log2 (Q.pmf xy / Qtilde.pmf xy)) =
        (∑ xy : Bool × Bool, if Q.pmf xy = 0 then 0 else Q.pmf xy * log2 (Q.pmf xy)) -
        (∑ xy : Bool × Bool, if Q.pmf xy = 0 then 0 else Q.pmf xy * log2 (Qtilde.pmf xy)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases hq : Q.pmf xy = 0
      · simp [hq]
      · have hq_pos : 0 < Q.pmf xy := lt_of_le_of_ne (Q.nonneg xy) (Ne.symm hq)
        rw [if_neg (not_le.mpr hq_pos), if_neg hq, if_neg hq, log2_div hq_pos (hQT_pos xy hq_pos)]; ring
    have h2 : ∑ xy : Bool × Bool, (if Q.pmf xy = 0 then 0 else Q.pmf xy * log2 (Qtilde.pmf xy)) =
        ∑ xy : Bool × Bool, (if Qtilde.pmf xy = 0 then 0 else Qtilde.pmf xy * log2 (Qtilde.pmf xy)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Qtilde, symBoolDist, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      have ha_part : (if Q.pmf (false, false) = 0 then 0 else Q.pmf (false, false) * log2 (a / 2)) +
          (if Q.pmf (true, true) = 0 then 0 else Q.pmf (true, true) * log2 (a / 2)) =
          (if a / 2 = 0 then 0 else a / 2 * log2 (a / 2)) + (if a / 2 = 0 then 0 else a / 2 * log2 (a / 2)) := by
        by_cases ha : a = 0
        · have h00 : Q.pmf (false, false) = 0 := by linarith [Q.nonneg (false, false), Q.nonneg (true, true)]
          have h11 : Q.pmf (true, true) = 0 := by linarith [Q.nonneg (false, false), Q.nonneg (true, true)]
          simp [ha, h00, h11]
        · have ha2 : a / 2 ≠ 0 := by intro h; exact ha (by linarith)
          rw [if_neg ha2]
          by_cases h00 : Q.pmf (false, false) = 0 <;> by_cases h11 : Q.pmf (true, true) = 0
          · exfalso; exact ha (by dsimp [a]; linarith)
          · simp only [h00, ↓reduceIte, if_neg h11, zero_add]; dsimp [a]; rw [h00, zero_add]; ring
          · simp only [if_neg h00, h11, ↓reduceIte, add_zero]; dsimp [a]; rw [h11, add_zero]; ring
          · simp only [if_neg h00, if_neg h11]; dsimp [a]; ring
      have hb_part : (if Q.pmf (false, true) = 0 then 0 else Q.pmf (false, true) * log2 ((1 - a) / 2)) +
          (if Q.pmf (true, false) = 0 then 0 else Q.pmf (true, false) * log2 ((1 - a) / 2)) =
          (if (1 - a) / 2 = 0 then 0 else (1 - a) / 2 * log2 ((1 - a) / 2)) +
          (if (1 - a) / 2 = 0 then 0 else (1 - a) / 2 * log2 ((1 - a) / 2)) := by
        by_cases hb : 1 - a = 0
        · have h01 : Q.pmf (false, true) = 0 := by linarith [Q.nonneg (false, true), Q.nonneg (true, false)]
          have h10 : Q.pmf (true, false) = 0 := by linarith [Q.nonneg (false, true), Q.nonneg (true, false)]
          simp [hb, h01, h10]
        · have hb2 : (1 - a) / 2 ≠ 0 := by intro h; exact hb (by linarith)
          rw [if_neg hb2]
          by_cases h01 : Q.pmf (false, true) = 0 <;> by_cases h10 : Q.pmf (true, false) = 0
          · exfalso; exact hb (by linarith)
          · simp only [h01, ↓reduceIte, if_neg h10, zero_add]; have : Q.pmf (true, false) = 1 - a := by linarith
            rw [this]; ring
          · simp only [if_neg h01, h10, ↓reduceIte, add_zero]; have : Q.pmf (false, true) = 1 - a := by linarith
            rw [this]; ring
          · simp only [if_neg h01, if_neg h10]; rw [← add_mul, hb_eq]; ring
      linarith
    linarith
  have hkl_id2 : klDivergence Q (dsbs p hp0 hp1) = klDivergence Q Qtilde + klDivergence Qtilde (dsbs p hp0 hp1) := by
    unfold klDivergence
    have hdiff : ∑ xy : Bool × Bool, (if Q.pmf xy ≤ 0 then 0 else Q.pmf xy * log2 (Q.pmf xy / (dsbs p hp0 hp1).pmf xy)) -
        ∑ xy : Bool × Bool, (if Q.pmf xy ≤ 0 then 0 else Q.pmf xy * log2 (Q.pmf xy / Qtilde.pmf xy)) =
        ∑ xy : Bool × Bool, (if Q.pmf xy = 0 then 0 else Q.pmf xy * log2 (Qtilde.pmf xy / (dsbs p hp0 hp1).pmf xy)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases hq : Q.pmf xy = 0
      · simp [hq]
      · have hq_pos : 0 < Q.pmf xy := lt_of_le_of_ne (Q.nonneg xy) (Ne.symm hq)
        have hqt_pos := hQT_pos xy hq_pos
        have hd_pos := dsbs_pos hp0 hp1 xy.1 xy.2
        rw [if_neg (not_le.mpr hq_pos), if_neg (not_le.mpr hq_pos), if_neg hq,
          log2_div hq_pos hd_pos, log2_div hq_pos hqt_pos, log2_div hqt_pos hd_pos]
        ring
    have hrhs : ∑ xy : Bool × Bool, (if Q.pmf xy = 0 then 0 else Q.pmf xy * log2 (Qtilde.pmf xy / (dsbs p hp0 hp1).pmf xy)) =
        ∑ xy : Bool × Bool, (if Qtilde.pmf xy ≤ 0 then 0 else Qtilde.pmf xy * log2 (Qtilde.pmf xy / (dsbs p hp0 hp1).pmf xy)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Qtilde, symBoolDist, dsbs, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      have ha_part : (if Q.pmf (false, false) = 0 then 0 else Q.pmf (false, false) * log2 (a / 2 / ((1 - p) / 2))) +
          (if Q.pmf (true, true) = 0 then 0 else Q.pmf (true, true) * log2 (a / 2 / ((1 - p) / 2))) =
          (if a / 2 ≤ 0 then 0 else a / 2 * log2 (a / 2 / ((1 - p) / 2))) +
          (if a / 2 ≤ 0 then 0 else a / 2 * log2 (a / 2 / ((1 - p) / 2))) := by
        by_cases ha : a = 0
        · have h00 : Q.pmf (false, false) = 0 := by linarith [Q.nonneg (false, false), Q.nonneg (true, true)]
          have h11 : Q.pmf (true, true) = 0 := by linarith [Q.nonneg (false, false), Q.nonneg (true, true)]
          simp [ha, h00, h11]
        · have ha_pos : 0 < a / 2 := by have : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha); linarith
          rw [if_neg (not_le.mpr ha_pos)]
          by_cases h00 : Q.pmf (false, false) = 0 <;> by_cases h11 : Q.pmf (true, true) = 0
          · exfalso; exact ha (by dsimp [a]; linarith)
          · simp only [h00, ↓reduceIte, if_neg h11, zero_add]; dsimp [a]; rw [h00, zero_add]; ring
          · simp only [if_neg h00, h11, ↓reduceIte, add_zero]; dsimp [a]; rw [h11, add_zero]; ring
          · simp only [if_neg h00, if_neg h11]; dsimp [a]; ring
      have hb_part : (if Q.pmf (false, true) = 0 then 0 else Q.pmf (false, true) * log2 ((1 - a) / 2 / (p / 2))) +
          (if Q.pmf (true, false) = 0 then 0 else Q.pmf (true, false) * log2 ((1 - a) / 2 / (p / 2))) =
          (if (1 - a) / 2 ≤ 0 then 0 else (1 - a) / 2 * log2 ((1 - a) / 2 / (p / 2))) +
          (if (1 - a) / 2 ≤ 0 then 0 else (1 - a) / 2 * log2 ((1 - a) / 2 / (p / 2))) := by
        by_cases hb : 1 - a = 0
        · have h01 : Q.pmf (false, true) = 0 := by linarith [Q.nonneg (false, true), Q.nonneg (true, false)]
          have h10 : Q.pmf (true, false) = 0 := by linarith [Q.nonneg (false, true), Q.nonneg (true, false)]
          simp [hb, h01, h10]
        · have hb_pos : 0 < (1 - a) / 2 := by have : 0 < 1 - a := lt_of_le_of_ne (by linarith) (Ne.symm hb); linarith
          rw [if_neg (not_le.mpr hb_pos)]
          by_cases h01 : Q.pmf (false, true) = 0 <;> by_cases h10 : Q.pmf (true, false) = 0
          · exfalso; exact hb (by linarith)
          · simp only [h01, ↓reduceIte, if_neg h10, zero_add]; have : Q.pmf (true, false) = 1 - a := by linarith
            rw [this]; ring
          · simp only [if_neg h01, h10, ↓reduceIte, add_zero]; have : Q.pmf (false, true) = 1 - a := by linarith
            rw [this]; ring
          · simp only [if_neg h01, if_neg h10]; rw [← add_mul, hb_eq]; ring
      linarith
    linarith
  exact ⟨hkl_id1, hkl_id2⟩

private lemma condEntropy_le_binaryEntropy_diag (Q : ProbDist (Bool × Bool)) :
    condEntropy Q ≤ binaryEntropy (Q.pmf (false, false) + Q.pmf (true, true)) := by
  set a := Q.pmf (false, false) + Q.pmf (true, true)
  have hsumQ := Q.sum_one; rw [Fintype.sum_prod_type] at hsumQ; simp only [Fintype.sum_bool] at hsumQ
  have ha0 : 0 ≤ a := add_nonneg (Q.nonneg _) (Q.nonneg _)
  have ha1 : a ≤ 1 := by linarith [Q.nonneg (false, true), Q.nonneg (true, false)]
  have hb_eq : Q.pmf (false, true) + Q.pmf (true, false) = 1 - a := by dsimp [a]; linarith
  let Qc : ProbDist (Bool × Bool) :=
    { pmf := fun xy => Q.snd.pmf xy.2 * (if xy.1 = xy.2 then a else 1 - a)
      nonneg := fun xy => mul_nonneg (Q.snd.nonneg xy.2) (by split_ifs <;> linarith)
      sum_one := by
        rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
        have hs := Q.snd.sum_one; simp only [Fintype.sum_bool] at hs; linarith }
  have hQc_pos : ∀ xy : Bool × Bool, 0 < Q.pmf xy → 0 < Qc.pmf xy := fun xy hq => by
    have hsnd : 0 < Q.snd.pmf xy.2 := by
      unfold ProbDist.snd
      exact lt_of_lt_of_le hq (Finset.single_le_sum (f := fun x => Q.pmf (x, xy.2)) (fun _ _ => Q.nonneg _) (Finset.mem_univ xy.1))
    rcases xy with ⟨x, y⟩; cases x <;> cases y <;> dsimp [Qc, a]
    · exact mul_pos hsnd (by linarith [Q.nonneg (true, true)])
    · exact mul_pos hsnd (by linarith [Q.nonneg (true, false)])
    · exact mul_pos hsnd (by linarith [Q.nonneg (false, true)])
    · exact mul_pos hsnd (by linarith [Q.nonneg (false, false)])
  have hkl_nn : 0 ≤ klDivergence Q Qc := klDivergence_nonneg Q Qc (fun xy hqc => by
    by_contra hq; exact (hQc_pos xy (lt_of_le_of_ne (Q.nonneg xy) (Ne.symm hq))).ne' hqc)
  have hkl_eq : klDivergence Q Qc = binaryEntropy a - condEntropy Q := by
    unfold klDivergence condEntropy
    rw [shannonEntropy_eq_neg_ite_st Q, shannonEntropy_eq_neg_ite_st Q.snd]
    have hsplit : ∑ xy : Bool × Bool, (if Q.pmf xy ≤ 0 then 0 else Q.pmf xy * log2 (Q.pmf xy / Qc.pmf xy)) =
        (∑ xy : Bool × Bool, if Q.pmf xy = 0 then 0 else Q.pmf xy * log2 (Q.pmf xy)) -
        (∑ xy : Bool × Bool, if Q.pmf xy = 0 then 0 else Q.pmf xy * log2 (Q.snd.pmf xy.2)) -
        (∑ xy : Bool × Bool, if Q.pmf xy = 0 then 0 else Q.pmf xy * log2 (if xy.1 = xy.2 then a else 1 - a)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases hq : Q.pmf xy = 0
      · simp [hq]
      · have hq_pos : 0 < Q.pmf xy := lt_of_le_of_ne (Q.nonneg xy) (Ne.symm hq)
        have hqc_pos := hQc_pos xy hq_pos
        have hsnd : 0 < Q.snd.pmf xy.2 := by
          unfold ProbDist.snd
          exact lt_of_lt_of_le hq_pos (Finset.single_le_sum (f := fun x => Q.pmf (x, xy.2)) (fun _ _ => Q.nonneg _) (Finset.mem_univ xy.1))
        have hif : 0 < (if xy.1 = xy.2 then a else 1 - a) := by
          dsimp [Qc] at hqc_pos; exact pos_of_mul_pos_right hqc_pos hsnd.le
        rw [if_neg (not_le.mpr hq_pos), if_neg hq, if_neg hq, if_neg hq,
          log2_div hq_pos hqc_pos, show Qc.pmf xy = Q.snd.pmf xy.2 * (if xy.1 = xy.2 then a else 1 - a) from rfl,
          log2_mul hsnd hif]
        ring
    have hS2 : ∑ xy : Bool × Bool, (if Q.pmf xy = 0 then 0 else Q.pmf xy * log2 (Q.snd.pmf xy.2)) =
        ∑ y : Bool, (if Q.snd.pmf y = 0 then 0 else Q.snd.pmf y * log2 (Q.snd.pmf y)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : Q.snd.pmf y = 0
      · rw [if_pos hy]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hqx : Q.pmf (x, y) = 0 := by
          have hle := Finset.single_le_sum (f := fun x' => Q.pmf (x', y)) (fun _ _ => Q.nonneg _) (Finset.mem_univ x)
          have hsum : ∑ x' : Bool, Q.pmf (x', y) = Q.snd.pmf y := rfl
          linarith [Q.nonneg (x, y)]
        simp [hqx]
      · rw [if_neg hy]
        have h1 : ∀ x : Bool, (if Q.pmf (x, y) = 0 then 0 else Q.pmf (x, y) * log2 (Q.snd.pmf y)) =
            Q.pmf (x, y) * log2 (Q.snd.pmf y) := fun x => by by_cases h : Q.pmf (x, y) = 0 <;> simp [h]
        simp_rw [h1, ← Finset.sum_mul]; rfl
    have hS3 : -(∑ xy : Bool × Bool, if Q.pmf xy = 0 then 0 else Q.pmf xy * log2 (if xy.1 = xy.2 then a else 1 - a)) =
        binaryEntropy a := by
      rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      unfold binaryEntropy negPLogP
      by_cases ha : a = 0
      · have h00 : Q.pmf (false, false) = 0 := by linarith [Q.nonneg (false, false), Q.nonneg (true, true)]
        have h11 : Q.pmf (true, true) = 0 := by linarith [Q.nonneg (false, false), Q.nonneg (true, true)]
        simp [ha, h00, h11, log2_one_st]
      · by_cases ha' : a = 1
        · have h01 : Q.pmf (false, true) = 0 := by linarith [Q.nonneg (false, true), Q.nonneg (true, false)]
          have h10 : Q.pmf (true, false) = 0 := by linarith [Q.nonneg (false, true), Q.nonneg (true, false)]
          simp [ha', h01, h10, log2_one_st]
        · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
          have hb_pos : 0 < 1 - a := lt_of_le_of_ne (by linarith) (fun h => ha' (by linarith))
          rw [if_neg (not_le.mpr ha_pos), if_neg (not_le.mpr hb_pos)]
          have ha_part : (if Q.pmf (false, false) = 0 then 0 else Q.pmf (false, false) * log2 a) +
              (if Q.pmf (true, true) = 0 then 0 else Q.pmf (true, true) * log2 a) = a * log2 a := by
            by_cases h00 : Q.pmf (false, false) = 0 <;> by_cases h11 : Q.pmf (true, true) = 0
            · exfalso; exact ha (by dsimp [a]; linarith)
            · simp only [h00, ↓reduceIte, if_neg h11, zero_add]; dsimp [a]; rw [h00, zero_add]
            · simp only [if_neg h00, h11, ↓reduceIte, add_zero]; dsimp [a]; rw [h11, add_zero]
            · simp only [if_neg h00, if_neg h11]; dsimp [a]; ring
          have hb_part : (if Q.pmf (false, true) = 0 then 0 else Q.pmf (false, true) * log2 (1 - a)) +
              (if Q.pmf (true, false) = 0 then 0 else Q.pmf (true, false) * log2 (1 - a)) = (1 - a) * log2 (1 - a) := by
            by_cases h01 : Q.pmf (false, true) = 0 <;> by_cases h10 : Q.pmf (true, false) = 0
            · exfalso; exact ha' (by linarith)
            · simp only [h01, ↓reduceIte, if_neg h10, zero_add]; have : Q.pmf (true, false) = 1 - a := by linarith
              rw [this]
            · simp only [if_neg h01, h10, ↓reduceIte, add_zero]; have : Q.pmf (false, true) = 1 - a := by linarith
              rw [this]
            · simp only [if_neg h01, if_neg h10]; rw [← add_mul, hb_eq]
          linarith
    linarith
  linarith

/-- **Theorem 6(c), Part 1 (`DSBS(p)` Closed-Form Sphere-Packing Exponent):**
    For `0 < p < 1/2` and `0 ≤ R₁, R₂ < 1`,
    `E_sp(DSBS_p; R₁, R₂) = E_sp^{BSC}(p, 2 - R₁ - R₂)`. -/
theorem thm6c_dsbs_esp {p R₁ R₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR₁0 : 0 ≤ R₁) (hR₁1 : R₁ < 1) (hR₂0 : 0 ≤ R₂) (hR₂1 : R₂ < 1) :
    swSpherePackingExp (dsbs p hp0 hp1) R₁ R₂ =
      ccSpherePackingExp (bsc p hp0.le (by linarith)) ProbDist.uniform (2 - R₁ - R₂) := by
  let P := dsbs p hp0 hp1
  let W := bsc p hp0.le (by linarith)
  have hWpos : ∀ x y, 0 < W.trans x y := fun x y => by dsimp [W, bsc]; split_ifs <;> linarith
  have hP_eq_JW : W.joint ProbDist.uniform = P := by
    apply probDist_eq_of_pmf_eq''; rintro ⟨x, y⟩; dsimp [DMC.joint, ProbDist.uniform, W, bsc, P, dsbs]
    cases x <;> cases y <;> simp <;> ring
  have hne_cc : {v : ℝ | ∃ V : DMC Bool Bool, V.mutualInfo ProbDist.uniform ≤ 2 - R₁ - R₂ ∧
      v = condKLDivergence V W ProbDist.uniform}.Nonempty := by
    refine ⟨condKLDivergence uniformDMC W ProbDist.uniform, uniformDMC, ?_, rfl⟩
    rw [uniformDMC_mutualInfo]; linarith
  have hH_unif_prod : shannonEntropy (ProbDist.uniform : ProbDist (Bool × Bool)) = 2 := by
    have h : (ProbDist.uniform : ProbDist (Bool × Bool)) = symBoolDist (1 / 2) (by norm_num) (by norm_num) := by
      apply probDist_eq_of_pmf_eq''; rintro ⟨x, y⟩; dsimp [ProbDist.uniform, symBoolDist]; cases x <;> cases y <;> norm_num
    rw [h, shannonEntropy_symBoolDist, binaryEntropy_half_st]; norm_num
  have hH_unif_cond : condEntropy (ProbDist.uniform : ProbDist (Bool × Bool)) = 1 := by
    unfold condEntropy; rw [hH_unif_prod]
    have hsnd : (ProbDist.uniform : ProbDist (Bool × Bool)).snd = ProbDist.uniform := by
      apply probDist_eq_of_pmf_eq''; intro y; unfold ProbDist.snd ProbDist.uniform; cases y <;> simp [Fintype.sum_bool] <;> norm_num
    rw [hsnd, shannonEntropy_uniform_bool]; norm_num
  have hswap_unif : swapDist (ProbDist.uniform : ProbDist (Bool × Bool)) = ProbDist.uniform := by
    apply probDist_eq_of_pmf_eq''; rintro ⟨x, y⟩; unfold swapDist ProbDist.uniform; rfl
  have hne1 : {v : ℝ | ∃ Q : ProbDist (Bool × Bool), R₁ ≤ condEntropy Q ∧ v = klDivergence Q P}.Nonempty :=
    ⟨_, ProbDist.uniform, by rw [hH_unif_cond]; linarith, rfl⟩
  have hne2 : {v : ℝ | ∃ Q : ProbDist (Bool × Bool), R₂ ≤ condEntropy (swapDist Q) ∧ v = klDivergence Q P}.Nonempty :=
    ⟨_, ProbDist.uniform, by rw [hswap_unif, hH_unif_cond]; linarith, rfl⟩
  have hne3 : {v : ℝ | ∃ Q : ProbDist (Bool × Bool), R₁ + R₂ ≤ shannonEntropy Q ∧ v = klDivergence Q P}.Nonempty :=
    ⟨_, ProbDist.uniform, by rw [hH_unif_prod]; linarith, rfl⟩
  have hbdd_cc : BddBelow {v : ℝ | ∃ V : DMC Bool Bool, V.mutualInfo ProbDist.uniform ≤ 2 - R₁ - R₂ ∧
      v = condKLDivergence V W ProbDist.uniform} :=
    ⟨0, by rintro _ ⟨V, _, rfl⟩
           exact Finset.sum_nonneg fun x _ => mul_nonneg (ProbDist.uniform.nonneg x)
             (klDivergence_nonneg _ _ (fun y hy => by exfalso; exact (hWpos x y).ne' hy))⟩
  have hbdd3 : BddBelow {v : ℝ | ∃ Q : ProbDist (Bool × Bool), R₁ + R₂ ≤ shannonEntropy Q ∧ v = klDivergence Q P} :=
    ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact klDivergence_nonneg Q P (fun xy h => by exfalso; exact (dsbs_pos hp0 hp1 xy.1 xy.2).ne' h)⟩
  refine le_antisymm ?_ ?_
  · -- `swSpherePackingExp P R₁ R₂ ≤ ccSpherePackingExp W U (2 - R₁ - R₂)`
    refine le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) ?_
    refine le_csInf hne_cc ?_
    rintro _ ⟨V, hV_mi, rfl⟩
    let Q := V.joint ProbDist.uniform
    set a := Q.pmf (false, false) + Q.pmf (true, true)
    have ha0 : 0 ≤ a := add_nonneg (Q.nonneg _) (Q.nonneg _)
    have ha1 : a ≤ 1 := by
      have hsum := Q.sum_one; rw [Fintype.sum_prod_type] at hsum; simp only [Fintype.sum_bool] at hsum
      linarith [Q.nonneg (false, true), Q.nonneg (true, false)]
    let Qtilde := symBoolDist a ha0 ha1
    obtain ⟨hpyth1, hpyth2⟩ := kl_symBoolDist_pythagorean hp0 hp1 Q
    have hkl_qq_nn : 0 ≤ klDivergence Q Qtilde := klDivergence_nonneg Q Qtilde (fun xy hqt => by
      rcases xy with ⟨x, y⟩; cases x <;> cases y <;> dsimp [Qtilde, symBoolDist, a] at hqt
      · linarith [Q.nonneg (false, false), Q.nonneg (true, true)]
      · have hsum := Q.sum_one; rw [Fintype.sum_prod_type] at hsum; simp only [Fintype.sum_bool] at hsum
        linarith [Q.nonneg (false, true), Q.nonneg (true, false)]
      · have hsum := Q.sum_one; rw [Fintype.sum_prod_type] at hsum; simp only [Fintype.sum_bool] at hsum
        linarith [Q.nonneg (false, true), Q.nonneg (true, false)]
      · linarith [Q.nonneg (false, false), Q.nonneg (true, true)])
    -- Symmetrize `V` via bit-flip `V_flip(y|x) = V(!y|!x)` and use `dmc_mutualInfo_convex`
    let V_flip : DMC Bool Bool :=
      { trans := fun x y => V.trans (!x) (!y)
        nonneg := fun x y => V.nonneg (!x) (!y)
        sum_one := fun x => by
          have h := V.sum_one (!x); simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false] at h ⊢; linarith }
    let Vtilde := mixDMC V V_flip (1 / 2) (by norm_num) (by norm_num)
    have hVtilde_joint : Vtilde.joint ProbDist.uniform = Qtilde := by
      apply probDist_eq_of_pmf_eq''; rintro ⟨x, y⟩
      have hsum := Q.sum_one; rw [Fintype.sum_prod_type] at hsum; simp only [Fintype.sum_bool] at hsum
      dsimp [DMC.joint, ProbDist.uniform, Vtilde, mixDMC, V_flip, Qtilde, symBoolDist, a, Q] at hsum ⊢
      cases x <;> cases y <;> norm_num at hsum ⊢ <;> linarith
    have hVflip_mi : V_flip.mutualInfo ProbDist.uniform = V.mutualInfo ProbDist.uniform := by
      unfold DMC.mutualInfo mutualInfo
      have hfst1 : (V_flip.joint ProbDist.uniform).fst = ProbDist.uniform := by
        apply probDist_eq_of_pmf_eq''; intro x; unfold ProbDist.fst DMC.joint; dsimp only
        rw [← Finset.mul_sum, V_flip.sum_one, mul_one]
      have hfst2 : (V.joint ProbDist.uniform).fst = ProbDist.uniform := by
        apply probDist_eq_of_pmf_eq''; intro x; unfold ProbDist.fst DMC.joint; dsimp only
        rw [← Finset.mul_sum, V.sum_one, mul_one]
      rw [hfst1, hfst2, shannonEntropy_eq_neg_ite_st (V_flip.joint ProbDist.uniform).snd,
          shannonEntropy_eq_neg_ite_st (V.joint ProbDist.uniform).snd,
          shannonEntropy_eq_neg_ite_st (V_flip.joint ProbDist.uniform),
          shannonEntropy_eq_neg_ite_st (V.joint ProbDist.uniform)]
      have hsnd_eq : ∀ y : Bool, (V_flip.joint ProbDist.uniform).snd.pmf y = (V.joint ProbDist.uniform).snd.pmf (!y) := fun y => by
        dsimp [ProbDist.snd, DMC.joint, ProbDist.uniform, V_flip]
        cases y <;> simp [Fintype.sum_bool] <;> ring
      have hH_snd : ∑ y : Bool, (if (V_flip.joint ProbDist.uniform).snd.pmf y = 0 then 0 else
            (V_flip.joint ProbDist.uniform).snd.pmf y * log2 ((V_flip.joint ProbDist.uniform).snd.pmf y)) =
          ∑ y : Bool, (if (V.joint ProbDist.uniform).snd.pmf y = 0 then 0 else
            (V.joint ProbDist.uniform).snd.pmf y * log2 ((V.joint ProbDist.uniform).snd.pmf y)) := by
        simp only [Fintype.sum_bool, hsnd_eq, Bool.not_false, Bool.not_true]; ring
      have hH_xy : ∑ xy : Bool × Bool, (if (V_flip.joint ProbDist.uniform).pmf xy = 0 then 0 else
            (V_flip.joint ProbDist.uniform).pmf xy * log2 ((V_flip.joint ProbDist.uniform).pmf xy)) =
          ∑ xy : Bool × Bool, (if (V.joint ProbDist.uniform).pmf xy = 0 then 0 else
            (V.joint ProbDist.uniform).pmf xy * log2 ((V.joint ProbDist.uniform).pmf xy)) := by
        let flip : Bool × Bool ≃ Bool × Bool :=
          ⟨fun p => (!p.1, !p.2), fun p => (!p.1, !p.2),
           fun ⟨a, b⟩ => by simp, fun ⟨a, b⟩ => by simp⟩
        refine Fintype.sum_equiv flip _ _ fun ⟨x, y⟩ => ?_
        have hpmf : (V_flip.joint ProbDist.uniform).pmf (x, y) = (V.joint ProbDist.uniform).pmf (flip (x, y)) := by
          dsimp [flip, DMC.joint, ProbDist.uniform, V_flip]
        rw [hpmf]
      rw [hH_snd, hH_xy]
    have hVtilde_mi : Vtilde.mutualInfo ProbDist.uniform ≤ 2 - R₁ - R₂ := by
      have hconv := dmc_mutualInfo_convex ProbDist.uniform V V_flip (θ := 1 / 2) (by norm_num) (by norm_num)
      rw [hVflip_mi] at hconv; linarith
    have hH_Qtilde : R₁ + R₂ ≤ shannonEntropy Qtilde := by
      unfold DMC.mutualInfo mutualInfo at hVtilde_mi
      rw [hVtilde_joint, symBoolDist_fst, symBoolDist_snd, shannonEntropy_uniform_bool] at hVtilde_mi
      linarith
    exact le_trans (csInf_le hbdd3 ⟨Qtilde, hH_Qtilde, rfl⟩) (by
      rw [condKLDivergence_eq_klDivergence_st, hP_eq_JW]; linarith)
  · -- `ccSpherePackingExp W U (2 - R₁ - R₂) ≤ swSpherePackingExp P R₁ R₂`
    have hhelper : ∀ Q : ProbDist (Bool × Bool),
        (R₁ ≤ condEntropy Q ∨ R₂ ≤ condEntropy (swapDist Q) ∨ R₁ + R₂ ≤ shannonEntropy Q) →
        ccSpherePackingExp W ProbDist.uniform (2 - R₁ - R₂) ≤ klDivergence Q P := by
      intro Q hQ
      set a := Q.pmf (false, false) + Q.pmf (true, true)
      have ha0 : 0 ≤ a := add_nonneg (Q.nonneg _) (Q.nonneg _)
      have ha1 : a ≤ 1 := by
        have hsum := Q.sum_one; rw [Fintype.sum_prod_type] at hsum; simp only [Fintype.sum_bool] at hsum
        linarith [Q.nonneg (false, true), Q.nonneg (true, false)]
      let Qtilde := symBoolDist a ha0 ha1
      obtain ⟨hpyth1, hpyth2⟩ := kl_symBoolDist_pythagorean hp0 hp1 Q
      have hkl_qq_nn : 0 ≤ klDivergence Q Qtilde := klDivergence_nonneg Q Qtilde (fun xy hqt => by
        rcases xy with ⟨x, y⟩; cases x <;> cases y <;> dsimp [Qtilde, symBoolDist, a] at hqt
        · linarith [Q.nonneg (false, false), Q.nonneg (true, true)]
        · have hsum := Q.sum_one; rw [Fintype.sum_prod_type] at hsum; simp only [Fintype.sum_bool] at hsum
          linarith [Q.nonneg (false, true), Q.nonneg (true, false)]
        · have hsum := Q.sum_one; rw [Fintype.sum_prod_type] at hsum; simp only [Fintype.sum_bool] at hsum
          linarith [Q.nonneg (false, true), Q.nonneg (true, false)]
        · linarith [Q.nonneg (false, false), Q.nonneg (true, true)])
      have hH_Qtilde : R₁ + R₂ ≤ shannonEntropy Qtilde := by
        rw [shannonEntropy_symBoolDist ha0 ha1]
        rcases hQ with h1 | h2 | h3
        · have := condEntropy_le_binaryEntropy_diag Q; linarith
        · have := condEntropy_le_binaryEntropy_diag (swapDist Q)
          have hdiag : (swapDist Q).pmf (false, false) + (swapDist Q).pmf (true, true) = a := rfl
          rw [hdiag] at this; linarith
        · linarith [shannonEntropy_symBoolDist ha0 ha1]
      let Vtilde : DMC Bool Bool :=
        { trans := fun x y => if x = y then a else 1 - a
          nonneg := fun x y => by split_ifs <;> linarith
          sum_one := fun x => by cases x <;> simp [Fintype.sum_bool] <;> ring }
      have hVtilde_joint : Vtilde.joint ProbDist.uniform = Qtilde := by
        apply probDist_eq_of_pmf_eq''; rintro ⟨x, y⟩; unfold DMC.joint ProbDist.uniform Vtilde Qtilde symBoolDist
        cases x <;> cases y <;> simp <;> ring
      have hVtilde_mi : Vtilde.mutualInfo ProbDist.uniform ≤ 2 - R₁ - R₂ := by
        unfold DMC.mutualInfo mutualInfo
        rw [hVtilde_joint, symBoolDist_fst, symBoolDist_snd, shannonEntropy_uniform_bool]
        linarith
      have hkl_le : condKLDivergence Vtilde W ProbDist.uniform ≤ klDivergence Q P := by
        rw [condKLDivergence_eq_klDivergence_st, hVtilde_joint, hP_eq_JW]; linarith
      exact le_trans (csInf_le hbdd_cc ⟨Vtilde, hVtilde_mi, rfl⟩) hkl_le
    unfold swSpherePackingExp
    refine le_min (le_csInf hne1 ?_) (le_min (le_csInf hne2 ?_) (le_csInf hne3 ?_))
    · rintro _ ⟨Q, hQ, rfl⟩; exact hhelper Q (Or.inl hQ)
    · rintro _ ⟨Q, hQ, rfl⟩; exact hhelper Q (Or.inr (Or.inl hQ))
    · rintro _ ⟨Q, hQ, rfl⟩; exact hhelper Q (Or.inr (Or.inr hQ))

/-- Continuity of `δ_MRRW1` on `[0, 1]`. -/
lemma deltaMRRW1_continuousOn : ContinuousOn deltaMRRW1 (Set.Icc 0 1) := by
  unfold deltaMRRW1
  have h1 : ContinuousOn (fun r => invBinaryEntropy r * (1 - invBinaryEntropy r)) (Set.Icc 0 1) :=
    invBinaryEntropy_continuousOn.mul (continuousOn_const.sub invBinaryEntropy_continuousOn)
  exact continuousOn_const.sub (Real.continuous_sqrt.comp_continuousOn h1)

/-- `ccSpherePackingExp W Q r` is antitone in `r`. -/
lemma ccSpherePackingExp_antitone [Nonempty X] [Nonempty Y] (W : DMC X Y) (hWpos : ∀ x y, 0 < W.trans x y)
    (Q : ProbDist X) {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    ccSpherePackingExp W Q r₂ ≤ ccSpherePackingExp W Q r₁ := by
  unfold ccSpherePackingExp
  have hne1 : {v : ℝ | ∃ V : DMC X Y, V.mutualInfo Q ≤ r₁ ∧ v = condKLDivergence V W Q}.Nonempty :=
    ⟨condKLDivergence uniformDMC W Q, uniformDMC, by rw [uniformDMC_mutualInfo]; exact hr₁0, rfl⟩
  have hbdd2 : BddBelow {v : ℝ | ∃ V : DMC X Y, V.mutualInfo Q ≤ r₂ ∧ v = condKLDivergence V W Q} :=
    ⟨0, by rintro _ ⟨V, _, rfl⟩
           exact Finset.sum_nonneg fun x _ => mul_nonneg (Q.nonneg x)
             (klDivergence_nonneg _ _ (fun y hy => by exfalso; exact (hWpos x y).ne' hy))⟩
  refine le_csInf hne1 ?_
  rintro _ ⟨V, hV, rfl⟩
  exact csInf_le hbdd2 ⟨V, le_trans hV hle, rfl⟩

/-- **Theorem 6(c), Part 2 (`DSBS(p)` MRRW1 Straight-Line Transfer):**
    Conditional on the cited `MRRW1Bound p hp0 hp1` (`CitedInputs.lean`), for `0 < p < 1/2`,
    `0 ≤ R₁, R₂ < 1`, `r := 1 - min R₁ R₂`, and `0 ≤ r₁ ≤ r ≤ r₂ ≤ 1 - h₂(p)` with `r₁ < r₂`:
    `E_SW(DSBS_p; R₁, R₂) ≤ ((r₂ - r) / (r₂ - r₁)) * δ_MRRW1(r₁) * B(p) + ((r - r₁) / (r₂ - r₁)) * E_sp^{BSC}(p, r₂)`. -/
theorem thm6c_dsbs_mrrw1_transfer {p R₁ R₂ r₁ r₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hMRRW : MRRW1Bound p hp0 hp1)
    (hR₁0 : 0 ≤ R₁) (hR₁1 : R₁ < 1) (hR₂0 : 0 ≤ R₂) (hR₂1 : R₂ < 1)
    (hr₁0 : 0 ≤ r₁) (hr₁_le : r₁ ≤ 1 - min R₁ R₂) (hr₂_ge : 1 - min R₁ R₂ ≤ r₂)
    (hr₁_lt_r₂ : r₁ < r₂) :
    let r := 1 - min R₁ R₂
    slepianWolfErrorExponent (dsbs p hp0 hp1) R₁ R₂ ≤
      (r₂ - r) / (r₂ - r₁) * (deltaMRRW1 r₁ * bscBhattDist p) +
      (r - r₁) / (r₂ - r₁) * ccSpherePackingExp (bsc p hp0.le (by linarith)) ProbDist.uniform r₂ := by
  intro r
  let P := dsbs p hp0 hp1
  let W := bsc p hp0.le (by linarith)
  have hWpos : ∀ x y, 0 < W.trans x y := fun x y => by dsimp [W, bsc]; split_ifs <;> linarith
  have hPpos := dsbs_pos hp0 hp1
  have hr_pos : 0 < r := by dsimp [r]; linarith [min_le_left R₁ R₂, min_le_right R₁ R₂]
  have hr_le1 : r ≤ 1 := by dsimp [r]; linarith [le_min hR₁0 hR₂0]
  have hr₁_le1 : r₁ ≤ 1 := le_trans hr₁_le hr_le1
  have hlog2_bool : log2 (Fintype.card Bool : ℝ) = 1 := by simp [Fintype.card_bool, log2_two]
  have htransfer : ∀ U : ℝ → ℝ,
      (∀ r', 0 < r' → r' < r → upperCCReliability W ProbDist.uniform r' ≤ U r') →
      ContinuousAt U r →
      slepianWolfErrorExponent P R₁ R₂ ≤ U r := by
    intro U hU_ub hU_cont
    by_cases hR : R₁ ≤ R₂
    · have hr_eq : shannonEntropy (ProbDist.uniform : ProbDist Bool) - R₁ = r := by
        rw [shannonEntropy_uniform_bool]; dsimp [r]; rw [min_eq_left hR]
      have h1 := slepianWolfErrorExponent_le_siErrorExponent P hPpos (R₂ := R₂) hR₁0 (by rwa [hlog2_bool])
      have h2 := thm6b_one_sided_transfer P hPpos hR₁0 (by rwa [hlog2_bool]) ProbDist.uniform
        (by rw [shannonEntropy_uniform_bool]; exact hR₁1) U
        (fun r' hr'0 hr'lt => by
          rw [condChannelYgivenX_dsbs]; exact hU_ub r' hr'0 (by rwa [← hr_eq]))
        (by rwa [hr_eq])
      rw [dsbs_fst, klDivergence_self_st, zero_add, hr_eq] at h2
      exact le_trans h1 h2
    · push Not at hR
      have hr_eq : shannonEntropy (ProbDist.uniform : ProbDist Bool) - R₂ = r := by
        rw [shannonEntropy_uniform_bool]; dsimp [r]; rw [min_eq_right hR.le]
      have hsw_eq : slepianWolfErrorExponent P R₁ R₂ = slepianWolfErrorExponent (swapDist P) R₂ R₁ := by
        unfold slepianWolfErrorExponent
        congr 1; ext E
        refine forall₂_congr fun ε _ => exists_congr fun N => forall₂_congr fun n _ => ?_
        dsimp only
        have hmin : swMinError P n (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₁)⌋₊) (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂)⌋₊) =
            swMinError (swapDist P) n (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂)⌋₊) (max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₁)⌋₊) := by
          unfold swMinError; congr 1; ext e; constructor
          · rintro ⟨f, g, d, rfl⟩
            refine ⟨g, f, fun ⟨b, a⟩ => (d (a, b)).swap, ?_⟩
            unfold swCodeError; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
            have hiff : (d (f x, g y)).swap ≠ (y, x) ↔ d (f x, g y) ≠ (x, y) := by
              rw [ne_eq, ne_eq, not_iff_not]; cases d (f x, g y); simp [Prod.swap, Prod.mk.injEq, and_comm]
            simp only [hiff]; rfl
          · rintro ⟨g, f, d, rfl⟩
            refine ⟨f, g, fun ⟨a, b⟩ => (d (b, a)).swap, ?_⟩
            unfold swCodeError; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            have hiff : (d (g y, f x)).swap ≠ (x, y) ↔ d (g y, f x) ≠ (y, x) := by
              rw [ne_eq, ne_eq, not_iff_not]; cases d (g y, f x); simp [Prod.swap, Prod.mk.injEq, and_comm]
            simp only [hiff]; rfl
        rw [hmin]
      rw [hsw_eq, swapDist_dsbs]
      have h1 := slepianWolfErrorExponent_le_siErrorExponent P hPpos (R₂ := R₁) hR₂0 (by rwa [hlog2_bool])
      have h2 := thm6b_one_sided_transfer P hPpos hR₂0 (by rwa [hlog2_bool]) ProbDist.uniform
        (by rw [shannonEntropy_uniform_bool]; exact hR₂1) U
        (fun r' hr'0 hr'lt => by
          rw [condChannelYgivenX_dsbs]; exact hU_ub r' hr'0 (by rwa [← hr_eq]))
        (by rwa [hr_eq])
      rw [dsbs_fst, klDivergence_self_st, zero_add, hr_eq] at h2
      exact le_trans h1 h2
  let f_mrrw : ℝ → ℝ := fun r' => deltaMRRW1 (min 1 (max 0 r')) * bscBhattDist p
  have hf_mrrw_cont : Continuous f_mrrw := by
    have hclamp : Continuous (fun r' : ℝ => min 1 (max 0 r')) :=
      continuous_const.min (continuous_const.max continuous_id)
    have hmaps : ∀ r' : ℝ, min 1 (max 0 r') ∈ Set.Icc (0 : ℝ) 1 := fun r' =>
      ⟨le_min zero_le_one (le_max_left 0 r'), min_le_left 1 _⟩
    exact (deltaMRRW1_continuousOn.comp_continuous hclamp hmaps).mul continuous_const
  have hf_mrrw_eq : ∀ r' ∈ Set.Icc (0 : ℝ) 1, f_mrrw r' = deltaMRRW1 r' * bscBhattDist p := fun r' hr' => by
    dsimp [f_mrrw]; rw [max_eq_right hr'.1, min_eq_right hr'.2]
  have hstrict : ∀ r₂' : ℝ, r₁ < r → r < r₂' →
      slepianWolfErrorExponent P R₁ R₂ ≤
        (r₂' - r) / (r₂' - r₁) * (deltaMRRW1 r₁ * bscBhattDist p) +
        (r - r₁) / (r₂' - r₁) * ccSpherePackingExp W ProbDist.uniform r₂' := by
    intro r₂' h1 h2
    let L_aff : ℝ → ℝ := fun r' =>
      (r₂' - r') / (r₂' - r₁) * (deltaMRRW1 r₁ * bscBhattDist p) +
      (r' - r₁) / (r₂' - r₁) * ccSpherePackingExp W ProbDist.uniform r₂'
    let U : ℝ → ℝ := fun r' => if r₁ < r' then L_aff r' else f_mrrw r'
    have hU_eq_r : U r = L_aff r := if_pos h1
    have hU_cont : ContinuousAt U r := by
      have hL_cont : ContinuousAt L_aff r := by dsimp [L_aff]; fun_prop
      refine hL_cont.congr ?_
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi h1] with r' hr'
      exact (if_pos hr').symm
    have hU_ub : ∀ r', 0 < r' → r' < r → upperCCReliability W ProbDist.uniform r' ≤ U r' := by
      intro r' hr'0 hr'lt
      by_cases hgt : r₁ < r'
      · dsimp only [U]; rw [if_pos hgt]
        have hEu_ub : ∀ Q' : ProbDist Bool, ∀ r'' > 0,
            upperCCReliability W Q' r'' ≤ if r'' ≤ 1 then f_mrrw r'' else deltaMRRW1 r'' * bscBhattDist p := by
          intro Q' r'' hr''
          by_cases hle1 : r'' ≤ 1
          · rw [if_pos hle1, hf_mrrw_eq r'' ⟨hr''.le, hle1⟩]; exact hMRRW.cc_bound Q' r'' hr''
          · rw [if_neg hle1]; exact hMRRW.cc_bound Q' r'' hr''
        have hEu_usc : ∀ ε > 0, ∃ δ > 0, ∀ (Q' : ProbDist Bool) (r'' : ℝ),
            (∑ x : Bool, |Q'.pmf x - (ProbDist.uniform : ProbDist Bool).pmf x|) ≤ δ →
            |r'' - r₁| ≤ δ →
            (if r'' ≤ 1 then f_mrrw r'' else deltaMRRW1 r'' * bscBhattDist p) ≤
            (if r₁ ≤ 1 then f_mrrw r₁ else deltaMRRW1 r₁ * bscBhattDist p) + ε := by
          intro ε hε
          obtain ⟨δ₁, hδ₁, hcont₁⟩ := Metric.continuousAt_iff.mp hf_mrrw_cont.continuousAt ε hε
          set δ := min (δ₁ / 2) ((1 - r₁) / 2)
          have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
          refine ⟨δ, hδ_pos, fun Q' r'' _ hr'' => ?_⟩
          have hr''_le1 : r'' ≤ 1 := by
            have := (abs_le.mp hr'').2
            have : δ ≤ (1 - r₁) / 2 := min_le_right _ _
            linarith
          rw [if_pos hr''_le1, if_pos hr₁_le1]
          have hdist : dist r'' r₁ < δ₁ := by
            rw [Real.dist_eq]; exact lt_of_le_of_lt hr'' (lt_of_le_of_lt (min_le_left _ _) (by linarith))
          have hval := hcont₁ hdist; rw [Real.dist_eq, abs_lt] at hval; linarith
        have hsl := thm6a_straight_line_bound W hWpos ProbDist.uniform
          (fun _ r'' => if r'' ≤ 1 then f_mrrw r'' else deltaMRRW1 r'' * bscBhattDist p)
          hEu_ub hr₁0 hgt (lt_trans hr'lt h2) hEu_usc
        dsimp only at hsl
        rw [if_pos hr₁_le1, hf_mrrw_eq r₁ ⟨hr₁0, hr₁_le1⟩] at hsl
        have hcoeff : 1 - (r' - r₁) / (r₂' - r₁) = (r₂' - r') / (r₂' - r₁) := by
          field_simp [show r₂' - r₁ ≠ 0 by linarith]; ring
        rw [hcoeff] at hsl
        exact hsl
      · dsimp only [U]; rw [if_neg hgt, hf_mrrw_eq r' ⟨hr'0.le, le_trans hr'lt.le hr_le1⟩]
        exact hMRRW.cc_bound ProbDist.uniform r' hr'0
    exact (htransfer U hU_ub hU_cont).trans_eq hU_eq_r
  rcases eq_or_lt_of_le hr₁_le with h_eq1 | h_lt1
  · have hrhs : (r₂ - r) / (r₂ - r₁) * (deltaMRRW1 r₁ * bscBhattDist p) +
        (r - r₁) / (r₂ - r₁) * ccSpherePackingExp W ProbDist.uniform r₂ =
        deltaMRRW1 r * bscBhattDist p := by
      rw [h_eq1, sub_self, zero_div, zero_mul, add_zero, div_self (by linarith), one_mul]
    rw [hrhs, ← hf_mrrw_eq r ⟨hr_pos.le, hr_le1⟩]
    exact htransfer f_mrrw
      (fun r' hr'0 hr'lt => by
        rw [hf_mrrw_eq r' ⟨hr'0.le, le_trans hr'lt.le hr_le1⟩]
        exact hMRRW.cc_bound ProbDist.uniform r' hr'0)
      hf_mrrw_cont.continuousAt
  · rcases eq_or_lt_of_le hr₂_ge with h_eq2 | h_lt2
    · have hrhs : (r₂ - r) / (r₂ - r₁) * (deltaMRRW1 r₁ * bscBhattDist p) +
          (r - r₁) / (r₂ - r₁) * ccSpherePackingExp W ProbDist.uniform r₂ =
          ccSpherePackingExp W ProbDist.uniform r₂ := by
        rw [← h_eq2, sub_self, zero_div, zero_mul, zero_add, div_self (by linarith), one_mul]
      rw [hrhs]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set M_bd := |deltaMRRW1 r₁ * bscBhattDist p| + |ccSpherePackingExp W ProbDist.uniform r₂| + 1
      have hM_pos : 0 < M_bd := by positivity
      set η := ε * (r₂ - r₁) / M_bd
      have hη_pos : 0 < η := div_pos (mul_pos hε (by linarith)) hM_pos
      have hs := hstrict (r + η) h_lt1 (by linarith)
      have hant : ccSpherePackingExp W ProbDist.uniform (r + η) ≤ ccSpherePackingExp W ProbDist.uniform r₂ := by
        have hr_eq2 : r = r₂ := h_eq2
        rw [← hr_eq2]; exact ccSpherePackingExp_antitone W hWpos ProbDist.uniform (by linarith) (by linarith)
      have hden_pos : 0 < r + η - r₁ := by linarith
      have h1 : (r - r₁) / (r + η - r₁) ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
      have h2 : (r + η - r) / (r + η - r₁) ≤ η / (r₂ - r₁) := by
        rw [show r + η - r = η by ring]
        exact div_le_div_of_nonneg_left hη_pos.le (by linarith) (by linarith)
      have hsp_nn : 0 ≤ ccSpherePackingExp W ProbDist.uniform r₂ := by
        unfold ccSpherePackingExp
        exact Real.sInf_nonneg (by rintro _ ⟨V, _, rfl⟩
                                   exact Finset.sum_nonneg fun x _ => mul_nonneg (ProbDist.uniform.nonneg x)
                                     (klDivergence_nonneg _ _ (fun y hy => by exfalso; exact (hWpos x y).ne' hy)))
      have h4 : (r - r₁) / (r + η - r₁) * ccSpherePackingExp W ProbDist.uniform (r + η) ≤
          ccSpherePackingExp W ProbDist.uniform r₂ := by
        calc _ ≤ (r - r₁) / (r + η - r₁) * ccSpherePackingExp W ProbDist.uniform r₂ :=
              mul_le_mul_of_nonneg_left hant (div_nonneg (by linarith) hden_pos.le)
          _ ≤ 1 * ccSpherePackingExp W ProbDist.uniform r₂ :=
              mul_le_mul_of_nonneg_right h1 hsp_nn
          _ = ccSpherePackingExp W ProbDist.uniform r₂ := one_mul _
      have h5 : (r + η - r) / (r + η - r₁) * (deltaMRRW1 r₁ * bscBhattDist p) ≤ ε := by
        have h6 : (r + η - r) / (r + η - r₁) * (deltaMRRW1 r₁ * bscBhattDist p) ≤
            (η / (r₂ - r₁)) * |deltaMRRW1 r₁ * bscBhattDist p| :=
          le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg (by linarith) hden_pos.le))
            (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
        have h7 : (η / (r₂ - r₁)) * |deltaMRRW1 r₁ * bscBhattDist p| ≤ (η / (r₂ - r₁)) * M_bd :=
          mul_le_mul_of_nonneg_left (by dsimp [M_bd]; linarith [abs_nonneg (ccSpherePackingExp W ProbDist.uniform r₂)])
            (div_nonneg hη_pos.le (by linarith))
        have h8 : (η / (r₂ - r₁)) * M_bd = ε := by
          dsimp [η]; field_simp [show r₂ - r₁ ≠ 0 by linarith, hM_pos.ne']
        linarith
      linarith
    · exact hstrict r₂ h_lt1 h_lt2

/-! ### Theorem 6(a) Continuity of `C[f_W]` and `SL_cc(W, Q, r)` -/

/-- Upper bound on `channelQuadForm W q` and its `L¹`-Lipschitz constant. -/
private lemma channelQuadForm_bounds [Nonempty X] [Nonempty Y]
    (W : DMC X Y) (hWpos : ∀ x y, 0 < W.trans x y) :
    ∃ M ≥ 0, (∀ q : ProbDist X, 0 ≤ channelQuadForm W q ∧ channelQuadForm W q ≤ M) ∧
      ∀ q₁ q₂ : ProbDist X,
        |channelQuadForm W q₁ - channelQuadForm W q₂| ≤
          2 * M * ∑ x : X, |q₁.pmf x - q₂.pmf x| := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun p : X × X => channelBhattDist W p.1 p.2)
  have hd_nn : ∀ x x' : X, 0 ≤ channelBhattDist W x x' := fun x x' =>
    channelBhattDist_nonneg W hWpos x x'
  have hd_le : ∀ x x' : X, channelBhattDist W x x' ≤ M := fun x x' =>
    Finset.le_sup' (f := fun p : X × X => channelBhattDist W p.1 p.2) (Finset.mem_univ (x, x'))
  have hM_nn : 0 ≤ M := le_trans (hd_nn (Classical.arbitrary X) (Classical.arbitrary X)) (hd_le _ _)
  refine ⟨M, hM_nn, fun q => ⟨?_, ?_⟩, fun q₁ q₂ => ?_⟩
  · unfold channelQuadForm
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ =>
      mul_nonneg (mul_nonneg (q.nonneg x) (q.nonneg x')) (hd_nn x x')
  · unfold channelQuadForm
    calc ∑ x : X, ∑ x' : X, q.pmf x * q.pmf x' * channelBhattDist W x x'
        ≤ ∑ x : X, ∑ x' : X, q.pmf x * q.pmf x' * M :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ =>
            mul_le_mul_of_nonneg_left (hd_le x x') (mul_nonneg (q.nonneg x) (q.nonneg x'))
      _ = (∑ x : X, q.pmf x) * (∑ x' : X, q.pmf x') * M := by
          have h1 : ∀ x : X, (∑ x' : X, q.pmf x * q.pmf x' * M) = q.pmf x * (∑ x' : X, q.pmf x') * M := fun x => by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          simp_rw [h1, ← Finset.sum_mul]
      _ = M := by rw [q.sum_one]; ring
  · unfold channelQuadForm
    have hdiff : (∑ x : X, ∑ x' : X, q₁.pmf x * q₁.pmf x' * channelBhattDist W x x') -
        (∑ x : X, ∑ x' : X, q₂.pmf x * q₂.pmf x' * channelBhattDist W x x') =
        ∑ x : X, ∑ x' : X, ((q₁.pmf x - q₂.pmf x) * q₁.pmf x' +
          q₂.pmf x * (q₁.pmf x' - q₂.pmf x')) * channelBhattDist W x x' := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x' _ => by ring
    rw [hdiff]
    calc |∑ x : X, ∑ x' : X, ((q₁.pmf x - q₂.pmf x) * q₁.pmf x' +
            q₂.pmf x * (q₁.pmf x' - q₂.pmf x')) * channelBhattDist W x x'|
        ≤ ∑ x : X, |∑ x' : X, ((q₁.pmf x - q₂.pmf x) * q₁.pmf x' +
            q₂.pmf x * (q₁.pmf x' - q₂.pmf x')) * channelBhattDist W x x'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : X, ∑ x' : X, |((q₁.pmf x - q₂.pmf x) * q₁.pmf x' +
            q₂.pmf x * (q₁.pmf x' - q₂.pmf x')) * channelBhattDist W x x'| :=
          Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : X, ∑ x' : X, (|q₁.pmf x - q₂.pmf x| * q₁.pmf x' +
            q₂.pmf x * |q₁.pmf x' - q₂.pmf x'|) * M := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => ?_
          rw [abs_mul, abs_of_nonneg (hd_nn x x')]
          refine mul_le_mul ?_ (hd_le x x') (hd_nn x x')
            (add_nonneg (mul_nonneg (abs_nonneg _) (q₁.nonneg x')) (mul_nonneg (q₂.nonneg x) (abs_nonneg _)))
          calc |(q₁.pmf x - q₂.pmf x) * q₁.pmf x' + q₂.pmf x * (q₁.pmf x' - q₂.pmf x')|
              ≤ |(q₁.pmf x - q₂.pmf x) * q₁.pmf x'| + |q₂.pmf x * (q₁.pmf x' - q₂.pmf x')| :=
                abs_add_le _ _
            _ = |q₁.pmf x - q₂.pmf x| * q₁.pmf x' + q₂.pmf x * |q₁.pmf x' - q₂.pmf x'| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (q₁.nonneg x'), abs_of_nonneg (q₂.nonneg x)]
      _ = 2 * M * ∑ x : X, |q₁.pmf x - q₂.pmf x| := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          have h1 : (∑ x : X, ∑ x' : X, |q₁.pmf x - q₂.pmf x| * q₁.pmf x' * M) =
              M * ∑ x : X, |q₁.pmf x - q₂.pmf x| := by
            have ha : ∀ x : X, (∑ x' : X, |q₁.pmf x - q₂.pmf x| * q₁.pmf x' * M) = |q₁.pmf x - q₂.pmf x| * M := fun x => by
              rw [← Finset.sum_mul, ← Finset.mul_sum, q₁.sum_one, mul_one]
            simp_rw [ha, ← Finset.sum_mul, mul_comm]
          have h2 : (∑ x : X, ∑ x' : X, q₂.pmf x * |q₁.pmf x' - q₂.pmf x'| * M) =
              M * ∑ x' : X, |q₁.pmf x' - q₂.pmf x'| := by
            have hb : ∀ x : X, (∑ x' : X, q₂.pmf x * |q₁.pmf x' - q₂.pmf x'| * M) =
                q₂.pmf x * (∑ x' : X, |q₁.pmf x' - q₂.pmf x'|) * M := fun x => by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
            simp_rw [hb, ← Finset.sum_mul, q₂.sum_one, one_mul, mul_comm]
          rw [h1, h2]; ring

/-- Explicit `L¹`-Lipschitz continuity of `concaveEnvelope f` whenever `f` is bounded and
    `L`-Lipschitz on the simplex `ProbDist X`. -/
private lemma concaveEnvelope_lipschitz [Nonempty X] (f : ProbDist X → ℝ)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hf_bd : ∀ q : ProbDist X, 0 ≤ f q ∧ f q ≤ M)
    (hf_lip : ∀ q₁ q₂ : ProbDist X, |f q₁ - f q₂| ≤ L * ∑ x : X, |q₁.pmf x - q₂.pmf x|)
    (q₁ q₂ : ProbDist X) :
    |concaveEnvelope f q₁ - concaveEnvelope f q₂| ≤ L * ∑ x : X, |q₁.pmf x - q₂.pmf x| := by
  have honeside : ∀ a b : ProbDist X,
      concaveEnvelope f a ≤ concaveEnvelope f b + L * ∑ x : X, |a.pmf x - b.pmf x| := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    set d : ℝ := ∑ x : X, max (b.pmf x - a.pmf x) 0
    have hd_eq : 2 * d = ∑ x : X, |a.pmf x - b.pmf x| := by
      have hdiff0 : ∑ x : X, (b.pmf x - a.pmf x) = 0 := by
        rw [Finset.sum_sub_distrib, b.sum_one, a.sum_one, sub_self]
      have hpt : ∀ x : X, |a.pmf x - b.pmf x| = 2 * max (b.pmf x - a.pmf x) 0 - (b.pmf x - a.pmf x) := fun x => by
        rcases le_total (a.pmf x) (b.pmf x) with h | h
        · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
        · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
      simp_rw [hpt]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdiff0, sub_zero]
    have hd_pos : 0 < d := by
      have hsum_pos : 0 < ∑ x : X, |a.pmf x - b.pmf x| := by
        have hex : ∃ x : X, a.pmf x ≠ b.pmf x := by
          by_contra hall; push Not at hall; exact hab (probDist_eq_of_pmf_eq'' hall)
        rcases hex with ⟨x₀, hx₀⟩
        exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hx₀))
          (Finset.single_le_sum (f := fun x : X => |a.pmf x - b.pmf x|) (fun x _ => abs_nonneg _) (Finset.mem_univ x₀))
      linarith
    let s : X → ℝ := fun x => if a.pmf x = 0 then 0 else min 1 (b.pmf x / a.pmf x)
    have hs_mem : ∀ x, 0 ≤ s x ∧ s x ≤ 1 := fun x => by
      dsimp [s]; split_ifs with h
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨le_min zero_le_one (div_nonneg (b.nonneg x) (a.nonneg x)), min_le_left _ _⟩
    have hsa : ∀ x, s x * a.pmf x = min (a.pmf x) (b.pmf x) := fun x => by
      dsimp [s]; split_ifs with h
      · rw [h, mul_zero, min_eq_left (b.nonneg x)]
      · have hap : 0 < a.pmf x := lt_of_le_of_ne (a.nonneg x) (Ne.symm h)
        rcases le_total (a.pmf x) (b.pmf x) with hle | hle
        · rw [min_eq_left ((one_le_div hap).mpr hle), one_mul, min_eq_left hle]
        · rw [min_eq_right ((div_le_one hap).mpr hle), div_mul_cancel₀ _ h, min_eq_right hle]
    let r : ProbDist X :=
      { pmf := fun x => max (b.pmf x - a.pmf x) 0 / d
        nonneg := fun x => div_nonneg (le_max_right _ _) hd_pos.le
        sum_one := by rw [← Finset.sum_div]; change d / d = 1; exact div_self hd_pos.ne' }
    have hmin_sum : ∑ x : X, min (a.pmf x) (b.pmf x) = 1 - d := by
      have hpt : ∀ x : X, min (a.pmf x) (b.pmf x) = b.pmf x - max (b.pmf x - a.pmf x) 0 := fun x => by
        rcases le_total (a.pmf x) (b.pmf x) with h | h
        · rw [min_eq_left h, max_eq_left (by linarith)]; ring
        · rw [min_eq_right h, max_eq_right (by linarith)]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, b.sum_one]; rfl
    have hne_a : {v : ℝ | ∃ (K : ℕ) (lam : Fin K → ℝ) (qs : Fin K → ProbDist X),
        0 < K ∧ (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin K, lam j = 1) ∧
        (∀ x : X, ∑ j : Fin K, lam j * (qs j).pmf x = a.pmf x) ∧
        v = ∑ j : Fin K, lam j * f (qs j)}.Nonempty :=
      ⟨f a, 1, fun _ => 1, fun _ => a, Nat.zero_lt_one, fun _ => zero_le_one, by simp, fun _ => by simp, by simp⟩
    have hbdd_b : BddAbove {v : ℝ | ∃ (K : ℕ) (lam : Fin K → ℝ) (qs : Fin K → ProbDist X),
        0 < K ∧ (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin K, lam j = 1) ∧
        (∀ x : X, ∑ j : Fin K, lam j * (qs j).pmf x = b.pmf x) ∧
        v = ∑ j : Fin K, lam j * f (qs j)} :=
      ⟨M, by
        rintro _ ⟨K, lam, qs, _, hlam, hsum1, _, rfl⟩
        calc ∑ j : Fin K, lam j * f (qs j)
            ≤ ∑ j : Fin K, lam j * M := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hf_bd (qs j)).2 (hlam j)
          _ = M := by rw [← Finset.sum_mul, hsum1, one_mul]⟩
    unfold concaveEnvelope
    refine csSup_le hne_a ?_
    rintro _ ⟨K, lam, qs, hK, hlam, hsum1, hmix, rfl⟩
    let m : Fin K → ℝ := fun j => ∑ x : X, s x * (qs j).pmf x
    have hm_mem : ∀ j, 0 ≤ m j ∧ m j ≤ 1 := fun j =>
      ⟨Finset.sum_nonneg fun x _ => mul_nonneg (hs_mem x).1 ((qs j).nonneg x),
       (Finset.sum_le_sum fun x _ => by
          simpa using mul_le_mul_of_nonneg_right (hs_mem x).2 ((qs j).nonneg x)).trans (qs j).sum_one.le⟩
    let qs' : Fin K → ProbDist X := fun j =>
      { pmf := fun x => s x * (qs j).pmf x + (1 - m j) * r.pmf x
        nonneg := fun x => add_nonneg (mul_nonneg (hs_mem x).1 ((qs j).nonneg x))
          (mul_nonneg (by linarith [(hm_mem j).2]) (r.nonneg x))
        sum_one := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, r.sum_one, mul_one]
          change m j + (1 - m j) = 1; ring }
    have hsum_m : ∑ j : Fin K, lam j * m j = 1 - d := by
      dsimp only [m]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ x : X, ∑ j : Fin K, lam j * (s x * (qs j).pmf x) = min (a.pmf x) (b.pmf x) := fun x => by
        calc ∑ j : Fin K, lam j * (s x * (qs j).pmf x)
            = s x * ∑ j : Fin K, lam j * (qs j).pmf x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = s x * a.pmf x := by rw [hmix x]
          _ = min (a.pmf x) (b.pmf x) := hsa x
      simp_rw [hinner, hmin_sum]
    have hsum_1m : ∑ j : Fin K, lam j * (1 - m j) = d := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1, hsum_m]; ring
    have hmix_b : ∀ x : X, ∑ j : Fin K, lam j * (qs' j).pmf x = b.pmf x := fun x => by
      dsimp only [qs']
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 : ∑ j : Fin K, lam j * (s x * (qs j).pmf x) = min (a.pmf x) (b.pmf x) := by
        calc ∑ j : Fin K, lam j * (s x * (qs j).pmf x)
            = s x * ∑ j : Fin K, lam j * (qs j).pmf x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = s x * a.pmf x := by rw [hmix x]
          _ = min (a.pmf x) (b.pmf x) := hsa x
      have h2 : ∑ j : Fin K, lam j * ((1 - m j) * r.pmf x) = max (b.pmf x - a.pmf x) 0 := by
        calc ∑ j : Fin K, lam j * ((1 - m j) * r.pmf x)
            = (∑ j : Fin K, lam j * (1 - m j)) * r.pmf x := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = d * (max (b.pmf x - a.pmf x) 0 / d) := by rw [hsum_1m]
          _ = max (b.pmf x - a.pmf x) 0 := mul_div_cancel₀ _ hd_pos.ne'
      rw [h1, h2]
      rcases le_total (a.pmf x) (b.pmf x) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    have hmem_b : ∑ j : Fin K, lam j * f (qs' j) ≤
        sSup {v : ℝ | ∃ (K : ℕ) (lam : Fin K → ℝ) (qs : Fin K → ProbDist X),
          0 < K ∧ (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin K, lam j = 1) ∧
          (∀ x : X, ∑ j : Fin K, lam j * (qs j).pmf x = b.pmf x) ∧
          v = ∑ j : Fin K, lam j * f (qs j)} :=
      le_csSup hbdd_b ⟨K, lam, qs', hK, hlam, hsum1, hmix_b, rfl⟩
    have hl1_j : ∀ j : Fin K, ∑ x : X, |(qs j).pmf x - (qs' j).pmf x| ≤ 2 * (1 - m j) := fun j => by
      have hpt : ∀ x : X, |(qs j).pmf x - (qs' j).pmf x| ≤ (1 - s x) * (qs j).pmf x + (1 - m j) * r.pmf x := fun x => by
        have heq : (qs j).pmf x - (qs' j).pmf x = (1 - s x) * (qs j).pmf x - (1 - m j) * r.pmf x := by
          dsimp [qs']; ring
        rw [heq]
        calc |(1 - s x) * (qs j).pmf x - (1 - m j) * r.pmf x|
            ≤ |(1 - s x) * (qs j).pmf x| + |(1 - m j) * r.pmf x| := abs_sub _ _
          _ = (1 - s x) * (qs j).pmf x + (1 - m j) * r.pmf x := by
              rw [abs_of_nonneg (mul_nonneg (by linarith [(hs_mem x).2]) ((qs j).nonneg x)),
                abs_of_nonneg (mul_nonneg (by linarith [(hm_mem j).2]) (r.nonneg x))]
      calc ∑ x : X, |(qs j).pmf x - (qs' j).pmf x|
          ≤ ∑ x : X, ((1 - s x) * (qs j).pmf x + (1 - m j) * r.pmf x) := Finset.sum_le_sum fun x _ => hpt x
        _ = (∑ x : X, (qs j).pmf x - ∑ x : X, s x * (qs j).pmf x) + (1 - m j) * ∑ x : X, r.pmf x := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
        _ = 2 * (1 - m j) := by rw [(qs j).sum_one, r.sum_one]; change (1 - m j) + (1 - m j) * 1 = _; ring
    have hdiff_f : ∑ j : Fin K, lam j * f (qs j) - ∑ j : Fin K, lam j * f (qs' j) ≤
        L * ∑ x : X, |a.pmf x - b.pmf x| := by
      calc ∑ j : Fin K, lam j * f (qs j) - ∑ j : Fin K, lam j * f (qs' j)
          = ∑ j : Fin K, lam j * (f (qs j) - f (qs' j)) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j : Fin K, lam j * (L * ∑ x : X, |(qs j).pmf x - (qs' j).pmf x|) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hf_lip (qs j) (qs' j))) (hlam j)
        _ ≤ ∑ j : Fin K, lam j * (L * (2 * (1 - m j))) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hl1_j j) hL) (hlam j)
        _ = L * (2 * ∑ j : Fin K, lam j * (1 - m j)) := by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = L * ∑ x : X, |a.pmf x - b.pmf x| := by rw [hsum_1m, hd_eq]
    linarith
  have h1 := honeside q₁ q₂
  have h2 := honeside q₂ q₁
  have hsym : ∑ x : X, |q₂.pmf x - q₁.pmf x| = ∑ x : X, |q₁.pmf x - q₂.pmf x| :=
    Finset.sum_congr rfl fun x _ => abs_sub_comm _ _
  rw [hsym] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Theorem 6(a) (Continuity of `C[f_W]`):** `concaveEnvelope (channelQuadForm W)` is
    uniformly continuous (in fact `L¹`-Lipschitz) on the simplex `ProbDist X`. -/
theorem thm6a_concaveEnvelope_continuous [Nonempty X] [Nonempty Y]
    (W : DMC X Y) (hWpos : ∀ x y, 0 < W.trans x y) :
    ∀ (Q : ProbDist X) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ Q' : ProbDist X,
      (∑ x : X, |Q'.pmf x - Q.pmf x|) ≤ δ →
      |concaveEnvelope (channelQuadForm W) Q' - concaveEnvelope (channelQuadForm W) Q| ≤ ε := by
  obtain ⟨M, hM, hbd, hlip⟩ := channelQuadForm_bounds W hWpos
  intro Q ε hε
  refine ⟨ε / (2 * M + 1), by positivity, fun Q' hQ' => ?_⟩
  have h1 := concaveEnvelope_lipschitz (channelQuadForm W) hM (by positivity) hbd hlip Q' Q
  calc |concaveEnvelope (channelQuadForm W) Q' - concaveEnvelope (channelQuadForm W) Q|
      ≤ 2 * M * ∑ x : X, |Q'.pmf x - Q.pmf x| := h1
    _ ≤ (2 * M + 1) * (ε / (2 * M + 1)) :=
        mul_le_mul (by linarith) hQ' (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- Constant-composition straight-line upper bound `SL_cc(W, Q, r)` for `r > 0`, obtained by
    taking `r₁ = 0` with `E_u = C[f_W]` and infimizing over `r₂ > r`. -/
noncomputable def straightLineCC (W : DMC X Y) (Q : ProbDist X) (r : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ r₂ : ℝ, r < r₂ ∧
    v = (1 - r / r₂) * concaveEnvelope (channelQuadForm W) Q +
        (r / r₂) * ccSpherePackingExp W Q r₂}

/-- **Theorem 6(a) (`SL_cc` upper bound):** Given `ZeroRateCCConverse W` on all input
    distributions, `upperCCReliability W Q r ≤ straightLineCC W Q r` for all `r > 0`. -/
theorem thm6a_straightLineCC_upper_bound [Nonempty X] [Nonempty Y]
    (W : DMC X Y) (hWpos : ∀ x y, 0 < W.trans x y)
    (hcc : ∀ Q' : ProbDist X, ZeroRateCCConverse W Q')
    (Q : ProbDist X) {r : ℝ} (hr : 0 < r) :
    upperCCReliability W Q r ≤ straightLineCC W Q r := by
  unfold straightLineCC
  refine le_csInf ⟨_, r + 1, by linarith, rfl⟩ ?_
  rintro _ ⟨r₂, hr₂, rfl⟩
  have hEu_usc : ∀ ε > 0, ∃ δ > 0, ∀ (Q' : ProbDist X) (_r' : ℝ),
      (∑ x : X, |Q'.pmf x - Q.pmf x|) ≤ δ → |_r' - 0| ≤ δ →
      concaveEnvelope (channelQuadForm W) Q' ≤ concaveEnvelope (channelQuadForm W) Q + ε := by
    intro ε hε
    obtain ⟨δ, hδ, hcont⟩ := thm6a_concaveEnvelope_continuous W hWpos Q ε hε
    exact ⟨δ, hδ, fun Q' _ hQ' _ => by linarith [(abs_le.mp (hcont Q' hQ')).2]⟩
  have h := thm6a_straight_line_bound W hWpos Q (fun Q' _ => concaveEnvelope (channelQuadForm W) Q')
    (fun Q' r' hr' => (hcc Q').bound r' hr') le_rfl hr hr₂ hEu_usc
  simpa [sub_zero] using h

/-- Uniform continuity of `shannonEntropy` on `ProbDist α` in `L¹` norm. -/
private lemma shannonEntropy_uniformContinuous_l1 (α : Type*) [Fintype α] :
    ∀ ε > 0, ∃ δ > 0, ∀ P Q : ProbDist α,
      (∑ a : α, |P.pmf a - Q.pmf a|) ≤ δ → |shannonEntropy P - shannonEntropy Q| ≤ ε := by
  intro ε hε
  let S : Set (α → ℝ) := {f | (∀ a, 0 ≤ f a ∧ f a ≤ 1) ∧ ∑ a : α, f a = 1}
  have hS_compact : IsCompact S := by
    have hbox : IsCompact {f : α → ℝ | ∀ a, f a ∈ Set.Icc (0 : ℝ) 1} := by
      simpa [Set.pi] using isCompact_univ_pi (fun _ : α => isCompact_Icc (a := (0 : ℝ)) (b := 1))
    have hclosed : IsClosed {f : α → ℝ | ∑ a : α, f a = 1} :=
      isClosed_eq (continuous_sum_finset_st Finset.univ _ fun a _ => continuous_apply a) continuous_const
    exact hbox.inter_right hclosed
  let Hfun : (α → ℝ) → ℝ := fun f => -(∑ a : α, if f a = 0 then 0 else f a * log2 (f a))
  have hcont_xlogx : Continuous (fun r : ℝ => if r = 0 then 0 else r * log2 r) := by
    have hmul : Continuous (fun r : ℝ => r * Real.log r / Real.log 2) :=
      Real.continuous_mul_log.div_const (Real.log 2)
    refine hmul.congr fun r => by by_cases hr : r = 0 <;> simp [hr, log2, mul_div_assoc]
  have hH_cont : Continuous Hfun :=
    (continuous_sum_finset_st Finset.univ _ fun a _ => hcont_xlogx.comp (continuous_apply a)).neg
  have huc := hS_compact.uniformContinuousOn_of_continuous hH_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hspec⟩ := huc ε hε
  refine ⟨δ / 2, by linarith, fun P Q hPQ => ?_⟩
  have hP_mem : P.pmf ∈ S := ⟨fun a => ⟨P.nonneg a, pmf_le_one_st P a⟩, P.sum_one⟩
  have hQ_mem : Q.pmf ∈ S := ⟨fun a => ⟨Q.nonneg a, pmf_le_one_st Q a⟩, Q.sum_one⟩
  have hdist : dist P.pmf Q.pmf < δ := by
    rw [dist_pi_lt_iff hδ]
    intro a
    rw [Real.dist_eq]
    have hle : |P.pmf a - Q.pmf a| ≤ ∑ b : α, |P.pmf b - Q.pmf b| :=
      Finset.single_le_sum (f := fun b : α => |P.pmf b - Q.pmf b|) (fun b _ => abs_nonneg _) (Finset.mem_univ a)
    linarith
  have hval := hspec P.pmf hP_mem Q.pmf hQ_mem hdist
  rw [Real.dist_eq] at hval
  have hHP : shannonEntropy P = Hfun P.pmf := shannonEntropy_eq_neg_ite_st P
  have hHQ : shannonEntropy Q = Hfun Q.pmf := shannonEntropy_eq_neg_ite_st Q
  rw [hHP, hHQ]; exact hval.le

/-- **Theorem 6(a) (Joint continuity of `SL_cc` on `𝒫(X) × (0, ∞)`):**
    For every `Q : ProbDist X`, `r > 0`, and `ε > 0`, there exists `δ > 0` such that
    for all `Q' : ProbDist X` with `∑ x, |Q'.pmf x - Q.pmf x| ≤ δ` and all `r'` with `|r' - r| ≤ δ`,
    `|straightLineCC W Q' r' - straightLineCC W Q r| ≤ ε`. -/
theorem thm6a_straightLineCC_continuous [Nonempty X] [Nonempty Y]
    (W : DMC X Y) (hWpos : ∀ x y, 0 < W.trans x y)
    (Q : ProbDist X) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (Q' : ProbDist X) (r' : ℝ),
      (∑ x : X, |Q'.pmf x - Q.pmf x|) ≤ δ → |r' - r| ≤ δ →
      |straightLineCC W Q' r' - straightLineCC W Q r| ≤ ε := by
  -- Uniform upper bound `B_W` on both `C[f_W]` and `E_sp,cc`
  obtain ⟨M_q, hMq_nn, hq_bd, hq_lip⟩ := channelQuadForm_bounds W hWpos
  have hwMin_pos : 0 < wMin W := wMin_pos W hWpos
  have hwMin_le1 : wMin W ≤ 1 := by
    have h1 := wMin_le W (Classical.arbitrary X) (Classical.arbitrary Y)
    have h2 : W.trans (Classical.arbitrary X) (Classical.arbitrary Y) ≤ 1 := by
      have := Finset.single_le_sum (f := fun y => W.trans (Classical.arbitrary X) y)
        (fun y _ => W.nonneg _ y) (Finset.mem_univ (Classical.arbitrary Y))
      linarith [W.sum_one (Classical.arbitrary X)]
    linarith
  set B_kl : ℝ := -log2 (wMin W)
  have hBkl_nn : 0 ≤ B_kl := by
    dsimp [B_kl]; unfold log2
    have hle : Real.log (wMin W) ≤ 0 := Real.log_nonpos hwMin_pos.le hwMin_le1
    have hpos : 0 < Real.log 2 := Real.log_pos one_lt_two
    linarith [div_nonpos_of_nonpos_of_nonneg hle hpos.le]
  set B : ℝ := max M_q B_kl + 1
  have hB_pos : 0 < B := by dsimp [B]; linarith [le_max_left M_q B_kl]
  have hkl_row_bd : ∀ (V : DMC X Y) (x : X), 0 ≤ klDivergence (dmcRow V x) (dmcRow W x) ∧
      klDivergence (dmcRow V x) (dmcRow W x) ≤ B_kl := fun V x => by
    refine ⟨klDivergence_nonneg _ _ (fun y hy => absurd hy (hWpos x y).ne'), ?_⟩
    unfold klDivergence dmcRow
    calc ∑ y : Y, (if V.trans x y ≤ 0 then 0 else V.trans x y * log2 (V.trans x y / W.trans x y))
        ≤ ∑ y : Y, V.trans x y * B_kl := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hv : V.trans x y ≤ 0
          · rw [if_pos hv]; exact mul_nonneg (V.nonneg x y) hBkl_nn
          · rw [if_neg hv]
            have hv_pos : 0 < V.trans x y := lt_of_not_ge hv
            have hv_le1 : V.trans x y ≤ 1 := by
              have := Finset.single_le_sum (f := fun y' => V.trans x y')
                (fun y' _ => V.nonneg x y') (Finset.mem_univ y)
              linarith [V.sum_one x]
            have hdiv_le : V.trans x y / W.trans x y ≤ (wMin W)⁻¹ := by
              rw [div_le_iff₀ (hWpos x y), inv_mul_eq_div, le_div_iff₀ hwMin_pos]
              have := wMin_le W x y; nlinarith
            have hlog_le : log2 (V.trans x y / W.trans x y) ≤ B_kl := by
              have := log2_le_log2 (div_pos hv_pos (hWpos x y)) hdiv_le
              rwa [log2_inv_st hwMin_pos] at this
            exact mul_le_mul_of_nonneg_left hlog_le hv_pos.le
      _ = B_kl := by rw [← Finset.sum_mul, V.sum_one x, one_mul]
  have hcond_bd : ∀ (V : DMC X Y) (Q' : ProbDist X), 0 ≤ condKLDivergence V W Q' ∧
      condKLDivergence V W Q' ≤ B_kl := fun V Q' => by
    unfold condKLDivergence
    refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg (Q'.nonneg x) (hkl_row_bd V x).1, ?_⟩
    calc ∑ x : X, Q'.pmf x * klDivergence (dmcRow V x) (dmcRow W x)
        ≤ ∑ x : X, Q'.pmf x * B_kl := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hkl_row_bd V x).2 (Q'.nonneg x)
      _ = B_kl := by rw [← Finset.sum_mul, Q'.sum_one, one_mul]
  have hcond_lip : ∀ (V : DMC X Y) (Q₁ Q₂ : ProbDist X),
      |condKLDivergence V W Q₁ - condKLDivergence V W Q₂| ≤ B_kl * ∑ x : X, |Q₁.pmf x - Q₂.pmf x| := by
    intro V Q₁ Q₂
    unfold condKLDivergence
    rw [← Finset.sum_sub_distrib]
    calc |∑ x : X, (Q₁.pmf x * klDivergence (dmcRow V x) (dmcRow W x) -
            Q₂.pmf x * klDivergence (dmcRow V x) (dmcRow W x))|
        ≤ ∑ x : X, |(Q₁.pmf x - Q₂.pmf x) * klDivergence (dmcRow V x) (dmcRow W x)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun x _ => by ring_nf
      _ ≤ ∑ x : X, |Q₁.pmf x - Q₂.pmf x| * B_kl := Finset.sum_le_sum fun x _ => by
          rw [abs_mul, abs_of_nonneg (hkl_row_bd V x).1]
          exact mul_le_mul_of_nonneg_left (hkl_row_bd V x).2 (abs_nonneg _)
      _ = B_kl * ∑ x : X, |Q₁.pmf x - Q₂.pmf x| := by rw [← Finset.sum_mul, mul_comm]
  have hC_bd : ∀ Q' : ProbDist X, 0 ≤ concaveEnvelope (channelQuadForm W) Q' ∧
      concaveEnvelope (channelQuadForm W) Q' ≤ M_q := fun Q' => by
    have hne : {v : ℝ | ∃ (K : ℕ) (lam : Fin K → ℝ) (qs : Fin K → ProbDist X),
        0 < K ∧ (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin K, lam j = 1) ∧
        (∀ x : X, ∑ j : Fin K, lam j * (qs j).pmf x = Q'.pmf x) ∧
        v = ∑ j : Fin K, lam j * channelQuadForm W (qs j)}.Nonempty :=
      ⟨channelQuadForm W Q', 1, fun _ => 1, fun _ => Q', Nat.zero_lt_one, fun _ => zero_le_one,
        by simp, fun _ => by simp, by simp⟩
    have hbdd : BddAbove {v : ℝ | ∃ (K : ℕ) (lam : Fin K → ℝ) (qs : Fin K → ProbDist X),
        0 < K ∧ (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin K, lam j = 1) ∧
        (∀ x : X, ∑ j : Fin K, lam j * (qs j).pmf x = Q'.pmf x) ∧
        v = ∑ j : Fin K, lam j * channelQuadForm W (qs j)} :=
      ⟨M_q, by
        rintro _ ⟨K, lam, qs, _, hlam, hsum1, _, rfl⟩
        calc ∑ j : Fin K, lam j * channelQuadForm W (qs j)
            ≤ ∑ j : Fin K, lam j * M_q := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hq_bd (qs j)).2 (hlam j)
          _ = M_q := by rw [← Finset.sum_mul, hsum1, one_mul]⟩
    unfold concaveEnvelope
    refine ⟨le_trans (hq_bd Q').1 (le_csSup hbdd ⟨1, fun _ => 1, fun _ => Q', Nat.zero_lt_one,
      fun _ => zero_le_one, by simp, fun _ => by simp, by simp⟩), csSup_le hne fun v hv => ?_⟩
    rcases hv with ⟨K, lam, qs, _, hlam, hsum1, _, rfl⟩
    calc ∑ j : Fin K, lam j * channelQuadForm W (qs j)
        ≤ ∑ j : Fin K, lam j * M_q := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hq_bd (qs j)).2 (hlam j)
      _ = M_q := by rw [← Finset.sum_mul, hsum1, one_mul]
  have hsp_bd : ∀ (Q' : ProbDist X) {r₂ : ℝ}, 0 ≤ r₂ →
      0 ≤ ccSpherePackingExp W Q' r₂ ∧ ccSpherePackingExp W Q' r₂ ≤ B_kl := fun Q' {r₂} hr₂ => by
    unfold ccSpherePackingExp
    refine ⟨Real.sInf_nonneg (by rintro _ ⟨V, _, rfl⟩; exact (hcond_bd V Q').1), ?_⟩
    have hbdd : BddBelow {v : ℝ | ∃ V : DMC X Y, V.mutualInfo Q' ≤ r₂ ∧ v = condKLDivergence V W Q'} :=
      ⟨0, by rintro _ ⟨V, _, rfl⟩; exact (hcond_bd V Q').1⟩
    exact le_trans (csInf_le hbdd ⟨uniformDMC, by rw [uniformDMC_mutualInfo]; exact hr₂, rfl⟩)
      (hcond_bd uniformDMC Q').2
  have hSL_bdd : ∀ (Q' : ProbDist X) {r' : ℝ}, 0 < r' →
      BddBelow {v : ℝ | ∃ r₂ : ℝ, r' < r₂ ∧
        v = (1 - r' / r₂) * concaveEnvelope (channelQuadForm W) Q' +
            (r' / r₂) * ccSpherePackingExp W Q' r₂} := fun Q' {r'} hr' =>
    ⟨0, by
      rintro _ ⟨r₂, hr₂, rfl⟩
      have h1 : 0 ≤ 1 - r' / r₂ := by rw [sub_nonneg, div_le_one (by linarith)]; exact hr₂.le
      have h2 : 0 ≤ r' / r₂ := div_nonneg hr'.le (by linarith)
      exact add_nonneg (mul_nonneg h1 (hC_bd Q').1) (mul_nonneg h2 (hsp_bd Q' (by linarith)).1)⟩
  -- Part 1 (Upper semicontinuity): pick `r₂ > r` nearly attaining `straightLineCC W Q r`
  have hne_SL : {v : ℝ | ∃ r₂ : ℝ, r < r₂ ∧
      v = (1 - r / r₂) * concaveEnvelope (channelQuadForm W) Q +
          (r / r₂) * ccSpherePackingExp W Q r₂}.Nonempty := ⟨_, r + 1, by linarith, rfl⟩
  obtain ⟨_, ⟨r₂_u, hr₂_u, rfl⟩, hr₂_u_lt⟩ :=
    exists_lt_of_csInf_lt hne_SL (show straightLineCC W Q r < straightLineCC W Q r + ε / 4 by linarith)
  have hr₂_u_pos : 0 < r₂_u := by linarith
  obtain ⟨V_u, δ_sp, hδsp_pos, hVu_spec⟩ :=
    exists_strict_feasible_channel W hWpos Q hr₂_u_pos (ε := ε / 4) (by linarith)
  obtain ⟨δ_c1, hδc1_pos, hC_cont1⟩ := thm6a_concaveEnvelope_continuous W hWpos Q (ε / 4) (by linarith)
  set δ_u := min δ_sp (min δ_c1 (min ((r₂_u - r) / 2) (min (r / 2) (ε * r₂_u / (8 * B)))))
  have hδu_pos : 0 < δ_u :=
    lt_min hδsp_pos (lt_min hδc1_pos (lt_min (by linarith) (lt_min (by linarith) (by positivity))))
  -- Part 2 (Lower semicontinuity): uniform continuity of `V.mutualInfo` in `Q`
  set η : ℝ := ε * r / (32 * B)
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ_HX, hδHX, hHX⟩ := shannonEntropy_uniformContinuous_l1 X (η / 3) (by positivity)
  obtain ⟨δ_HY, hδHY, hHY⟩ := shannonEntropy_uniformContinuous_l1 Y (η / 3) (by positivity)
  obtain ⟨δ_HXY, hδHXY, hHXY⟩ := shannonEntropy_uniformContinuous_l1 (X × Y) (η / 3) (by positivity)
  set δ_l := min (min δ_HX (min δ_HY δ_HXY)) (min (r / 2) (min (ε / (16 * B)) (min (ε * r / (32 * B)) (ε / (8 * M_q + 1)))))
  have hδl_pos : 0 < δ_l :=
    lt_min (lt_min hδHX (lt_min hδHY hδHXY))
      (lt_min (by linarith) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  set δ := min δ_u δ_l
  have hδ_pos : 0 < δ := lt_min hδu_pos hδl_pos
  refine ⟨δ, hδ_pos, fun Q' r' hQ' hr' => ?_⟩
  have hr'_pos : 0 < r' := by
    have h1 : δ ≤ r / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith [(abs_le.mp hr').1]
  have h_upper : straightLineCC W Q' r' ≤ straightLineCC W Q r + ε := by
    have hQ'_sp : (∑ x : X, |Q'.pmf x - Q.pmf x|) ≤ δ_sp :=
      le_trans hQ' (le_trans (min_le_left _ _) (min_le_left _ _))
    have hQ'_c1 : (∑ x : X, |Q'.pmf x - Q.pmf x|) ≤ δ_c1 :=
      le_trans hQ' (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hr'_lt_r2 : r' < r₂_u := by
      have h1 : δ ≤ (r₂_u - r) / 2 :=
        le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      linarith [(abs_le.mp hr').2]
    have hV_feas := hVu_spec Q' hQ'_sp
    have hsp_le : ccSpherePackingExp W Q' r₂_u ≤ ccSpherePackingExp W Q r₂_u + ε / 4 := by
      unfold ccSpherePackingExp
      have hbdd : BddBelow {v : ℝ | ∃ V : DMC X Y, V.mutualInfo Q' ≤ r₂_u ∧ v = condKLDivergence V W Q'} :=
        ⟨0, by rintro _ ⟨V, _, rfl⟩; exact (hcond_bd V Q').1⟩
      exact le_trans (csInf_le hbdd ⟨V_u, by linarith [hV_feas.1], rfl⟩) hV_feas.2.le
    have hC_le : concaveEnvelope (channelQuadForm W) Q' ≤ concaveEnvelope (channelQuadForm W) Q + ε / 4 := by
      linarith [(abs_le.mp (hC_cont1 Q' hQ'_c1)).2]
    have hSL_le : straightLineCC W Q' r' ≤
        (1 - r' / r₂_u) * concaveEnvelope (channelQuadForm W) Q' +
        (r' / r₂_u) * ccSpherePackingExp W Q' r₂_u :=
      csInf_le (hSL_bdd Q' hr'_pos) ⟨r₂_u, hr'_lt_r2, rfl⟩
    have hlam_diff : |r' / r₂_u - r / r₂_u| ≤ ε / (8 * B) := by
      rw [← sub_div, abs_div, abs_of_pos (by linarith : 0 < r₂_u)]
      have h1 : δ ≤ ε * r₂_u / (8 * B) :=
        le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
      rw [div_le_iff₀ (by linarith : 0 < r₂_u)]
      have : ε / (8 * B) * r₂_u = ε * r₂_u / (8 * B) := by ring
      linarith
    have hwt1 : 0 ≤ 1 - r' / r₂_u := by rw [sub_nonneg, div_le_one (by linarith)]; exact hr'_lt_r2.le
    have hwt2 : 0 ≤ r' / r₂_u := div_nonneg hr'_pos.le (by linarith)
    have hstep1 : (1 - r' / r₂_u) * concaveEnvelope (channelQuadForm W) Q' +
        (r' / r₂_u) * ccSpherePackingExp W Q' r₂_u ≤
        (1 - r' / r₂_u) * concaveEnvelope (channelQuadForm W) Q +
        (r' / r₂_u) * ccSpherePackingExp W Q r₂_u + ε / 4 := by
      have ha := mul_le_mul_of_nonneg_left hC_le hwt1
      have hb := mul_le_mul_of_nonneg_left hsp_le hwt2
      linarith
    have hstep2 : (1 - r' / r₂_u) * concaveEnvelope (channelQuadForm W) Q +
        (r' / r₂_u) * ccSpherePackingExp W Q r₂_u -
        ((1 - r / r₂_u) * concaveEnvelope (channelQuadForm W) Q +
        (r / r₂_u) * ccSpherePackingExp W Q r₂_u) ≤ ε / 4 := by
      have heq : (1 - r' / r₂_u) * concaveEnvelope (channelQuadForm W) Q +
          (r' / r₂_u) * ccSpherePackingExp W Q r₂_u -
          ((1 - r / r₂_u) * concaveEnvelope (channelQuadForm W) Q +
          (r / r₂_u) * ccSpherePackingExp W Q r₂_u) =
          (r' / r₂_u - r / r₂_u) * (ccSpherePackingExp W Q r₂_u - concaveEnvelope (channelQuadForm W) Q) := by ring
      rw [heq]
      have habs : |ccSpherePackingExp W Q r₂_u - concaveEnvelope (channelQuadForm W) Q| ≤ 2 * B := by
        have h1 := hsp_bd Q (by linarith : 0 ≤ r₂_u)
        have h2 := hC_bd Q
        have hB1 : M_q ≤ B := by dsimp [B]; linarith [le_max_left M_q B_kl]
        have hB2 : B_kl ≤ B := by dsimp [B]; linarith [le_max_right M_q B_kl]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc (r' / r₂_u - r / r₂_u) * (ccSpherePackingExp W Q r₂_u - concaveEnvelope (channelQuadForm W) Q)
          ≤ |(r' / r₂_u - r / r₂_u) * (ccSpherePackingExp W Q r₂_u - concaveEnvelope (channelQuadForm W) Q)| :=
            le_abs_self _
        _ = |r' / r₂_u - r / r₂_u| * |ccSpherePackingExp W Q r₂_u - concaveEnvelope (channelQuadForm W) Q| :=
            abs_mul _ _
        _ ≤ (ε / (8 * B)) * (2 * B) := mul_le_mul hlam_diff habs (abs_nonneg _) (by positivity)
        _ = ε / 4 := by field_simp [hB_pos.ne']; ring
    linarith
  have h_lower : straightLineCC W Q r - ε ≤ straightLineCC W Q' r' := by
    unfold straightLineCC
    refine le_csInf ⟨_, r' + 1, by linarith, rfl⟩ ?_
    rintro _ ⟨r₂, hr₂, rfl⟩
    set r₂' := r₂ + η + δ
    have hr₂'_gt : r < r₂' := by
      have h1 : r - δ ≤ r' := by linarith [(abs_le.mp hr').1]
      dsimp [r₂']; linarith
    have hsp_lsc : ccSpherePackingExp W Q r₂' ≤ ccSpherePackingExp W Q' r₂ + B_kl * δ := by
      unfold ccSpherePackingExp
      have hne' : {v : ℝ | ∃ V : DMC X Y, V.mutualInfo Q' ≤ r₂ ∧ v = condKLDivergence V W Q'}.Nonempty :=
        ⟨condKLDivergence uniformDMC W Q', uniformDMC, by rw [uniformDMC_mutualInfo]; linarith, rfl⟩
      have hbddQ : BddBelow {v : ℝ | ∃ V : DMC X Y, V.mutualInfo Q ≤ r₂' ∧ v = condKLDivergence V W Q} :=
        ⟨0, by rintro _ ⟨V, _, rfl⟩; exact (hcond_bd V Q).1⟩
      suffices h : sInf {v : ℝ | ∃ V : DMC X Y, V.mutualInfo Q ≤ r₂' ∧ v = condKLDivergence V W Q} - B_kl * δ ≤
          sInf {v : ℝ | ∃ V : DMC X Y, V.mutualInfo Q' ≤ r₂ ∧ v = condKLDivergence V W Q'} by linarith
      refine le_csInf hne' ?_
      rintro _ ⟨V, hV_mi, rfl⟩
      -- Show `V.mutualInfo Q ≤ V.mutualInfo Q' + η ≤ r₂'`
      have hmi_diff : |V.mutualInfo Q' - V.mutualInfo Q| ≤ η := by
        have hfst : ∀ P : ProbDist X, (V.joint P).fst = P := fun P => by
          apply probDist_eq_of_pmf_eq''; intro x; dsimp [ProbDist.fst, DMC.joint]
          rw [← Finset.mul_sum, V.sum_one x, mul_one]
        have hl1_joint : ∑ xy : X × Y, |(V.joint Q').pmf xy - (V.joint Q).pmf xy| =
            ∑ x : X, |Q'.pmf x - Q.pmf x| := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hpt : ∀ y : Y, |(V.joint Q').pmf (x, y) - (V.joint Q).pmf (x, y)| =
              |Q'.pmf x - Q.pmf x| * V.trans x y := fun y => by
            dsimp [DMC.joint]; rw [← sub_mul, abs_mul, abs_of_nonneg (V.nonneg x y)]
          simp_rw [hpt, ← Finset.mul_sum, V.sum_one x, mul_one]
        have hl1_snd : ∑ y : Y, |(V.joint Q').snd.pmf y - (V.joint Q).snd.pmf y| ≤
            ∑ x : X, |Q'.pmf x - Q.pmf x| := by
          calc ∑ y : Y, |(V.joint Q').snd.pmf y - (V.joint Q).snd.pmf y|
              = ∑ y : Y, |∑ x : X, (Q'.pmf x - Q.pmf x) * V.trans x y| :=
                Finset.sum_congr rfl fun y _ => by
                  dsimp [ProbDist.snd, DMC.joint]; rw [← Finset.sum_sub_distrib]
                  congr 1; exact Finset.sum_congr rfl fun x _ => by ring
            _ ≤ ∑ y : Y, ∑ x : X, |(Q'.pmf x - Q.pmf x) * V.trans x y| :=
                Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
            _ = ∑ x : X, ∑ y : Y, |Q'.pmf x - Q.pmf x| * V.trans x y := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
                  rw [abs_mul, abs_of_nonneg (V.nonneg x y)]
            _ = ∑ x : X, |Q'.pmf x - Q.pmf x| := Finset.sum_congr rfl fun x _ => by
                rw [← Finset.mul_sum, V.sum_one x, mul_one]
        have hδ_HX : (∑ x : X, |Q'.pmf x - Q.pmf x|) ≤ δ_HX :=
          le_trans hQ' (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
        have hδ_HY : (∑ y : Y, |(V.joint Q').snd.pmf y - (V.joint Q).snd.pmf y|) ≤ δ_HY :=
          le_trans hl1_snd (le_trans hQ' (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
        have hδ_HXY : (∑ xy : X × Y, |(V.joint Q').pmf xy - (V.joint Q).pmf xy|) ≤ δ_HXY :=
          le_trans hl1_joint.le (le_trans hQ' (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))
        have h1 := hHX Q' Q hδ_HX
        have h2 := hHY (V.joint Q').snd (V.joint Q).snd hδ_HY
        have h3 := hHXY (V.joint Q') (V.joint Q) hδ_HXY
        unfold DMC.mutualInfo mutualInfo
        rw [hfst Q', hfst Q]
        have htri : |(shannonEntropy Q' + shannonEntropy (V.joint Q').snd - shannonEntropy (V.joint Q')) -
            (shannonEntropy Q + shannonEntropy (V.joint Q).snd - shannonEntropy (V.joint Q))| ≤
            |shannonEntropy Q' - shannonEntropy Q| +
            |shannonEntropy (V.joint Q').snd - shannonEntropy (V.joint Q).snd| +
            |shannonEntropy (V.joint Q') - shannonEntropy (V.joint Q)| := by
          have heq : (shannonEntropy Q' + shannonEntropy (V.joint Q').snd - shannonEntropy (V.joint Q')) -
              (shannonEntropy Q + shannonEntropy (V.joint Q).snd - shannonEntropy (V.joint Q)) =
              ((shannonEntropy Q' - shannonEntropy Q) +
               (shannonEntropy (V.joint Q').snd - shannonEntropy (V.joint Q).snd)) -
              (shannonEntropy (V.joint Q') - shannonEntropy (V.joint Q)) := by ring
          rw [heq]
          exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        linarith
      have hV_miQ : V.mutualInfo Q ≤ r₂' := by dsimp [r₂']; linarith [(abs_le.mp hmi_diff).1]
      have hkl_diff := hcond_lip V Q' Q
      have hkl_le : condKLDivergence V W Q ≤ condKLDivergence V W Q' + B_kl * δ := by
        have := (abs_le.mp hkl_diff).1
        have hle := mul_le_mul_of_nonneg_left hQ' hBkl_nn
        linarith
      have hcs := csInf_le hbddQ ⟨V, hV_miQ, rfl⟩
      linarith
    have hSL_Q : sInf {v : ℝ | ∃ r₂ : ℝ, r < r₂ ∧
        v = (1 - r / r₂) * concaveEnvelope (channelQuadForm W) Q +
            (r / r₂) * ccSpherePackingExp W Q r₂} ≤
        (1 - r / r₂') * concaveEnvelope (channelQuadForm W) Q +
        (r / r₂') * ccSpherePackingExp W Q r₂' :=
      csInf_le (hSL_bdd Q hr) ⟨r₂', hr₂'_gt, rfl⟩
    have hC_diff : concaveEnvelope (channelQuadForm W) Q ≤
        concaveEnvelope (channelQuadForm W) Q' + ε / 4 := by
      have h1 := concaveEnvelope_lipschitz (channelQuadForm W) hMq_nn (by positivity) hq_bd hq_lip Q' Q
      have hδ_Mq : δ ≤ ε / (8 * M_q + 1) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
      have h2 : 2 * M_q * δ ≤ ε / 4 := by
        have h3 : 2 * M_q * δ ≤ (2 * M_q + 1 / 4) * (ε / (8 * M_q + 1)) :=
          mul_le_mul (by linarith) hδ_Mq hδ_pos.le (by positivity)
        have h4 : (2 * M_q + 1 / 4) * (ε / (8 * M_q + 1)) = ε / 4 := by
          field_simp [(by positivity : (0 : ℝ) < 8 * M_q + 1).ne']; ring
        linarith
      have h3 : 2 * M_q * ∑ x : X, |Q'.pmf x - Q.pmf x| ≤ 2 * M_q * δ :=
        mul_le_mul_of_nonneg_left hQ' (by positivity)
      linarith [(abs_le.mp h1).1]
    have hBkl_δ : B_kl * δ ≤ ε / 4 := by
      have hδ_B : δ ≤ ε / (16 * B) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hBkl_le_B : B_kl ≤ B := by dsimp [B]; linarith [le_max_right M_q B_kl]
      calc B_kl * δ ≤ B * (ε / (16 * B)) := mul_le_mul hBkl_le_B hδ_B hδ_pos.le hB_pos.le
        _ = ε / 16 := by field_simp [hB_pos.ne']
        _ ≤ ε / 4 := by linarith
    have hlam_diff : |r / r₂' - r' / r₂| ≤ ε / (4 * B) := by
      have hr'_ge : r / 2 ≤ r' := by
        have h1 : δ ≤ r / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        linarith [(abs_le.mp hr').1]
      have hr2_ge : r / 2 ≤ r₂ := by linarith
      have hr2'_ge : r / 2 ≤ r₂' := by dsimp [r₂']; linarith
      have heq : r / r₂' - r' / r₂ = (r - r') / r₂' + (r' / r₂) * ((r₂ - r₂') / r₂') := by
        field_simp [(by linarith : r₂ ≠ 0), (by linarith : r₂' ≠ 0)]; ring
      rw [heq]
      have h1 : |(r - r') / r₂'| ≤ δ / (r / 2) := by
        rw [abs_div, abs_of_pos (by linarith : 0 < r₂'), abs_sub_comm]
        exact div_le_div₀ hδ_pos.le hr' (by linarith) hr2'_ge
      have h2 : |(r' / r₂) * ((r₂ - r₂') / r₂')| ≤ (η + δ) / (r / 2) := by
        rw [abs_mul, abs_of_pos (div_pos hr'_pos (by linarith)), abs_div, abs_of_pos (by linarith : 0 < r₂')]
        have hrr : r' / r₂ ≤ 1 := (div_le_one (by linarith)).mpr hr₂.le
        have hsub : |r₂ - r₂'| = η + δ := by
          rw [show r₂ - r₂' = -(η + δ) by dsimp [r₂']; ring, abs_neg, abs_of_pos (by linarith)]
        rw [hsub]
        calc (r' / r₂) * ((η + δ) / r₂') ≤ 1 * ((η + δ) / r₂') :=
              mul_le_mul_of_nonneg_right hrr (div_nonneg (by linarith) (by linarith))
          _ = (η + δ) / r₂' := one_mul _
          _ ≤ (η + δ) / (r / 2) := div_le_div_of_nonneg_left (by linarith) (by linarith) hr2'_ge
      have hδ_r : δ ≤ ε * r / (32 * B) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
      have hbound : δ / (r / 2) + (η + δ) / (r / 2) ≤ ε / (4 * B) := by
        have h3 : (2 * δ + η) / (r / 2) ≤ (3 * (ε * r / (32 * B))) / (r / 2) :=
          div_le_div_of_nonneg_right (by dsimp [η]; linarith) (by linarith)
        have h4 : (3 * (ε * r / (32 * B))) / (r / 2) = 3 * ε / (16 * B) := by
          field_simp [hr.ne', hB_pos.ne']; ring
        have h5 : δ / (r / 2) + (η + δ) / (r / 2) = (2 * δ + η) / (r / 2) := by ring
        have h6 : 3 * ε / (16 * B) ≤ ε / (4 * B) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
      exact (abs_add_le _ _).trans (by linarith)
    have hwt1 : 0 ≤ 1 - r / r₂' := by rw [sub_nonneg, div_le_one (by linarith)]; exact hr₂'_gt.le
    have hwt2 : 0 ≤ r / r₂' := div_nonneg hr.le (by linarith)
    have hstep1 : (1 - r / r₂') * concaveEnvelope (channelQuadForm W) Q +
        (r / r₂') * ccSpherePackingExp W Q r₂' ≤
        (1 - r / r₂') * concaveEnvelope (channelQuadForm W) Q' +
        (r / r₂') * ccSpherePackingExp W Q' r₂ + ε / 4 := by
      have ha := mul_le_mul_of_nonneg_left hC_diff hwt1
      have hb := mul_le_mul_of_nonneg_left
        (show ccSpherePackingExp W Q r₂' ≤ ccSpherePackingExp W Q' r₂ + ε / 4 by linarith) hwt2
      linarith
    have hstep2 : (1 - r / r₂') * concaveEnvelope (channelQuadForm W) Q' +
        (r / r₂') * ccSpherePackingExp W Q' r₂ -
        ((1 - r' / r₂) * concaveEnvelope (channelQuadForm W) Q' +
        (r' / r₂) * ccSpherePackingExp W Q' r₂) ≤ ε / 2 := by
      have heq : (1 - r / r₂') * concaveEnvelope (channelQuadForm W) Q' +
          (r / r₂') * ccSpherePackingExp W Q' r₂ -
          ((1 - r' / r₂) * concaveEnvelope (channelQuadForm W) Q' +
          (r' / r₂) * ccSpherePackingExp W Q' r₂) =
          (r / r₂' - r' / r₂) * (ccSpherePackingExp W Q' r₂ - concaveEnvelope (channelQuadForm W) Q') := by ring
      rw [heq]
      have habs : |ccSpherePackingExp W Q' r₂ - concaveEnvelope (channelQuadForm W) Q'| ≤ 2 * B := by
        have h1 := hsp_bd Q' (by linarith : 0 ≤ r₂)
        have h2 := hC_bd Q'
        have hB1 : M_q ≤ B := by dsimp [B]; linarith [le_max_left M_q B_kl]
        have hB2 : B_kl ≤ B := by dsimp [B]; linarith [le_max_right M_q B_kl]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc (r / r₂' - r' / r₂) * (ccSpherePackingExp W Q' r₂ - concaveEnvelope (channelQuadForm W) Q')
          ≤ |(r / r₂' - r' / r₂) * (ccSpherePackingExp W Q' r₂ - concaveEnvelope (channelQuadForm W) Q')| :=
            le_abs_self _
        _ = |r / r₂' - r' / r₂| * |ccSpherePackingExp W Q' r₂ - concaveEnvelope (channelQuadForm W) Q'| :=
            abs_mul _ _
        _ ≤ (ε / (4 * B)) * (2 * B) := mul_le_mul hlam_diff habs (abs_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp [hB_pos.ne']; ring
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Theorem 6(c): Closed-Form `E_sp^{BSC}(p, r) = D₂(h₂⁻¹(1 - r) ‖ p)` -/

/-- Closed-form BSC sphere-packing exponent: `D₂(h₂⁻¹(1 - r) ‖ p)` for `r ≤ 1 - h₂(p)` and `0` otherwise. -/
noncomputable def bscSpherePackingClosed (p r : ℝ) : ℝ :=
  if r ≤ 1 - binaryEntropy p then binaryKL (invBinaryEntropy (1 - r)) p else 0

/-- Monotonicity of `t ↦ D₂(t ‖ p)` on `[p, 1]`: for `0 < p ≤ q ≤ t ≤ 1`,
    `binaryKL q p ≤ klDivergence (Bern t) (Bern p)`. -/
private lemma binaryKL_mono_right {p q t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : p ≤ q) (hq1 : q < 1) (hqt : q ≤ t) (ht1 : t ≤ 1) :
    binaryKL q p ≤
      (if t ≤ 0 then 0 else t * log2 (t / p)) +
      (if 1 - t ≤ 0 then 0 else (1 - t) * log2 ((1 - t) / (1 - p))) := by
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  have ht0 : 0 < t := lt_of_lt_of_le hq0 hqt
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hratio_ge1 : 1 ≤ (q * (1 - p)) / ((1 - q) * p) := by
    rw [one_le_div (by positivity)]; nlinarith
  have hlog_nn : 0 ≤ log2 (q / p) - log2 ((1 - q) / (1 - p)) := by
    have heq : log2 (q / p) - log2 ((1 - q) / (1 - p)) = log2 ((q * (1 - p)) / ((1 - q) * p)) := by
      rw [log2_div hq0 hp0, log2_div h1q h1p, log2_div (by positivity) (by positivity),
        log2_mul hq0 h1p, log2_mul h1q hp0]; ring
    rw [heq]; unfold log2; exact div_nonneg (Real.log_nonneg hratio_ge1) (Real.log_pos one_lt_two).le
  -- Define Bernoulli distributions `Pt, Pq` and use `klDivergence Pt Pq ≥ 0`
  let Pt : ProbDist Bool :=
    { pmf := fun b => if b then t else 1 - t
      nonneg := fun b => by cases b <;> simp <;> linarith
      sum_one := by simp [Fintype.sum_bool] }
  let Pq : ProbDist Bool :=
    { pmf := fun b => if b then q else 1 - q
      nonneg := fun b => by cases b <;> simp <;> linarith
      sum_one := by simp [Fintype.sum_bool] }
  have hkl_nn : 0 ≤ klDivergence Pt Pq := klDivergence_nonneg Pt Pq (fun b hb => by
    cases b <;> simp [Pq] at hb <;> linarith)
  have hkl_eq : klDivergence Pt Pq =
      ((if t ≤ 0 then 0 else t * log2 (t / p)) +
       (if 1 - t ≤ 0 then 0 else (1 - t) * log2 ((1 - t) / (1 - p)))) -
      binaryKL q p - (t - q) * (log2 (q / p) - log2 ((1 - q) / (1 - p))) := by
    unfold klDivergence binaryKL Pt Pq
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, if_neg (not_le.mpr ht0)]
    by_cases h1t : 1 - t ≤ 0
    · have ht_eq1 : t = 1 := by linarith
      simp only [if_pos h1t, ht_eq1, log2_div one_pos hq0, log2_div one_pos hp0, log2_div hq0 hp0, log2_div h1q h1p, log2_one_st]
      ring
    · have h1t_pos : 0 < 1 - t := lt_of_not_ge h1t
      simp only [if_neg h1t, log2_div ht0 hq0, log2_div h1t_pos h1q, log2_div ht0 hp0, log2_div h1t_pos h1p,
        log2_div hq0 hp0, log2_div h1q h1p]
      ring
  nlinarith

/-- **Theorem 6(c) (Closed-form BSC sphere-packing exponent):**
    For `0 < p < 1/2` and `r ≥ 0`,
    `ccSpherePackingExp (bsc p ...) ProbDist.uniform r = bscSpherePackingClosed p r`
    (i.e. `binaryKL (invBinaryEntropy (1 - r)) p` when `r ≤ 1 - binaryEntropy p`, and `0` otherwise). -/
theorem ccSpherePackingExp_bsc_eq {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (hr0 : 0 ≤ r) :
    ccSpherePackingExp (bsc p hp0.le (by linarith)) ProbDist.uniform r =
      bscSpherePackingClosed p r := by
  let W := bsc p hp0.le (by linarith)
  have hWpos : ∀ x y, 0 < W.trans x y := fun x y => by dsimp [W, bsc]; split_ifs <;> linarith
  have hP_eq_JW : W.joint ProbDist.uniform = dsbs p hp0 hp1 := by
    apply probDist_eq_of_pmf_eq''; rintro ⟨x, y⟩; dsimp [DMC.joint, ProbDist.uniform, W, bsc, dsbs]
    cases x <;> cases y <;> simp <;> ring
  have hbdd : BddBelow {v : ℝ | ∃ V : DMC Bool Bool, V.mutualInfo ProbDist.uniform ≤ r ∧
      v = condKLDivergence V W ProbDist.uniform} :=
    ⟨0, by rintro _ ⟨V, _, rfl⟩
           exact Finset.sum_nonneg fun x _ => mul_nonneg (ProbDist.uniform.nonneg x)
             (klDivergence_nonneg _ _ (fun y hy => absurd hy (hWpos x y).ne'))⟩
  have hne : {v : ℝ | ∃ V : DMC Bool Bool, V.mutualInfo ProbDist.uniform ≤ r ∧
      v = condKLDivergence V W ProbDist.uniform}.Nonempty :=
    ⟨condKLDivergence uniformDMC W ProbDist.uniform, uniformDMC, by rw [uniformDMC_mutualInfo]; exact hr0, rfl⟩
  have hbe_sym : ∀ x : ℝ, binaryEntropy (1 - x) = binaryEntropy x := fun x => by
    unfold binaryEntropy; rw [sub_sub_cancel]; ring
  -- Helper: `klDivergence (symBoolDist a) (dsbs p)` in terms of `1 - a`
  have hkl_sym : ∀ {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1),
      klDivergence (symBoolDist a ha0 ha1) (dsbs p hp0 hp1) =
        (if 1 - a ≤ 0 then 0 else (1 - a) * log2 ((1 - a) / p)) +
        (if a ≤ 0 then 0 else a * log2 (a / (1 - p))) := fun {a} ha0 ha1 => by
    unfold klDivergence symBoolDist dsbs
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    have h1 : (if a / 2 ≤ 0 then 0 else a / 2 * log2 (a / 2 / ((1 - p) / 2))) +
        (if a / 2 ≤ 0 then 0 else a / 2 * log2 (a / 2 / ((1 - p) / 2))) =
        if a ≤ 0 then 0 else a * log2 (a / (1 - p)) := by
      by_cases ha : a ≤ 0
      · rw [if_pos (by linarith), if_pos ha, add_zero]
      · rw [if_neg (by linarith), if_neg ha, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    have h2 : (if (1 - a) / 2 ≤ 0 then 0 else (1 - a) / 2 * log2 ((1 - a) / 2 / (p / 2))) +
        (if (1 - a) / 2 ≤ 0 then 0 else (1 - a) / 2 * log2 ((1 - a) / 2 / (p / 2))) =
        if 1 - a ≤ 0 then 0 else (1 - a) * log2 ((1 - a) / p) := by
      by_cases hb : 1 - a ≤ 0
      · rw [if_pos (by linarith), if_pos hb, add_zero]
      · rw [if_neg (by linarith), if_neg hb, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    linarith
  -- Helper: mutual information of `bsc q` at uniform input is `1 - binaryEntropy q`
  have hmi_bsc : ∀ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
      (bsc q hq0 hq1).mutualInfo ProbDist.uniform = 1 - binaryEntropy q := fun {q} hq0 hq1 => by
    have hJ : (bsc q hq0 hq1).joint ProbDist.uniform = symBoolDist (1 - q) (by linarith) (by linarith) := by
      apply probDist_eq_of_pmf_eq''; rintro ⟨x, y⟩; dsimp [DMC.joint, ProbDist.uniform, bsc, symBoolDist]
      cases x <;> cases y <;> simp <;> ring
    unfold DMC.mutualInfo mutualInfo
    rw [hJ, symBoolDist_fst, symBoolDist_snd, shannonEntropy_uniform_bool, shannonEntropy_symBoolDist, hbe_sym]
    ring
  unfold bscSpherePackingClosed
  by_cases hcap : r ≤ 1 - binaryEntropy p
  · rw [if_pos hcap]
    set q := invBinaryEntropy (1 - r)
    have hbe_p_pos : 0 < binaryEntropy p := by
      have h1 : binaryEntropy 0 = 0 := by unfold binaryEntropy negPLogP; simp [log2]
      have h2 : invBinaryEntropy 0 = 0 :=
        (congrArg invBinaryEntropy h1.symm).trans (invBinaryEntropy_binaryEntropy le_rfl (by norm_num))
      have h3 : invBinaryEntropy (binaryEntropy p) = p := invBinaryEntropy_binaryEntropy hp0.le hp1.le
      by_contra hle; push Not at hle
      have hnn : 0 ≤ binaryEntropy p := by
        unfold binaryEntropy negPLogP
        have h1' : log2 p ≤ 0 := by unfold log2; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp0.le (by linarith)) (Real.log_pos one_lt_two).le
        have h2' : log2 (1 - p) ≤ 0 := by unfold log2; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by linarith) (by linarith)) (Real.log_pos one_lt_two).le
        rw [if_neg (not_le.mpr hp0), if_neg (not_le.mpr (by linarith : 0 < 1 - p))]; nlinarith
      have heq0 : binaryEntropy p = 0 := le_antisymm hle hnn
      rw [heq0, h2] at h3; linarith
    have h1r_mem : 1 - r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hq_mem : 0 ≤ q ∧ q ≤ 1 / 2 := invBinaryEntropy_mem_Icc h1r_mem.1 h1r_mem.2
    have hbe_q : binaryEntropy q = 1 - r := binaryEntropy_invBinaryEntropy h1r_mem.1 h1r_mem.2
    have hp_le_q : p ≤ q := by
      have hp_eq : p = invBinaryEntropy (binaryEntropy p) := (invBinaryEntropy_binaryEntropy hp0.le hp1.le).symm
      rw [hp_eq]
      exact invBinaryEntropy_mono ⟨hbe_p_pos.le, by linarith⟩ h1r_mem (by linarith)
    have hq0 : 0 < q := lt_of_lt_of_le hp0 hp_le_q
    have h1q0 : 0 < 1 - q := by linarith
    refine le_antisymm ?_ ?_
    · -- Upper bound: witness `V = bsc q`
      let Vq := bsc q hq_mem.1 (by linarith)
      have hVq_mi : Vq.mutualInfo ProbDist.uniform ≤ r := by
        rw [hmi_bsc, hbe_q]; linarith
      have hVq_kl : condKLDivergence Vq W ProbDist.uniform = binaryKL q p := by
        rw [condKLDivergence_eq_klDivergence_st, hP_eq_JW]
        have hJ : Vq.joint ProbDist.uniform = symBoolDist (1 - q) (by linarith) (by linarith) := by
          apply probDist_eq_of_pmf_eq''; rintro ⟨x, y⟩; dsimp [DMC.joint, ProbDist.uniform, Vq, bsc, symBoolDist]
          cases x <;> cases y <;> simp <;> ring
        rw [hJ, hkl_sym, sub_sub_cancel, if_neg (not_le.mpr hq0), if_neg (not_le.mpr h1q0)]; rfl
      exact (csInf_le hbdd ⟨Vq, hVq_mi, rfl⟩).trans_eq hVq_kl
    · -- Lower bound: symmetrize any feasible `V`
      refine le_csInf hne ?_
      rintro _ ⟨V, hV_mi, rfl⟩
      let Vflip : DMC Bool Bool :=
        { trans := fun x y => V.trans (!x) (!y)
          nonneg := fun x y => V.nonneg (!x) (!y)
          sum_one := fun x => by
            have := V.sum_one (!x)
            simp only [Fintype.sum_bool, Bool.not_false, Bool.not_true] at this ⊢; linarith }
      have hVflip_mi : Vflip.mutualInfo ProbDist.uniform = V.mutualInfo ProbDist.uniform := by
        let eNot : Bool ≃ Bool := ⟨fun b => !b, fun b => !b, Bool.not_not, Bool.not_not⟩
        unfold DMC.mutualInfo mutualInfo
        have hfst : ∀ U : DMC Bool Bool, (U.joint ProbDist.uniform).fst = ProbDist.uniform := fun U => by
          apply probDist_eq_of_pmf_eq''; intro x
          change ∑ y : Bool, (1 / 2 : ℝ) * U.trans x y = 1 / 2
          rw [← Finset.mul_sum, U.sum_one x, mul_one]
        have hHsnd : shannonEntropy (Vflip.joint ProbDist.uniform).snd = shannonEntropy (V.joint ProbDist.uniform).snd := by
          unfold shannonEntropy
          refine Fintype.sum_equiv eNot _ _ fun y => ?_
          congr 1
          change ∑ x : Bool, (1 / 2 : ℝ) * V.trans (!x) (!y) = ∑ x : Bool, (1 / 2 : ℝ) * V.trans x (!y)
          simp only [Fintype.sum_bool, Bool.not_false, Bool.not_true]; ring
        have hHjoint : shannonEntropy (Vflip.joint ProbDist.uniform) = shannonEntropy (V.joint ProbDist.uniform) := by
          unfold shannonEntropy
          refine Fintype.sum_equiv (Equiv.prodCongr eNot eNot) _ _ fun ⟨x, y⟩ => ?_
          rfl
        rw [hfst Vflip, hfst V, hHsnd, hHjoint]
      let Vsym := mixDMC V Vflip (1 / 2) (by norm_num) (by norm_num)
      have hVsym_mi : Vsym.mutualInfo ProbDist.uniform ≤ r := by
        have hconv := dmc_mutualInfo_convex ProbDist.uniform V Vflip (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        rw [hVflip_mi] at hconv; linarith
      set Q := V.joint ProbDist.uniform
      set a := Q.pmf (false, false) + Q.pmf (true, true)
      have ha0 : 0 ≤ a := add_nonneg (Q.nonneg _) (Q.nonneg _)
      have ha1 : a ≤ 1 := by
        have hsum := Q.sum_one; rw [Fintype.sum_prod_type] at hsum; simp only [Fintype.sum_bool] at hsum
        linarith [Q.nonneg (false, true), Q.nonneg (true, false)]
      have hVsym_eq : Vsym = bsc (1 - a) (by linarith) (by linarith) := by
        apply dmc_eq_of_trans_eq; intro x y
        have hsum_f := V.sum_one false; have hsum_t := V.sum_one true
        simp only [Fintype.sum_bool] at hsum_f hsum_t
        cases x <;> cases y <;>
          simp only [Vsym, mixDMC, Vflip, bsc, a, Q, DMC.joint, ProbDist.uniform,
            Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
            Fintype.card_bool, Nat.cast_ofNat] <;> linarith
      rw [hVsym_eq, hmi_bsc] at hVsym_mi
      have hbe_ge : 1 - r ≤ binaryEntropy (1 - a) := by linarith
      have hq_le_min : q ≤ min (1 - a) a := by
        have h1 := invBinaryEntropy_mono h1r_mem ⟨by
          unfold binaryEntropy negPLogP
          have hnn : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ negPLogP u := fun u hu0 hu1 => by
            unfold negPLogP; by_cases h0 : u ≤ 0
            · rw [if_pos h0]
            · rw [if_neg h0]; have hu_pos : 0 < u := lt_of_not_ge h0
              have : log2 u ≤ 0 := by unfold log2; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hu_pos.le hu1) (Real.log_pos one_lt_two).le
              nlinarith
          exact add_nonneg (hnn (1 - a) (by linarith) (by linarith)) (hnn (1 - (1 - a)) (by linarith) (by linarith)),
          by
            have hH := shannonEntropy_symBoolDist ha0 ha1
            have hle2 : shannonEntropy (symBoolDist a ha0 ha1) ≤ log2 (Fintype.card (Bool × Bool) : ℝ) :=
              shannonEntropy_le_log2_card _
            have h4 : log2 (Fintype.card (Bool × Bool) : ℝ) = 2 := by
              have : (Fintype.card (Bool × Bool) : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
              rw [this, log2_two_rpow]
            rw [hbe_sym]; linarith⟩ hbe_ge
        rw [invBinaryEntropy_binaryEntropy_ge_half (by linarith) (by linarith), sub_sub_cancel] at h1
        exact h1
      have hq_le_1a : q ≤ 1 - a := le_trans hq_le_min (min_le_left _ _)
      obtain ⟨_, hpyth2⟩ := kl_symBoolDist_pythagorean hp0 hp1 Q
      have hkl_qq_nn : 0 ≤ klDivergence Q (symBoolDist a ha0 ha1) :=
        klDivergence_nonneg Q (symBoolDist a ha0 ha1) (fun xy hqt => by
          rcases xy with ⟨x, y⟩; cases x <;> cases y <;> dsimp [symBoolDist, a] at hqt
          · linarith [Q.nonneg (false, false), Q.nonneg (true, true)]
          · have hsum := Q.sum_one; rw [Fintype.sum_prod_type] at hsum; simp only [Fintype.sum_bool] at hsum
            linarith [Q.nonneg (false, true), Q.nonneg (true, false)]
          · have hsum := Q.sum_one; rw [Fintype.sum_prod_type] at hsum; simp only [Fintype.sum_bool] at hsum
            linarith [Q.nonneg (false, true), Q.nonneg (true, false)]
          · linarith [Q.nonneg (false, false), Q.nonneg (true, true)])
      rw [condKLDivergence_eq_klDivergence_st, hP_eq_JW]
      have hkl_ge : binaryKL q p ≤ klDivergence (symBoolDist a ha0 ha1) (dsbs p hp0 hp1) := by
        rw [hkl_sym ha0 ha1]
        have hmono := binaryKL_mono_right hp0 (by linarith) hp_le_q (by linarith) hq_le_1a (by linarith)
        rwa [sub_sub_cancel] at hmono
      linarith
  · rw [if_neg hcap]
    push Not at hcap
    refine le_antisymm ?_ (Real.sInf_nonneg (by
      rintro _ ⟨V, _, rfl⟩
      exact Finset.sum_nonneg fun x _ => mul_nonneg (ProbDist.uniform.nonneg x)
        (klDivergence_nonneg _ _ (fun y hy => absurd hy (hWpos x y).ne'))))
    have hW_mi : W.mutualInfo ProbDist.uniform ≤ r := by rw [hmi_bsc]; linarith
    have hW_kl : condKLDivergence W W ProbDist.uniform = 0 := by
      rw [condKLDivergence_eq_klDivergence_st, klDivergence_self_st]
    exact (csInf_le hbdd ⟨W, hW_mi, rfl⟩).trans_eq hW_kl

/-- **Theorem 6(c), Part 1 (Closed Form):**
    `E_sp(DSBS_p; R₁, R₂) = bscSpherePackingClosed p (2 - R₁ - R₂)` (which equals
    `D₂(h₂⁻¹(R₁ + R₂ - 1) ‖ p)` for `2 - R₁ - R₂ ≤ 1 - h₂(p)` and `0` otherwise). -/
theorem thm6c_dsbs_esp_closed {p R₁ R₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hR₁0 : 0 ≤ R₁) (hR₁1 : R₁ < 1) (hR₂0 : 0 ≤ R₂) (hR₂1 : R₂ < 1) :
    swSpherePackingExp (dsbs p hp0 hp1) R₁ R₂ = bscSpherePackingClosed p (2 - R₁ - R₂) := by
  rw [thm6c_dsbs_esp hp0 hp1 hR₁0 hR₁1 hR₂0 hR₂1, ccSpherePackingExp_bsc_eq hp0 hp1 (by linarith)]

/-- **Theorem 6(c), Part 2 (Closed-Form `DSBS(p)` MRRW1 Straight-Line Transfer):**
    Conditional on `MRRW1Bound p hp0 hp1`, for `0 < p < 1/2`, `0 ≤ R₁, R₂ < 1`,
    `r := 1 - min R₁ R₂`, and `0 ≤ r₁ ≤ r ≤ r₂ ≤ 1 - h₂(p)` with `r₁ < r₂`:
    `E_SW(DSBS_p; R₁, R₂) ≤ ((r₂ - r) / (r₂ - r₁)) * δ_MRRW1(r₁) * B(p) +
      ((r - r₁) / (r₂ - r₁)) * D₂(h₂⁻¹(1 - r₂) ‖ p)`. -/
theorem thm6c_dsbs_mrrw1_transfer_closed {p R₁ R₂ r₁ r₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hMRRW : MRRW1Bound p hp0 hp1)
    (hR₁0 : 0 ≤ R₁) (hR₁1 : R₁ < 1) (hR₂0 : 0 ≤ R₂) (hR₂1 : R₂ < 1)
    (hr₁0 : 0 ≤ r₁) (hr₁_le : r₁ ≤ 1 - min R₁ R₂) (hr₂_ge : 1 - min R₁ R₂ ≤ r₂)
    (hr₂_cap : r₂ ≤ 1 - binaryEntropy p) (hr₁_lt_r₂ : r₁ < r₂) :
    let r := 1 - min R₁ R₂
    slepianWolfErrorExponent (dsbs p hp0 hp1) R₁ R₂ ≤
      (r₂ - r) / (r₂ - r₁) * (deltaMRRW1 r₁ * bscBhattDist p) +
      (r - r₁) / (r₂ - r₁) * binaryKL (invBinaryEntropy (1 - r₂)) p := by
  have h := thm6c_dsbs_mrrw1_transfer hp0 hp1 hMRRW hR₁0 hR₁1 hR₂0 hR₂1 hr₁0 hr₁_le hr₂_ge hr₁_lt_r₂
  dsimp only at h ⊢
  rw [ccSpherePackingExp_bsc_eq hp0 hp1 (by linarith), bscSpherePackingClosed, if_pos hr₂_cap] at h
  exact h

end InfoTheory.PaperProofs.SlepianWolfHighRateCorner
