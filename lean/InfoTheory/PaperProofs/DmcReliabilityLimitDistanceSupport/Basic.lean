import InfoTheory.Known.Certificates.DmcReliabilityLimitExistence

/-!
# Basic objects for the DMC reliability-limit / distance paper

* `Mn n R = ⌈2^{nR}⌉`, `en W R n = -(1/n) log₂ P_e*(W, n, Mn n R)`;
* maximum-likelihood error `mlError` of a codebook and `dmcMinError = min_C mlError C`;
* `reliabilityFunction = liminf en`, `upperReliabilityFunction = limsup en` for positive `W`.
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.DmcReliabilityLimitDistance

open InfoTheory InfoTheory.Problems.DmcReliabilityLimitExistence

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Message count `M_n(R) = ⌈2^{nR}⌉`. -/
noncomputable def Mn (n : ℕ) (R : ℝ) : ℕ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))

/-- Finite-blocklength exponent `e_n(W, R) = -(1/n) log₂ P_e*(W, n, M_n(R))`. -/
noncomputable def en [DecidableEq β] (W : DMC α β) (R : ℝ) (n : ℕ) : ℝ :=
  -Real.logb 2 (dmcMinError W n (Mn n R)) / n

/-- Output law `P_u(y) = W^{⊗ n}(y | u)`. -/
noncomputable abbrev law (W : DMC α β) {n : ℕ} (u : Fin n → α) (y : Fin n → β) : ℝ :=
  (W.power n).trans u y

/-- Maximum-likelihood error of a codebook `C : Fin M → Fin n → α` (`M ≥ 1`):
`1 - (1/M) ∑_y max_i P_{C i}(y)`. -/
noncomputable def mlError (W : DMC α β) {n M : ℕ} [NeZero M] (C : Fin M → Fin n → α) : ℝ :=
  1 - (1 / (M : ℝ)) * ∑ y : Fin n → β, Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin M => law W (C i) y)

lemma Mn_pos {n : ℕ} {R : ℝ} : 0 < Mn n R := by
  unfold Mn
  exact Nat.ceil_pos.mpr (by positivity)

lemma two_le_Mn {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (hR : 0 < R) : 2 ≤ Mn n R := by
  unfold Mn
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (1 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) :=
    Real.one_lt_rpow (by norm_num) (mul_pos hn_r hR)
  by_contra hlt
  push Not at hlt
  have hle1 : (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ 1 := by
    exact_mod_cast Nat.le_of_lt_succ hlt
  linarith [Nat.le_ceil ((2 : ℝ) ^ ((n : ℝ) * R))]

/-- `M_n(R) < 2^{nR} + 1`. -/
lemma Mn_lt {n : ℕ} {R : ℝ} : (Mn n R : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) + 1 :=
  Nat.ceil_lt_add_one (by positivity)

lemma le_Mn {n : ℕ} {R : ℝ} : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (Mn n R : ℝ) := Nat.le_ceil _

lemma law_nonneg (W : DMC α β) {n : ℕ} (u : Fin n → α) (y : Fin n → β) : 0 ≤ law W u y :=
  (W.power n).nonneg u y

lemma law_sum (W : DMC α β) {n : ℕ} (u : Fin n → α) : ∑ y, law W u y = 1 :=
  (W.power n).sum_one u

lemma law_pos (W : DMC α β) (hW : W.IsPositive) {n : ℕ} (u : Fin n → α) (y : Fin n → β) :
    0 < law W u y := by
  show 0 < ∏ i : Fin n, W.trans (u i) (y i)
  exact Finset.prod_pos fun i _ => hW _ _

/-- The average error of any code equals `1 - (1/M) ∑_y P_{enc(dec y)}(y)`. -/
lemma dmcAvgError_eq [DecidableEq β] (W : DMC α β) (n M : ℕ) [NeZero M]
    (enc : Fin M → Fin n → α) (dec : (Fin n → β) → Fin M) :
    dmcAvgError W n M enc dec = 1 - (1 / (M : ℝ)) * ∑ y, law W (enc (dec y)) y := by
  have hM : M ≠ 0 := NeZero.ne M
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  unfold dmcAvgError
  rw [if_neg hM, Finset.sum_comm]
  have hinner : ∀ y : Fin n → β, (∑ m : Fin M, if dec y ≠ m then (W.power n).trans (enc m) y
      else 0) = (∑ m : Fin M, law W (enc m) y) - law W (enc (dec y)) y := by
    intro y
    have h : ∀ m : Fin M, (if dec y ≠ m then (W.power n).trans (enc m) y else 0) =
        (W.power n).trans (enc m) y - (if dec y = m then (W.power n).trans (enc m) y else 0) := by
      intro m; by_cases h : dec y = m <;> simp [h]
    rw [Finset.sum_congr rfl fun m _ => h m, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp_rw [law_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

lemma mlError_le_dmcAvgError [DecidableEq β] (W : DMC α β) (n M : ℕ) [NeZero M]
    (enc : Fin M → Fin n → α) (dec : (Fin n → β) → Fin M) :
    mlError W enc ≤ dmcAvgError W n M enc dec := by
  rw [dmcAvgError_eq, mlError]
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  gcongr with y _
  exact Finset.le_sup' (fun i : Fin M => law W (enc i) y) (Finset.mem_univ (dec y))

/-- The maximum-likelihood decoder attains `mlError`. -/
lemma exists_dec_eq_mlError [DecidableEq β] (W : DMC α β) (n M : ℕ) [NeZero M]
    (enc : Fin M → Fin n → α) :
    ∃ dec : (Fin n → β) → Fin M, dmcAvgError W n M enc dec = mlError W enc := by
  have hex : ∀ y : Fin n → β, ∃ i : Fin M, law W (enc i) y =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M => law W (enc i) y) := by
    intro y
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin M => law W (enc i) y)
    exact ⟨i, hi.symm⟩
  choose dec hdec using hex
  refine ⟨dec, ?_⟩
  rw [dmcAvgError_eq, mlError]
  simp_rw [hdec]

/-- `P_e*(W, n, M) = min_C P_e^{ML}(C)`. -/
lemma dmcMinError_eq_inf [DecidableEq β] [Nonempty α] (W : DMC α β) (n M : ℕ) [NeZero M] :
    dmcMinError W n M = Finset.univ.inf' Finset.univ_nonempty
      (fun C : Fin M → Fin n → α => mlError W C) := by
  unfold dmcMinError
  apply le_antisymm
  · obtain ⟨C, -, hC⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun C : Fin M → Fin n → α => mlError W C)
    rw [hC]
    obtain ⟨dec, hdec⟩ := exists_dec_eq_mlError W n M C
    refine csInf_le ⟨Finset.univ.inf' Finset.univ_nonempty
      (fun C : Fin M → Fin n → α => mlError W C), ?_⟩ ⟨C, dec, hdec.symm⟩
    rintro _ ⟨enc, dec', rfl⟩
    exact (Finset.inf'_le _ (Finset.mem_univ enc)).trans (mlError_le_dmcAvgError W n M enc dec')
  · have hne : ({ e : ℝ | ∃ (enc : Fin M → Fin n → α) (dec : (Fin n → β) → Fin M),
        e = dmcAvgError W n M enc dec }).Nonempty := by
      obtain ⟨dec, hdec⟩ := exists_dec_eq_mlError W n M (fun _ _ => Classical.arbitrary α)
      exact ⟨_, fun _ _ => Classical.arbitrary α, dec, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨enc, dec, rfl⟩
    exact (Finset.inf'_le _ (Finset.mem_univ enc)).trans (mlError_le_dmcAvgError W n M enc dec)

lemma dmcMinError_le_mlError [DecidableEq β] [Nonempty α] (W : DMC α β) (n M : ℕ) [NeZero M]
    (C : Fin M → Fin n → α) : dmcMinError W n M ≤ mlError W C := by
  rw [dmcMinError_eq_inf]; exact Finset.inf'_le _ (Finset.mem_univ C)

lemma exists_mlError_eq [DecidableEq β] [Nonempty α] (W : DMC α β) (n M : ℕ) [NeZero M] :
    ∃ C : Fin M → Fin n → α, mlError W C = dmcMinError W n M := by
  obtain ⟨C, -, hC⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun C : Fin M → Fin n → α => mlError W C)
  exact ⟨C, by rw [dmcMinError_eq_inf, hC]⟩

/-- Minimum positive transition probability. -/
lemma exists_pos_lower [Nonempty α] [Nonempty β] (W : DMC α β) (hW : W.IsPositive) :
    ∃ c > 0, c ≤ 1 ∧ ∀ x y, c ≤ W.trans x y := by
  obtain ⟨xy, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (α × β))
    (fun xy => W.trans xy.1 xy.2) Finset.univ_nonempty
  refine ⟨_, hW xy.1 xy.2, ?_, fun x y => hmin (x, y) (Finset.mem_univ _)⟩
  calc W.trans xy.1 xy.2 ≤ ∑ y, W.trans xy.1 y :=
        Finset.single_le_sum (fun y _ => W.nonneg _ y) (Finset.mem_univ _)
    _ = 1 := W.sum_one _

lemma dmcMinError_le_one' [DecidableEq β] [Nonempty α] (W : DMC α β) (n M : ℕ) [NeZero M] :
    dmcMinError W n M ≤ 1 := by
  obtain ⟨C, hC⟩ := exists_mlError_eq W n M
  rw [← hC, mlError]
  have : 0 ≤ (1 / (M : ℝ)) * ∑ y : Fin n → β, Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin M => law W (C i) y) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => ?_)
    exact (law_nonneg W (C 0) y).trans
      (Finset.le_sup' (fun i : Fin M => law W (C i) y) (Finset.mem_univ (0 : Fin M)))
  linarith

lemma dmcMinError_pos [DecidableEq β] [Nonempty α] [Nonempty β] (W : DMC α β)
    (hW : W.IsPositive) {n M : ℕ} (hM : 2 ≤ M) : 0 < dmcMinError W n M := by
  obtain ⟨c, hc, -, hcle⟩ := exists_pos_lower W hW
  exact lt_of_lt_of_le (by positivity)
    (InfoTheory.Known.Certificates.DmcReliabilityLimitExistence.dmcMinError_ge_half_pow W hc
      hcle hM)

/-- Uniform bounds on `e_n`: `0 ≤ e_n ≤ -log₂ c + 1` for `n ≥ 1`. -/
lemma en_bounds [DecidableEq β] [Nonempty α] [Nonempty β] (W : DMC α β) (hW : W.IsPositive)
    {R : ℝ} (hR : 0 < R) :
    ∃ K, ∀ n, 1 ≤ n → 0 ≤ en W R n ∧ en W R n ≤ K := by
  obtain ⟨c, hc, hc1, hcle⟩ := exists_pos_lower W hW
  refine ⟨-Real.logb 2 c + 1, fun n hn => ?_⟩
  have hM := two_le_Mn hn hR
  haveI : NeZero (Mn n R) := ⟨by omega⟩
  have hpos := dmcMinError_pos W hW (n := n) hM
  have hle1 := dmcMinError_le_one' W n (Mn n R)
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlow := InfoTheory.Known.Certificates.DmcReliabilityLimitExistence.dmcMinError_ge_half_pow
    W hc hcle (n := n) hM
  unfold en
  constructor
  · apply div_nonneg _ hn_r.le
    have := Real.logb_nonpos (b := 2) (by norm_num) hpos.le hle1
    linarith
  · rw [div_le_iff₀ hn_r]
    have h1 : Real.logb 2 ((1 / 2 : ℝ) * c ^ n) ≤ Real.logb 2 (dmcMinError W n (Mn n R)) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) hlow
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow] at h1
    have hhalf : Real.logb 2 (1 / 2 : ℝ) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    rw [hhalf] at h1
    have hlc : Real.logb 2 c ≤ 0 := Real.logb_nonpos (by norm_num) hc.le hc1
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

/-- For `n ≥ 1` and `P > 0`, `P ≤ 2^{-n(E-ε)} ↔ E - ε ≤ -log₂ P / n`. -/
lemma le_rpow_iff_le_exponent {P E : ℝ} {n : ℕ} (hn : 1 ≤ n) (hP : 0 < P) :
    P ≤ (2 : ℝ) ^ (-(n : ℝ) * E) ↔ E ≤ -Real.logb 2 P / n := by
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hn_r, ← Real.logb_le_logb one_lt_two hP (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num)]
  constructor <;> intro h <;> linarith

lemma isBounded_en [DecidableEq β] [Nonempty α] [Nonempty β] (W : DMC α β) (hW : W.IsPositive)
    {R : ℝ} (hR : 0 < R) :
    IsBoundedUnder (· ≤ ·) atTop (en W R) ∧ IsBoundedUnder (· ≥ ·) atTop (en W R) := by
  obtain ⟨K, hK⟩ := en_bounds W hW hR
  refine ⟨⟨K, ?_⟩, ⟨0, ?_⟩⟩
  · simp only [eventually_map, eventually_atTop]
    exact ⟨1, fun n hn => (hK n hn).2⟩
  · simp only [eventually_map, eventually_atTop]
    exact ⟨1, fun n hn => (hK n hn).1⟩

/-- Core's `reliabilityFunction` is `liminf_n e_n(W, R)`. -/
theorem reliabilityFunction_eq_liminf [DecidableEq β] [Nonempty α] [Nonempty β] (W : DMC α β)
    (hW : W.IsPositive) {R : ℝ} (hR : 0 < R) :
    reliabilityFunction W R = liminf (en W R) atTop := by
  obtain ⟨hb1, hb2⟩ := isBounded_en W hW hR
  unfold reliabilityFunction
  apply IsGreatest.csSup_eq
  have key : ∀ (E ε : ℝ) (n : ℕ), 1 ≤ n →
      (dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) ↔
        E - ε ≤ en W R n) := by
    intro E ε n hn
    haveI : NeZero (Mn n R) := ⟨(Mn_pos).ne'⟩
    exact le_rpow_iff_le_exponent hn (dmcMinError_pos W hW (two_le_Mn hn hR))
  constructor
  · intro ε hε
    have h := eventually_lt_of_lt_liminf (f := atTop) (u := en W R)
      (show liminf (en W R) atTop - ε < liminf (en W R) atTop by linarith) hb2
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    exact ⟨max N 1, fun n hn => (key _ _ n (le_of_max_le_right hn)).mpr
      (hN n (le_of_max_le_left hn)).le⟩
  · intro E hE
    by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := hE ((E - liminf (en W R) atTop) / 2) (by linarith)
    have hfreq := frequently_lt_of_liminf_lt (f := atTop) (u := en W R)
      hb1.isCoboundedUnder_flip
      (show liminf (en W R) atTop < (E + liminf (en W R) atTop) / 2 by linarith)
    obtain ⟨n, hn, hlt'⟩ := (frequently_atTop.mp hfreq) (max N 1)
    have := (key _ _ n (le_of_max_le_right hn)).mp (hN n (le_of_max_le_left hn))
    linarith

/-- The problem's `upperReliabilityFunction` is `limsup_n e_n(W, R)`. -/
theorem upperReliabilityFunction_eq_limsup [DecidableEq β] [Nonempty α] [Nonempty β]
    (W : DMC α β) (hW : W.IsPositive) {R : ℝ} (hR : 0 < R) :
    upperReliabilityFunction W R = limsup (en W R) atTop := by
  obtain ⟨hb1, hb2⟩ := isBounded_en W hW hR
  unfold upperReliabilityFunction
  apply IsGreatest.csSup_eq
  have key : ∀ (E ε : ℝ) (n : ℕ), 1 ≤ n →
      (dmcMinError W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))) ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε)) ↔
        E - ε ≤ en W R n) := by
    intro E ε n hn
    haveI : NeZero (Mn n R) := ⟨(Mn_pos).ne'⟩
    exact le_rpow_iff_le_exponent hn (dmcMinError_pos W hW (two_le_Mn hn hR))
  constructor
  · intro ε hε N
    have hfreq := frequently_lt_of_lt_limsup (f := atTop) (u := en W R)
      hb2.isCoboundedUnder_flip
      (show limsup (en W R) atTop - ε < limsup (en W R) atTop by linarith)
    obtain ⟨n, hn, hlt'⟩ := (frequently_atTop.mp hfreq) (max N 1)
    exact ⟨n, le_of_max_le_left hn, (key _ _ n (le_of_max_le_right hn)).mpr hlt'.le⟩
  · intro E hE
    by_contra hlt
    push Not at hlt
    have hev := eventually_lt_of_limsup_lt (f := atTop) (u := en W R)
      (show limsup (en W R) atTop < (E + limsup (en W R) atTop) / 2 by linarith) hb1
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    obtain ⟨n, hn, hle⟩ := hE ((E - limsup (en W R) atTop) / 2) (by linarith) (max N 1)
    have := (key _ _ n (le_trans (le_max_right _ _) hn)).mp hle
    have := hN n (le_trans (le_max_left _ _) hn)
    linarith

end InfoTheory.PaperProofs.DmcReliabilityLimitDistance
