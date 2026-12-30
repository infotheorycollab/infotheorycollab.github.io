import InfoTheory.PaperProofs.CompoundBscZReliabilitySupport.ListConverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Appendix C (Lemma 2): Krawtchouk Distance Polynomial at the Threshold Rate `r`

Formalizes Appendix C / Lemma 2 of `main.tex`:
- Walsh characters `χ_S`, Krawtchouk polynomials `K_j(i)`, degree-shift three-term recurrence
- Sine-weighted band polynomial `G` and nonnegative Walsh coefficients of `P(i) = (nv - i) G(i)^2`
- Elementary binomial entropy bounds `e^{n h(k/n)} / (n+1) ≤ n.choose k ≤ e^{n h(k/n)}`
- Finite `(n+1)`-point DFT Cauchy bound on the circle of radius `l = √(τ(v)/(1-τ(v)))`
- Asymptotic threshold bound: `F_plus (rRate b) (zParam b) ≤ aParam b - rRate b` for `49/81 ≤ b < 1`
-/

noncomputable section

namespace InfoTheory.PaperProofs.CompoundBscZReliability

open Real Finset Filter Topology

private lemma fin2_cases_k (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-! ### Elementary Binomial Entropy Bounds (No Stirling Needed) -/

/-- Upper bound: `(Nat.choose n k : ℝ) ≤ Real.exp ((n : ℝ) * h ((k : ℝ) / (n : ℝ)))` for `1 ≤ n`, `k ≤ n`. -/
lemma choose_le_exp_entropy {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (Nat.choose n k : ℝ) ≤ Real.exp ((n : ℝ) * h ((k : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · simp [h]
  rcases eq_or_lt_of_le hk with rfl | hkn
  · rw [div_self hn_pos.ne', Nat.choose_self]; simp [h]
  set p := (k : ℝ) / (n : ℝ)
  have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr hk0) hn_pos
  have hp1 : p < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn)
  have h1mp : 0 < 1 - p := by linarith
  have hterm : (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤ 1 := by
    have hbinom : ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) = 1 := by
      have h1 := add_pow p (1 - p) n
      rw [add_sub_cancel, one_pow] at h1
      conv_rhs => rw [h1]
      refine Finset.sum_congr rfl fun j _ => by ring
    calc (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)
        ≤ ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) :=
          Finset.single_le_sum
            (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _)) (pow_nonneg h1mp.le _))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      _ = 1 := hbinom
  have hprod_eq : p ^ k * (1 - p) ^ (n - k) = Real.exp (-((n : ℝ) * h p)) := by
    rw [h_eq]
    have h1 : p ^ k = Real.exp ((k : ℝ) * Real.log p) := by
      rw [Real.exp_nat_mul, Real.exp_log hp0]
    have h2 : (1 - p) ^ (n - k) = Real.exp (((n - k : ℕ) : ℝ) * Real.log (1 - p)) := by
      rw [Real.exp_nat_mul, Real.exp_log h1mp]
    rw [h1, h2, ← Real.exp_add, Nat.cast_sub hk]
    congr 1
    dsimp only [p]
    field_simp [hn_pos.ne']; ring
  rw [mul_assoc, hprod_eq] at hterm
  have hmul := mul_le_mul_of_nonneg_right hterm (Real.exp_pos ((n : ℝ) * h p)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

/-- Lower bound: `Real.exp ((n : ℝ) * h ((k : ℝ) / (n : ℝ))) / ((n : ℝ) + 1) ≤ (Nat.choose n k : ℝ)`. -/
lemma exp_entropy_div_le_choose {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    Real.exp ((n : ℝ) * h ((k : ℝ) / (n : ℝ))) / ((n : ℝ) + 1) ≤ (Nat.choose n k : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · simp [h]; exact inv_le_one_of_one_le₀ (by linarith)
  rcases eq_or_lt_of_le hk with hk_eq | hkn
  · subst hk_eq; rw [div_self hn_pos.ne', Nat.choose_self]; simp [h]
    exact inv_le_one_of_one_le₀ (by linarith)
  set p := (k : ℝ) / (n : ℝ)
  have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr hk0) hn_pos
  have hp1 : p < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn)
  have h1mp : 0 < 1 - p := by linarith
  let term : ℕ → ℝ := fun j => (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j)
  -- Show term j ≤ term k for all j ≤ n by comparing adjacent terms!
  have hch_adj : ∀ j : ℕ, j < n → (j + 1 : ℝ) * (Nat.choose n (j + 1) : ℝ) = ((n - j : ℕ) : ℝ) * (Nat.choose n j : ℝ) := by
    intro j hj
    have hnat : (j + 1) * Nat.choose n (j + 1) = (n - j) * Nat.choose n j := by
      have h1 := Nat.choose_succ_right_eq n j
      linarith
    exact_mod_cast hnat
  have hstep_inc : ∀ j : ℕ, j < k → term j ≤ term (j + 1) := by
    intro j hjk
    have hjn : j < n := lt_of_lt_of_le hjk hk
    dsimp only [term]
    have h1 : n - j = (n - (j + 1)) + 1 := by omega
    rw [h1, pow_succ (1 - p), pow_succ p]
    have hch := hch_adj j hjn
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hch' : (Nat.choose n (j + 1) : ℝ) = ((n - j : ℕ) : ℝ) / ((j : ℝ) + 1) * (Nat.choose n j : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hj1.ne']; linarith
    rw [hch']
    have hrat : 1 - p ≤ ((n - j : ℕ) : ℝ) / ((j : ℝ) + 1) * p := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hj1]
      dsimp only [p]
      rw [Nat.cast_sub hjn.le]
      have hjkR : ((j : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hjk
      have hmul := mul_le_mul_of_nonneg_right hjkR hn_pos.le
      field_simp [hn_pos.ne']
      nlinarith
    have hnn : 0 ≤ (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - (j + 1)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _)) (pow_nonneg h1mp.le _)
    have := mul_le_mul_of_nonneg_left hrat hnn
    linarith
  have hstep_dec : ∀ j : ℕ, k ≤ j → j < n → term (j + 1) ≤ term j := by
    intro j hkj hjn
    dsimp only [term]
    have h1 : n - j = (n - (j + 1)) + 1 := by omega
    rw [h1, pow_succ (1 - p), pow_succ p]
    have hch := hch_adj j hjn
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hch' : (Nat.choose n (j + 1) : ℝ) = ((n - j : ℕ) : ℝ) / ((j : ℝ) + 1) * (Nat.choose n j : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hj1.ne']; linarith
    rw [hch']
    have hrat : ((n - j : ℕ) : ℝ) / ((j : ℝ) + 1) * p ≤ 1 - p := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hj1]
      dsimp only [p]
      rw [Nat.cast_sub hjn.le]
      have hkjR : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hkj
      have hjnR : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hjn
      field_simp [hn_pos.ne']
      nlinarith
    have hnn : 0 ≤ (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - (j + 1)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _)) (pow_nonneg h1mp.le _)
    have := mul_le_mul_of_nonneg_left hrat hnn
    linarith
  have hmax : ∀ j ≤ n, term j ≤ term k := by
    intro j hjn
    rcases le_total j k with hjk | hkj
    · -- Induct on k - j
      have haux : ∀ d : ℕ, ∀ i : ℕ, i + d = k → term i ≤ term k := by
        intro d
        induction d with
        | zero => intro i hi; simp at hi; rw [hi]
        | succ d ih =>
          intro i hi
          exact le_trans (hstep_inc i (by omega)) (ih (i + 1) (by omega))
      exact haux (k - j) j (by omega)
    · have haux : ∀ d : ℕ, ∀ i : ℕ, k + d = i → i ≤ n → term i ≤ term k := by
        intro d
        induction d with
        | zero => intro i hi _; simp at hi; rw [← hi]
        | succ d ih =>
          intro i hi hin
          have hi1 : i = (k + d) + 1 := by omega
          rw [hi1]
          exact le_trans (hstep_dec (k + d) (by omega) (by omega)) (ih (k + d) rfl (by omega))
      exact haux (j - k) j (by omega) hjn
  have hbinom : ∑ j ∈ Finset.range (n + 1), term j = 1 := by
    dsimp only [term]
    have h1 := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at h1
    conv_rhs => rw [h1]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hlb : 1 / ((n : ℝ) + 1) ≤ term k := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_comm]
    calc (1 : ℝ) = ∑ j ∈ Finset.range (n + 1), term j := hbinom.symm
      _ ≤ ∑ _j ∈ Finset.range (n + 1), term k := Finset.sum_le_sum fun j hj => hmax j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((n : ℝ) + 1) * term k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hprod_eq : p ^ k * (1 - p) ^ (n - k) = Real.exp (-((n : ℝ) * h p)) := by
    rw [h_eq]
    have h1 : p ^ k = Real.exp ((k : ℝ) * Real.log p) := by
      rw [Real.exp_nat_mul, Real.exp_log hp0]
    have h2 : (1 - p) ^ (n - k) = Real.exp (((n - k : ℕ) : ℝ) * Real.log (1 - p)) := by
      rw [Real.exp_nat_mul, Real.exp_log h1mp]
    rw [h1, h2, ← Real.exp_add, Nat.cast_sub hk]
    congr 1; dsimp only [p]; field_simp [hn_pos.ne']; ring
  dsimp only [term] at hlb
  rw [mul_assoc, hprod_eq] at hlb
  have hmul := mul_le_mul_of_nonneg_right hlb (Real.exp_pos ((n : ℝ) * h p)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  rw [one_div, inv_mul_eq_div] at hmul
  exact hmul

/-! ### Walsh Characters and Krawtchouk Polynomials -/

/-- Coordinatewise XOR on `Fin n → Fin 2` (`0` if equal, `1` if distinct). -/
def xor2 {n : ℕ} (x y : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun k => if x k = y k then 0 else 1

lemma hammingWeight_xor2 {n : ℕ} (x y : Fin n → Fin 2) :
    hammingWeight (xor2 x y) = hammingDist x y := by
  unfold hammingWeight hammingDist xor2
  congr 1; ext k; simp

/-- Walsh character `χ_S(y) = (-1)^{∑_{k ∈ S} y_k}`. -/
def walshChar {n : ℕ} (S : Finset (Fin n)) (y : Fin n → Fin 2) : ℝ :=
  ∏ k ∈ S, if y k = 1 then -1 else 1

lemma walshChar_empty {n : ℕ} (y : Fin n → Fin 2) : walshChar ∅ y = 1 := by
  simp [walshChar]

lemma walshChar_xor2 {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Fin 2) :
    walshChar S (xor2 x y) = walshChar S x * walshChar S y := by
  unfold walshChar xor2
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rcases fin2_cases_k (x k) with hx | hx <;> rcases fin2_cases_k (y k) with hy | hy <;> simp [hx, hy]

lemma walshChar_mul {n : ℕ} (S T : Finset (Fin n)) (y : Fin n → Fin 2) :
    walshChar S y * walshChar T y = walshChar (symmDiff S T) y := by
  unfold walshChar
  have h1 : ∏ k ∈ S, (if y k = 1 then (-1 : ℝ) else 1) =
      (∏ k ∈ S \ T, (if y k = 1 then (-1 : ℝ) else 1)) * (∏ k ∈ S ∩ T, (if y k = 1 then (-1 : ℝ) else 1)) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have h2 : ∏ k ∈ T, (if y k = 1 then (-1 : ℝ) else 1) =
      (∏ k ∈ T \ S, (if y k = 1 then (-1 : ℝ) else 1)) * (∏ k ∈ S ∩ T, (if y k = 1 then (-1 : ℝ) else 1)) := by
    rw [Finset.inter_comm S T, ← Finset.prod_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
  have hsq : (∏ k ∈ S ∩ T, (if y k = 1 then (-1 : ℝ) else 1)) *
      (∏ k ∈ S ∩ T, (if y k = 1 then (-1 : ℝ) else 1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ => by split_ifs <;> norm_num
  have hsd : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  have hdisj : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
  rw [hsd, Finset.prod_union hdisj, h1, h2]
  calc (∏ k ∈ S \ T, if y k = 1 then (-1 : ℝ) else 1) * (∏ k ∈ S ∩ T, if y k = 1 then (-1 : ℝ) else 1) *
        ((∏ k ∈ T \ S, if y k = 1 then (-1 : ℝ) else 1) * (∏ k ∈ S ∩ T, if y k = 1 then (-1 : ℝ) else 1))
      = (∏ k ∈ S \ T, if y k = 1 then (-1 : ℝ) else 1) * (∏ k ∈ T \ S, if y k = 1 then (-1 : ℝ) else 1) *
        ((∏ k ∈ S ∩ T, if y k = 1 then (-1 : ℝ) else 1) * (∏ k ∈ S ∩ T, if y k = 1 then (-1 : ℝ) else 1)) := by ring
    _ = (∏ k ∈ S \ T, if y k = 1 then (-1 : ℝ) else 1) * (∏ k ∈ T \ S, if y k = 1 then (-1 : ℝ) else 1) := by rw [hsq, mul_one]

/-- Positive semidefiniteness of Walsh characters on any code. -/
lemma walshChar_sum_code_nonneg {n M : ℕ} (S : Finset (Fin n)) (C : Fin M → (Fin n → Fin 2)) :
    0 ≤ ∑ a : Fin M, ∑ b : Fin M, walshChar S (xor2 (C a) (C b)) := by
  have heq : ∑ a : Fin M, ∑ b : Fin M, walshChar S (xor2 (C a) (C b)) =
      (∑ a : Fin M, walshChar S (C a)) ^ 2 := by
    simp_rw [walshChar_xor2, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [heq]; exact sq_nonneg _

/-- Degree-`j` Krawtchouk polynomial `K_j(i) = [X^j](1 - X)^i (1 + X)^{n - i}`. -/
def krawtchouk (n j i : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (j + 1), (-1 : ℝ) ^ t * (Nat.choose i t : ℝ) * (Nat.choose (n - i) (j - t) : ℝ)

/-- Sum of degree-`j` Walsh characters at `y` equals `krawtchouk n j (hammingWeight y)`. -/
lemma sum_walshChar_eq_krawtchouk {n : ℕ} (j : ℕ) (y : Fin n → Fin 2) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, walshChar S y =
      krawtchouk n j (hammingWeight y) := by
  set I := Finset.univ.filter (fun k : Fin n => y k = 1)
  have hI_card : I.card = hammingWeight y := rfl
  have hIc_card : Iᶜ.card = n - hammingWeight y := by
    have := Finset.card_compl_add_card I
    rw [Fintype.card_fin] at this; omega
  have hchi : ∀ S : Finset (Fin n), walshChar S y = (-1 : ℝ) ^ (S ∩ I).card := by
    intro S
    unfold walshChar
    have hpart : S = (S \ I) ∪ (S ∩ I) := (Finset.sdiff_union_inter S I).symm
    have hdisj : Disjoint (S \ I) (S ∩ I) := Finset.disjoint_sdiff_inter S I
    conv_lhs => rw [hpart]
    rw [Finset.prod_union hdisj, mul_comm]
    have hp1 : ∏ k ∈ S ∩ I, (if y k = 1 then (-1 : ℝ) else 1) = (-1 : ℝ) ^ (S ∩ I).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_filter.mp (Finset.mem_inter.mp hk).2).2]
    have hp2 : ∏ k ∈ S \ I, (if y k = 1 then (-1 : ℝ) else 1) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hni : k ∉ I := (Finset.mem_sdiff.mp hk).2
      have hne : y k ≠ 1 := fun h => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
      simp [hne]
    rw [hp1, hp2, mul_one]
  simp_rw [hchi]
  -- Group S ∈ powersetCard j univ by t = (S ∩ I).card ∈ range (j + 1)
  have hfib : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, (-1 : ℝ) ^ (S ∩ I).card =
      ∑ t ∈ Finset.range (j + 1),
        ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun S => (S ∩ I).card = t),
          (-1 : ℝ) ^ (S ∩ I).card := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun S : Finset (Fin n) => (S ∩ I).card)
      (t := Finset.range (j + 1))
      (fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le
        (le_trans (Finset.card_le_card Finset.inter_subset_left) (Finset.mem_powersetCard.mp hS).2.le)))
      (fun S => (-1 : ℝ) ^ (S ∩ I).card)
  rw [hfib]
  unfold krawtchouk
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht_le : t ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hconst : ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun S => (S ∩ I).card = t),
        (-1 : ℝ) ^ (S ∩ I).card =
      ((((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun S => (S ∩ I).card = t)).card : ℝ) * (-1 : ℝ) ^ t := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
  rw [hconst]
  -- Bijection with I.powersetCard t ×ˢ Iᶜ.powersetCard (j - t)
  have hcard : (((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun S => (S ∩ I).card = t)).card =
      Nat.choose (hammingWeight y) t * Nat.choose (n - hammingWeight y) (j - t) := by
    rw [← hIc_card, ← hI_card, ← Finset.card_powersetCard t I, ← Finset.card_powersetCard (j - t) Iᶜ,
      ← Finset.card_product]
    refine Finset.card_bij (fun S _ => (S ∩ I, S \ I)) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSj, hSt⟩ := Finset.mem_filter.mp hS
      have hScard : S.card = j := (Finset.mem_powersetCard.mp hSj).2
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hSt⟩,
        Finset.mem_powersetCard.mpr ⟨fun k hk => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hk).2, ?_⟩⟩
      have hsum := Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter S I)
      rw [Finset.sdiff_union_inter, hScard, hSt] at hsum; dsimp only; omega
    · intro S₁ _ S₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      rw [← Finset.sdiff_union_inter S₁ I, h1, h2, Finset.sdiff_union_inter]
    · rintro ⟨A, B⟩ hAB
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
      obtain ⟨hAI, hAc⟩ := Finset.mem_powersetCard.mp hA
      obtain ⟨hBIc, hBc⟩ := Finset.mem_powersetCard.mp hB
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro k hkA hkB
        exact Finset.mem_compl.mp (hBIc hkB) (hAI hkA)
      refine ⟨A ∪ B, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj, hAc, hBc]; omega
        · have hinter : (A ∪ B) ∩ I = A := by
            ext k; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hkA | hkB, hkI⟩
              · exact hkA
              · exact absurd hkI (Finset.mem_compl.mp (hBIc hkB))
            · intro hkA; exact ⟨Or.inl hkA, hAI hkA⟩
          rw [hinter, hAc]
      · ext k <;> simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
        · constructor
          · rintro ⟨hkA | hkB, hkI⟩
            · exact hkA
            · exact absurd hkI (Finset.mem_compl.mp (hBIc hkB))
          · intro hkA; exact ⟨Or.inl hkA, hAI hkA⟩
        · constructor
          · rintro ⟨hkA | hkB, hnkI⟩
            · exact absurd (hAI hkA) hnkI
            · exact hkB
          · intro hkB; exact ⟨Or.inr hkB, Finset.mem_compl.mp (hBIc hkB)⟩
  rw [hcard, Nat.cast_mul]; ring

lemma krawtchouk_zero {n j : ℕ} : krawtchouk n j 0 = (Nat.choose n j : ℝ) := by
  have h := sum_walshChar_eq_krawtchouk (n := n) j (fun _ => 0)
  have hwt : hammingWeight (fun _ : Fin n => (0 : Fin 2)) = 0 := by
    unfold hammingWeight; simp
  rw [hwt] at h
  rw [← h]
  have h1 : ∀ S : Finset (Fin n), walshChar S (fun _ => 0) = 1 := fun S => by
    unfold walshChar; refine Finset.prod_eq_one fun _ _ => by simp
  simp_rw [h1, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Three-term recurrence for Krawtchouk polynomials:
    `(n - 2 i) K_j(i) = (n - j + 1) K_{j-1}(i) + (j + 1) K_{j+1}(i)` (for `1 ≤ j`, `j < n`). -/
lemma krawtchouk_recurrence {n j i : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ((n : ℝ) - 2 * (i : ℝ)) * krawtchouk n j i =
      (if 1 ≤ j then ((n - j + 1 : ℕ) : ℝ) * krawtchouk n (j - 1) i else 0) +
      (if j < n then ((j + 1 : ℕ) : ℝ) * krawtchouk n (j + 1) i else 0) := by
  -- Realize weight i by y : Fin n → Fin 2 := fun k => if k.val < i then 1 else 0
  let y : Fin n → Fin 2 := fun k => if k.val < i then 1 else 0
  have hwt : hammingWeight y = i := by
    unfold hammingWeight
    have hset : Finset.univ.filter (fun k : Fin n => y k = 1) =
        Finset.univ.filter (fun k : Fin n => k.val < i) := by
      ext k; simp [y]
    rw [hset]
    have hbij : (Finset.univ.filter (fun k : Fin n => k.val < i)).card = (Finset.univ : Finset (Fin i)).card :=
      Finset.card_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun a _ => ⟨⟨a.val, lt_of_lt_of_le a.isLt hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩)
    simpa using hbij
  rw [← hwt, ← sum_walshChar_eq_krawtchouk j y]
  have hn2i : ((n : ℝ) - 2 * (hammingWeight y : ℝ)) = ∑ k : Fin n, walshChar {k} y := by
    have h1 : ∀ k : Fin n, walshChar {k} y = if y k = 1 then -1 else 1 := fun k => by simp [walshChar]
    simp_rw [h1]
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => y k = 1)
      (fun k => if y k = 1 then (-1 : ℝ) else 1)
    rw [← hpart]
    have hs1 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => y k = 1), (if y k = 1 then (-1 : ℝ) else 1) =
        -(hammingWeight y : ℝ) := by
      unfold hammingWeight
      have : ∑ k ∈ Finset.univ.filter (fun k : Fin n => y k = 1), (if y k = 1 then (-1 : ℝ) else 1) =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin n => y k = 1), (-1 : ℝ) :=
        Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_filter.mp hk).2
      rw [this, Finset.sum_const, nsmul_eq_mul]; ring
    have hs2 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ y k = 1), (if y k = 1 then (-1 : ℝ) else 1) =
        ((n - hammingWeight y : ℕ) : ℝ) := by
      have hcard : (Finset.univ.filter (fun k : Fin n => ¬ y k = 1)).card = n - hammingWeight y := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun k => y k = 1)
        rw [Finset.card_univ, Fintype.card_fin] at htot; unfold hammingWeight; omega
      have : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ y k = 1), (if y k = 1 then (-1 : ℝ) else 1) =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin n => ¬ y k = 1), (1 : ℝ) :=
        Finset.sum_congr rfl fun k hk => if_neg (Finset.mem_filter.mp hk).2
      rw [this, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    rw [hs1, hs2, Nat.cast_sub (by rw [hwt]; exact hi)]; ring
  rw [hn2i, Finset.sum_mul]
  have hexp : ∑ k : Fin n, walshChar {k} y * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, walshChar S y =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        ((∑ k ∈ S, walshChar (S.erase k) y) + (∑ k ∈ Sᶜ, walshChar (insert k S) y)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [walshChar_mul]
      have hsd : symmDiff {k} S = S.erase k := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro (⟨rfl, hnk⟩ | ⟨hxS, hne⟩)
          · exact absurd hk hnk
          · exact ⟨hne, hxS⟩
        · rintro ⟨hne, hxS⟩; exact Or.inr ⟨hxS, hne⟩
      rw [hsd]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [walshChar_mul]
      have hnk : k ∉ S := Finset.mem_compl.mp hk
      have hsd : symmDiff {k} S = insert k S := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨hxS, _⟩)
          · exact Or.inl rfl
          · exact Or.inr hxS
        · rintro (rfl | hxS)
          · exact Or.inl ⟨rfl, hnk⟩
          · exact Or.inr ⟨hxS, fun h => hnk (h ▸ hxS)⟩
      rw [hsd]
  rw [hexp, Finset.sum_add_distrib]
  congr 1
  · -- First sum: ∑ S of card j, ∑ k ∈ S, χ_{S \ {k}} = (n - j + 1) * K_{j-1}
    split_ifs with hj1
    · rw [← sum_walshChar_eq_krawtchouk (j - 1) y, Finset.mul_sum]
      have hrew : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∑ k ∈ S, walshChar (S.erase k) y =
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (j - 1),
            ∑ k ∈ Tᶜ, walshChar T y := by
        -- Both sides sum over pairs (T, k) with |T| = j - 1 and k ∉ T (via S = insert k T)
        calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∑ k ∈ S, walshChar (S.erase k) y
            = ∑ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).sigma (fun S => S),
                walshChar (p.1.erase p.2) y := Finset.sum_sigma' _ _ _
          _ = ∑ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard (j - 1)).sigma (fun T => Tᶜ),
                walshChar p.1 y := by
              refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
              · rintro ⟨S, k⟩ hp
                obtain ⟨hSj, hkS⟩ := Finset.mem_sigma.mp hp
                have hSc : S.card = j := (Finset.mem_powersetCard.mp hSj).2
                exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                  by rw [Finset.card_erase_of_mem hkS, hSc]⟩, Finset.mem_compl.mpr (Finset.notMem_erase k S)⟩
              · rintro ⟨S₁, k₁⟩ hp₁ ⟨S₂, k₂⟩ hp₂ heq
                have hk1 : k₁ ∈ S₁ := (Finset.mem_sigma.mp hp₁).2
                have hk2 : k₂ ∈ S₂ := (Finset.mem_sigma.mp hp₂).2
                have h2 : k₁ = k₂ := by simpa using congrArg Sigma.snd heq
                subst h2
                have h1 : S₁.erase k₁ = S₂.erase k₁ := by simpa using congrArg Sigma.fst heq
                have hS : S₁ = S₂ := by rw [← Finset.insert_erase hk1, h1, Finset.insert_erase hk2]
                subst hS; rfl
              · rintro ⟨T, k⟩ hp
                obtain ⟨hTj, hkT⟩ := Finset.mem_sigma.mp hp
                have hTc : T.card = j - 1 := (Finset.mem_powersetCard.mp hTj).2
                have hnk : k ∉ T := Finset.mem_compl.mp hkT
                refine ⟨⟨insert k T, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                  by rw [Finset.card_insert_of_notMem hnk, hTc]; omega⟩, Finset.mem_insert_self k T⟩, ?_⟩
                simp [Finset.erase_insert hnk]
          _ = ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (j - 1), ∑ k ∈ Tᶜ, walshChar T y :=
              (Finset.sum_sigma' _ _ (fun T _ => walshChar T y)).symm
      rw [hrew]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTc : T.card = j - 1 := (Finset.mem_powersetCard.mp hT).2
      have hTcc : Tᶜ.card = n - j + 1 := by
        have := Finset.card_compl_add_card T; rw [Fintype.card_fin, hTc] at this; omega
      rw [Finset.sum_const, hTcc, nsmul_eq_mul]
    · have hj0 : j = 0 := by omega
      subst hj0
      refine Finset.sum_eq_zero fun S hS => ?_
      have hSc : S = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hS).2
      simp [hSc]
  · -- Second sum: ∑ S of card j, ∑ k ∈ Sᶜ, χ_{insert k S} = (j + 1) * K_{j+1}
    split_ifs with hjn
    · rw [← sum_walshChar_eq_krawtchouk (j + 1) y, Finset.mul_sum]
      have hrew : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∑ k ∈ Sᶜ, walshChar (insert k S) y =
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (j + 1), ∑ _k ∈ T, walshChar T y := by
        calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∑ k ∈ Sᶜ, walshChar (insert k S) y
            = ∑ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).sigma (fun S => Sᶜ),
                walshChar (insert p.2 p.1) y := Finset.sum_sigma' _ _ _
          _ = ∑ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard (j + 1)).sigma (fun T => T),
                walshChar p.1 y := by
              refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
              · rintro ⟨S, k⟩ hp
                obtain ⟨hSj, hkS⟩ := Finset.mem_sigma.mp hp
                have hSc : S.card = j := (Finset.mem_powersetCard.mp hSj).2
                have hnk : k ∉ S := Finset.mem_compl.mp hkS
                exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                  by rw [Finset.card_insert_of_notMem hnk, hSc]⟩, Finset.mem_insert_self k S⟩
              · rintro ⟨S₁, k₁⟩ hp₁ ⟨S₂, k₂⟩ hp₂ heq
                have hnk1 : k₁ ∉ S₁ := Finset.mem_compl.mp (Finset.mem_sigma.mp hp₁).2
                have hnk2 : k₂ ∉ S₂ := Finset.mem_compl.mp (Finset.mem_sigma.mp hp₂).2
                have h2 : k₁ = k₂ := by simpa using congrArg Sigma.snd heq
                subst h2
                have h1 : insert k₁ S₁ = insert k₁ S₂ := by simpa using congrArg Sigma.fst heq
                have hS : S₁ = S₂ := by
                  have := congrArg (fun A => A.erase k₁) h1
                  simpa [Finset.erase_insert hnk1, Finset.erase_insert hnk2] using this
                subst hS; rfl
              · rintro ⟨T, k⟩ hp
                obtain ⟨hTj, hkT⟩ := Finset.mem_sigma.mp hp
                have hTc : T.card = j + 1 := (Finset.mem_powersetCard.mp hTj).2
                refine ⟨⟨T.erase k, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                  by rw [Finset.card_erase_of_mem hkT, hTc]; omega⟩, Finset.mem_compl.mpr (Finset.notMem_erase k T)⟩, ?_⟩
                simp [Finset.insert_erase hkT]
          _ = ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (j + 1), ∑ _k ∈ T, walshChar T y :=
              (Finset.sum_sigma' _ _ (fun T _ => walshChar T y)).symm
      rw [hrew]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTc : T.card = j + 1 := (Finset.mem_powersetCard.mp hT).2
      rw [Finset.sum_const, hTc, nsmul_eq_mul]
    · have hjeq : j = n := by omega
      subst hjeq
      refine Finset.sum_eq_zero fun S hS => ?_
      have hSc : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact (Finset.mem_powersetCard.mp hS).2)
      simp [hSc]

/-! ### Finite `(n+1)`-Point DFT Cauchy Coefficient Bound for `|K_j(i)|` -/

/-- Generating function identity for Krawtchouk polynomials over `ℂ`:
    `(1 - w)^i * (1 + w)^{n - i} = ∑_{j=0}^n (krawtchouk n j i : ℂ) * w^j`. -/
lemma krawtchouk_genfun {n i : ℕ} (hi : i ≤ n) (w : ℂ) :
    (1 - w) ^ i * (1 + w) ^ (n - i) =
      ∑ j ∈ Finset.range (n + 1), (krawtchouk n j i : ℂ) * w ^ j := by
  have h1 : (1 - w) ^ i = ∑ t ∈ Finset.range (i + 1), (-1 : ℂ) ^ t * (Nat.choose i t : ℂ) * w ^ t := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
  have h2 : (1 + w) ^ (n - i) = ∑ u ∈ Finset.range (n - i + 1), (Nat.choose (n - i) u : ℂ) * w ^ u := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun u _ => by rw [one_pow, mul_one]; ring
  rw [h1, h2, Finset.sum_mul_sum, ← Finset.sum_product']
  -- Group (t, u) by j = t + u ∈ range (n + 1)
  have hfib : ∑ p ∈ Finset.range (i + 1) ×ˢ Finset.range (n - i + 1),
        ((-1 : ℂ) ^ p.1 * (Nat.choose i p.1 : ℂ) * w ^ p.1) * ((Nat.choose (n - i) p.2 : ℂ) * w ^ p.2) =
      ∑ j ∈ Finset.range (n + 1),
        ∑ p ∈ (Finset.range (i + 1) ×ˢ Finset.range (n - i + 1)).filter (fun p => p.1 + p.2 = j),
          ((-1 : ℂ) ^ p.1 * (Nat.choose i p.1 : ℂ) * w ^ p.1) * ((Nat.choose (n - i) p.2 : ℂ) * w ^ p.2) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (t := Finset.range (n + 1))
      (fun p hp => by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        rw [Finset.mem_range] at h1 h2 ⊢; omega)
      _
  rw [hfib]
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold krawtchouk
  push_cast
  rw [Finset.sum_mul]
  -- Match nonzero terms t ≤ j (those with t ≤ i and j - t ≤ n - i)
  have hsub : ∑ t ∈ Finset.range (j + 1),
        (-1 : ℂ) ^ t * (Nat.choose i t : ℂ) * (Nat.choose (n - i) (j - t) : ℂ) * w ^ j =
      ∑ t ∈ (Finset.range (j + 1)).filter (fun t => t ≤ i ∧ j - t ≤ n - i),
        (-1 : ℂ) ^ t * (Nat.choose i t : ℂ) * (Nat.choose (n - i) (j - t) : ℂ) * w ^ j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnt => ?_
    simp only [Finset.mem_filter, ht, true_and, not_and_or, not_le] at hnt
    rcases hnt with hti | hju
    · simp [Nat.choose_eq_zero_of_lt hti]
    · simp [Nat.choose_eq_zero_of_lt hju]
  rw [hsub]
  refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
  · rintro ⟨t, u⟩ hp
    obtain ⟨hprod, htu⟩ := Finset.mem_filter.mp hp
    obtain ⟨ht, hu⟩ := Finset.mem_product.mp hprod
    rw [Finset.mem_range] at ht hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  · rintro ⟨t₁, u₁⟩ hp₁ ⟨t₂, u₂⟩ hp₂ heq
    dsimp only at heq
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    ext <;> omega
  · intro t ht
    obtain ⟨htj, hti, hju⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_range] at htj
    refine ⟨(t, j - t), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
  · rintro ⟨t, u⟩ hp
    have htu : t + u = j := (Finset.mem_filter.mp hp).2
    have hu : j - t = u := by omega
    rw [hu, ← htu, pow_add]; ring

/-- Finite `(n+1)`-point DFT Cauchy bound for `|K_j(i)|` at radius `l ∈ (0, 1)` when `i ≤ n * v`
    and `2 l / (1 + l^2) = 1 - 2 v`:
    `|krawtchouk n j i| ≤ (1 - l)^i * (1 + l)^{n - i} * l^{-j}`. -/
lemma krawtchouk_cauchy_bound {n j i : ℕ} {v l : ℝ} (hn : 1 ≤ n) (hi : i ≤ n) (hj : j ≤ n)
    (hl0 : 0 < l) (hl1 : l < 1) (hv_rel : 2 * l / (1 + l ^ 2) = 1 - 2 * v)
    (hi_le : (i : ℝ) ≤ (n : ℝ) * v) :
    |krawtchouk n j i| ≤ (1 - l) ^ i * (1 + l) ^ (n - i) * l ^ (-(j : ℝ)) := by
  set N := n + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  let ζ : Fin N → ℂ := fun m => Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (N : ℂ))
  have hζ_norm : ∀ m : Fin N, ‖ζ m‖ = 1 := by
    intro m; dsimp only [ζ]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (m.val : ℂ) / (N : ℂ) =
      ((2 * Real.pi * (m.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  -- Orthogonality of N-th roots of unity: ∑ m : Fin N, (ζ m)^d = if d = 0 then N else 0 (for |d| < N)
  have horth : ∀ k ∈ Finset.range (n + 1),
      ∑ m : Fin N, (ζ m) ^ k * (starRingEnd ℂ (ζ m)) ^ j = if k = j then (N : ℂ) else 0 := by
    intro k hk
    have hkj_lt : k < N := Finset.mem_range.mp hk
    have hjj_lt : j < N := Nat.lt_succ_of_le hj
    have hconj : ∀ m : Fin N, starRingEnd ℂ (ζ m) = Complex.exp (-(2 * Real.pi * Complex.I * (m.val : ℂ) / (N : ℂ))) := by
      intro m; dsimp only [ζ]
      rw [← Complex.exp_conj]
      congr 1; simp [Complex.conj_ofReal, map_ofNat]; ring
    have hterm : ∀ m : Fin N, (ζ m) ^ k * (starRingEnd ℂ (ζ m)) ^ j =
        (Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) - (j : ℤ) : ℂ) / (N : ℂ))) ^ m.val := by
      intro m
      rw [hconj m, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hterm]
    set ω := Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) - (j : ℤ) : ℂ) / (N : ℂ))
    by_cases heq : k = j
    · rw [if_pos heq]
      have hω1 : ω = 1 := by dsimp only [ω]; rw [heq]; simp
      simp [hω1]
    · rw [if_neg heq]
      have hω_ne1 : ω ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨t, ht⟩ := h1
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have h2 : ((k : ℤ) - (j : ℤ) : ℂ) = (t : ℂ) * (N : ℂ) := by
          have := mul_right_cancel₀ hpi (show ((k : ℤ) - (j : ℤ) : ℂ) / (N : ℂ) * (2 * Real.pi * Complex.I) =
              (t : ℂ) * (2 * Real.pi * Complex.I) by linear_combination ht)
          exact (div_eq_iff hN_ne).mp this
        have hint : (k : ℤ) - (j : ℤ) = t * (N : ℤ) := by exact_mod_cast h2
        have hdiv : (N : ℤ) ∣ (k : ℤ) - (j : ℤ) := ⟨t, by linarith⟩
        have hzero : (k : ℤ) - (j : ℤ) = 0 := by
          rcases eq_or_ne t 0 with rfl | ht0
          · linarith
          · have habs : (N : ℤ) ≤ |(k : ℤ) - (j : ℤ)| := by
              rw [hint, abs_mul, abs_of_pos (by exact_mod_cast Nat.succ_pos n : (0 : ℤ) < N)]
              have : 1 ≤ |t| := Int.one_le_abs ht0
              nlinarith
            have hlt : |(k : ℤ) - (j : ℤ)| < (N : ℤ) := by
              rw [abs_lt]; constructor <;> omega
            omega
        omega
      have hωN : ω ^ N = 1 := by
        dsimp only [ω]
        rw [← Complex.exp_nat_mul]
        have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have hrew : (N : ℂ) * (2 * Real.pi * Complex.I * ((k : ℤ) - (j : ℤ) : ℂ) / (N : ℂ)) =
            (((k : ℤ) - (j : ℤ)) : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hN_ne]
        rw [hrew, Complex.exp_eq_one_iff]
        exact ⟨(k : ℤ) - (j : ℤ), by push_cast; ring⟩
      have hgeom : (∑ m : Fin N, ω ^ m.val) * (ω - 1) = ω ^ N - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun m => ω ^ m) N]
        exact geom_sum_mul ω N
      rw [hωN, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne1)
  -- Extract K_j(i) * l^j via DFT
  have hdft : (N : ℂ) * ((krawtchouk n j i : ℂ) * (l : ℂ) ^ j) =
      ∑ m : Fin N, ((1 - (l : ℂ) * ζ m) ^ i * (1 + (l : ℂ) * ζ m) ^ (n - i)) * (starRingEnd ℂ (ζ m)) ^ j := by
    simp_rw [krawtchouk_genfun hi, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hrew : ∀ k ∈ Finset.range (n + 1),
        ∑ m : Fin N, (krawtchouk n k i : ℂ) * ((l : ℂ) * ζ m) ^ k * (starRingEnd ℂ (ζ m)) ^ j =
        (krawtchouk n k i : ℂ) * (l : ℂ) ^ k * ∑ m : Fin N, (ζ m) ^ k * (starRingEnd ℂ (ζ m)) ^ j := by
      intro k _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [mul_pow]; ring
    rw [Finset.sum_congr rfl hrew]
    have hrew2 : ∀ k ∈ Finset.range (n + 1),
        (krawtchouk n k i : ℂ) * (l : ℂ) ^ k * ∑ m : Fin N, (ζ m) ^ k * (starRingEnd ℂ (ζ m)) ^ j =
        if k = j then (krawtchouk n k i : ℂ) * (l : ℂ) ^ k * (N : ℂ) else 0 := by
      intro k hk; rw [horth k hk]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hrew2, Finset.sum_ite_eq' (Finset.range (n + 1)) j,
      if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
    ring
  -- Bound ‖(1 - l ζ)^i (1 + l ζ)^{n - i}‖ ≤ (1 - l)^i (1 + l)^{n - i} for every m : Fin N
  have hmod_le : ∀ m : Fin N,
      ‖(1 - (l : ℂ) * ζ m) ^ i * (1 + (l : ℂ) * ζ m) ^ (n - i)‖ ≤ (1 - l) ^ i * (1 + l) ^ (n - i) := by
    intro m
    set θ := 2 * Real.pi * (m.val : ℝ) / (N : ℝ)
    set t := Real.cos θ
    have ht_lo : -1 ≤ t := Real.neg_one_le_cos θ
    have ht_hi : t ≤ 1 := Real.cos_le_one θ
    have hζ_eq : ζ m = Complex.cos θ + Complex.sin θ * Complex.I := by
      dsimp only [ζ, θ]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (m.val : ℂ) / (N : ℂ) =
        ((2 * Real.pi * (m.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
    have hnorm_sub : ‖1 - (l : ℂ) * ζ m‖ ^ 2 = 1 + l ^ 2 - 2 * l * t := by
      rw [hζ_eq, ← Complex.normSq_eq_norm_sq]
      have hre : (1 - (l : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)).re = 1 - l * Real.cos θ := by
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      have him : (1 - (l : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)).im = -l * Real.sin θ := by
        simp [Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.sin_ofReal_re]
      rw [Complex.normSq_apply, hre, him]
      have hsc := Real.sin_sq_add_cos_sq θ
      dsimp only [t]; nlinarith
    have hnorm_add : ‖1 + (l : ℂ) * ζ m‖ ^ 2 = 1 + l ^ 2 + 2 * l * t := by
      rw [hζ_eq, ← Complex.normSq_eq_norm_sq]
      have hre : (1 + (l : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)).re = 1 + l * Real.cos θ := by
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      have him : (1 + (l : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)).im = l * Real.sin θ := by
        simp [Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.sin_ofReal_re]
      rw [Complex.normSq_apply, hre, him]
      have hsc := Real.sin_sq_add_cos_sq θ
      dsimp only [t]; nlinarith
    -- Compare squares via log-monotonicity of φ(u) = i log(1 + l^2 - 2 l u) + (n - i) log(1 + l^2 + 2 l u) on [-1, 1]
    have hpos_sub : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 < 1 + l ^ 2 - 2 * l * u := fun u hu => by
      have : (1 - l) ^ 2 > 0 := sq_pos_of_pos (by linarith)
      nlinarith [hu.2]
    have hpos_add : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 < 1 + l ^ 2 + 2 * l * u := fun u hu => by
      have : (1 - l) ^ 2 > 0 := sq_pos_of_pos (by linarith)
      nlinarith [hu.1]
    let φ : ℝ → ℝ := fun u => (i : ℝ) * Real.log (1 + l ^ 2 - 2 * l * u) +
      ((n - i : ℕ) : ℝ) * Real.log (1 + l ^ 2 + 2 * l * u)
    have hφ_deriv : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt φ
        ((i : ℝ) * (-2 * l / (1 + l ^ 2 - 2 * l * u)) +
         ((n - i : ℕ) : ℝ) * (2 * l / (1 + l ^ 2 + 2 * l * u))) u := by
      intro u hu
      have hd1 : HasDerivAt (fun x => 1 + l ^ 2 - 2 * l * x) (-2 * l) u := by
        have := (hasDerivAt_const u (1 + l ^ 2)).sub ((hasDerivAt_id u).const_mul (2 * l))
        convert this using 1
        · ext x; simp
        · ring
      have hd2 : HasDerivAt (fun x => 1 + l ^ 2 + 2 * l * x) (2 * l) u := by
        have := (hasDerivAt_const u (1 + l ^ 2)).add ((hasDerivAt_id u).const_mul (2 * l))
        convert this using 1
        · ext x; simp
        · ring
      exact ((hd1.log (hpos_sub u hu).ne').const_mul (i : ℝ)).add
        ((hd2.log (hpos_add u hu).ne').const_mul ((n - i : ℕ) : ℝ))
    have hφ_mono : MonotoneOn φ (Set.Icc (-1 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (-1) 1)
      · exact fun u hu => (hφ_deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hφ_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Set.Icc (-1 : ℝ) 1 := interior_subset hu
        rw [(hφ_deriv u hu').deriv]
        have hs := hpos_sub u hu'
        have ha := hpos_add u hu'
        have hrew : (i : ℝ) * (-2 * l / (1 + l ^ 2 - 2 * l * u)) +
            ((n - i : ℕ) : ℝ) * (2 * l / (1 + l ^ 2 + 2 * l * u)) =
            2 * l * (((n : ℝ) - 2 * (i : ℝ)) * (1 + l ^ 2) - 2 * (n : ℝ) * l * u) /
              ((1 + l ^ 2 - 2 * l * u) * (1 + l ^ 2 + 2 * l * u)) := by
          rw [Nat.cast_sub hi]; field_simp [hs.ne', ha.ne']; ring
        rw [hrew]
        apply div_nonneg _ (mul_nonneg hs.le ha.le)
        have h1l2 : 0 < 1 + l ^ 2 := by positivity
        have h2l_eq : 2 * l = (1 - 2 * v) * (1 + l ^ 2) := (div_eq_iff h1l2.ne').mp hv_rel
        have hnum : 0 ≤ ((n : ℝ) - 2 * (i : ℝ)) * (1 + l ^ 2) - 2 * (n : ℝ) * l * u := by
          have hni : (n : ℝ) * (1 - 2 * v) ≤ (n : ℝ) - 2 * (i : ℝ) := by linarith
          have h1 := mul_le_mul_of_nonneg_right hni h1l2.le
          have h2 : (n : ℝ) * (1 - 2 * v) * (1 + l ^ 2) = 2 * (n : ℝ) * l := by
            rw [mul_assoc, ← h2l_eq]; ring
          have h3 : 2 * (n : ℝ) * l * u ≤ 2 * (n : ℝ) * l :=
            mul_le_of_le_one_right (by positivity) hu'.2
          linarith
        exact mul_nonneg (by positivity) hnum
    have hφ_le : φ t ≤ φ 1 := hφ_mono ⟨ht_lo, ht_hi⟩ ⟨by norm_num, le_refl 1⟩ ht_hi
    have hexp_le := Real.exp_le_exp.mpr hφ_le
    have hφ_exp : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
        Real.exp (φ u) = (1 + l ^ 2 - 2 * l * u) ^ i * (1 + l ^ 2 + 2 * l * u) ^ (n - i) := by
      intro u hu
      dsimp only [φ]
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (hpos_sub u hu),
        Real.exp_nat_mul, Real.exp_log (hpos_add u hu)]
    rw [hφ_exp t ⟨ht_lo, ht_hi⟩, hφ_exp 1 ⟨by norm_num, le_refl 1⟩] at hexp_le
    have h1 : 1 + l ^ 2 - 2 * l * 1 = (1 - l) ^ 2 := by ring
    have h2 : 1 + l ^ 2 + 2 * l * 1 = (1 + l) ^ 2 := by ring
    rw [h1, h2, ← hnorm_sub, ← hnorm_add] at hexp_le
    have hsq_le : (‖(1 - (l : ℂ) * ζ m) ^ i * (1 + (l : ℂ) * ζ m) ^ (n - i)‖) ^ 2 ≤
        ((1 - l) ^ i * (1 + l) ^ (n - i)) ^ 2 := by
      have hrew : ∀ (a : ℝ) (k : ℕ), (a ^ k) ^ 2 = (a ^ 2) ^ k := fun a k => by
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [norm_mul, norm_pow, norm_pow, mul_pow, mul_pow, hrew, hrew, hrew, hrew]
      exact hexp_le
    exact le_of_sq_le_sq hsq_le (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
  -- Take norms in hdft
  have hnorm_dft : (N : ℝ) * (|krawtchouk n j i| * l ^ j) ≤
      (N : ℝ) * ((1 - l) ^ i * (1 + l) ^ (n - i)) := by
    have hlhs : ‖(N : ℂ) * ((krawtchouk n j i : ℂ) * (l : ℂ) ^ j)‖ = (N : ℝ) * (|krawtchouk n j i| * l ^ j) := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0]
    rw [← hlhs, hdft]
    calc ‖∑ m : Fin N, ((1 - (l : ℂ) * ζ m) ^ i * (1 + (l : ℂ) * ζ m) ^ (n - i)) * (starRingEnd ℂ (ζ m)) ^ j‖
        ≤ ∑ m : Fin N, ‖((1 - (l : ℂ) * ζ m) ^ i * (1 + (l : ℂ) * ζ m) ^ (n - i)) * (starRingEnd ℂ (ζ m)) ^ j‖ :=
          norm_sum_le _ _
      _ = ∑ m : Fin N, ‖(1 - (l : ℂ) * ζ m) ^ i * (1 + (l : ℂ) * ζ m) ^ (n - i)‖ := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [norm_mul, norm_pow, Complex.norm_conj, hζ_norm m, one_pow, mul_one]
      _ ≤ ∑ _m : Fin N, ((1 - l) ^ i * (1 + l) ^ (n - i)) := Finset.sum_le_sum fun m _ => hmod_le m
      _ = (N : ℝ) * ((1 - l) ^ i * (1 + l) ^ (n - i)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hle := le_of_mul_le_mul_left hnorm_dft hN_pos
  rw [Real.rpow_neg hl0.le, Real.rpow_natCast]
  have hlj_pos : 0 < l ^ j := pow_pos hl0 j
  have hmul := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hlj_pos.le)
  rwa [mul_assoc, mul_inv_cancel₀ hlj_pos.ne', mul_one] at hmul

/-! ### Algebraic Identities for `τ(v)` and `l = √(τ(v)/(1-τ(v)))` -/

private lemma tau_mem_Ioo {v : ℝ} (hv0 : 0 < v) (hv_half : v < 1 / 2) :
    0 < tau v ∧ tau v < 1 / 2 := by
  unfold tau
  have h1 : 0 < v * (1 - v) := by nlinarith
  have h2 : v * (1 - v) < (1 / 2 : ℝ) ^ 2 := by nlinarith
  have hrt0 : 0 < Real.sqrt (v * (1 - v)) := Real.sqrt_pos.mpr h1
  have hrt1 : Real.sqrt (v * (1 - v)) < 1 / 2 := by
    have := Real.sqrt_lt_sqrt h1.le h2
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
  constructor <;> linarith

private lemma tau_strictAntiOn : StrictAntiOn tau (Set.Ioo (0 : ℝ) (1 / 2)) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  unfold tau
  have h1 : v₁ * (1 - v₁) < v₂ * (1 - v₂) := by nlinarith [hv₁.1, hv₁.2, hv₂.1, hv₂.2]
  have hrt := Real.sqrt_lt_sqrt (by nlinarith [hv₁.1, hv₁.2]) h1
  linarith

private lemma two_sqrt_tau_eq {v : ℝ} (hv0 : 0 < v) (hv_half : v < 1 / 2) :
    2 * Real.sqrt (tau v * (1 - tau v)) = 1 - 2 * v := by
  have hτ := tau_mem_Ioo hv0 hv_half
  have hprod : 4 * (tau v * (1 - tau v)) = (1 - 2 * v) ^ 2 := by
    unfold tau
    have hsq : Real.sqrt (v * (1 - v)) ^ 2 = v * (1 - v) := Real.sq_sqrt (by nlinarith)
    nlinarith
  have h1 : 2 * Real.sqrt (tau v * (1 - tau v)) = Real.sqrt (4 * (tau v * (1 - tau v))) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [h1, hprod, Real.sqrt_sq (by linarith)]

private lemma lParam_identities {v : ℝ} (hv0 : 0 < v) (hv_half : v < 1 / 2) :
    let l := Real.sqrt (tau v / (1 - tau v))
    0 < l ∧ l < 1 ∧
    1 + l ^ 2 = 1 / (1 - tau v) ∧
    2 * l / (1 + l ^ 2) = 1 - 2 * v ∧
    (1 + l) ^ 2 = 2 * (1 - v) / (1 - tau v) ∧
    (1 - l) ^ 2 = 2 * v / (1 - tau v) ∧
    (1 - l) ^ 2 / (1 + l) ^ 2 = v / (1 - v) := by
  intro l
  have hτ := tau_mem_Ioo hv0 hv_half
  have h1mτ : 0 < 1 - tau v := by linarith
  have hl_sq : l ^ 2 = tau v / (1 - tau v) := Real.sq_sqrt (div_nonneg hτ.1.le h1mτ.le)
  have hl0 : 0 < l := Real.sqrt_pos.mpr (div_pos hτ.1 h1mτ)
  have hl1 : l < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (div_nonneg hτ.1.le h1mτ.le) ((div_lt_one h1mτ).mpr (by linarith))
  have h1pl2 : 1 + l ^ 2 = 1 / (1 - tau v) := by rw [hl_sq]; field_simp [h1mτ.ne']; ring
  have h2l_div : 2 * l / (1 + l ^ 2) = 1 - 2 * v := by
    rw [h1pl2, one_div, div_inv_eq_mul]
    have hmul : l * (1 - tau v) = Real.sqrt (tau v * (1 - tau v)) := by
      have hsq2 : (l * (1 - tau v)) ^ 2 = tau v * (1 - tau v) := by
        rw [mul_pow, hl_sq]; field_simp [h1mτ.ne']
      rw [← hsq2, Real.sqrt_sq (mul_nonneg hl0.le h1mτ.le)]
    rw [mul_assoc, hmul, two_sqrt_tau_eq hv0 hv_half]
  have h2l : 2 * l = (1 - 2 * v) / (1 - tau v) := by
    have := (div_eq_iff (by positivity : 1 + l ^ 2 ≠ 0)).mp h2l_div
    rw [h1pl2, mul_one_div] at this; exact this
  have h1pl_sq : (1 + l) ^ 2 = 2 * (1 - v) / (1 - tau v) := by
    have : (1 + l) ^ 2 = (1 + l ^ 2) + 2 * l := by ring
    rw [this, h1pl2, h2l]; field_simp [h1mτ.ne']; ring
  have h1ml_sq : (1 - l) ^ 2 = 2 * v / (1 - tau v) := by
    have : (1 - l) ^ 2 = (1 + l ^ 2) - 2 * l := by ring
    rw [this, h1pl2, h2l]; field_simp [h1mτ.ne']; ring
  have hrat : (1 - l) ^ 2 / (1 + l) ^ 2 = v / (1 - v) := by
    rw [h1ml_sq, h1pl_sq]; field_simp [h1mτ.ne', (show 1 - v ≠ 0 by linarith)]
  exact ⟨hl0, hl1, h1pl2, h2l_div, h1pl_sq, h1ml_sq, hrat⟩

private lemma h_continuous_k : Continuous h := by
  have : h = fun p => Real.negMulLog p + Real.negMulLog (1 - p) := by
    ext p; rw [h_eq, Real.negMulLog_def]; dsimp only; ring
  rw [this]
  exact Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))

private lemma h_strictMonoOn_half : StrictMonoOn h (Set.Icc (0 : ℝ) (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) h_continuous_k.continuousOn
  intro u hu
  rw [interior_Icc] at hu
  have h1mu : 0 < 1 - u := by linarith [hu.2]
  have hd : HasDerivAt h (Real.log ((1 - u) / u)) u := by
    have ha : HasDerivAt (fun x : ℝ => -x * Real.log x) (-Real.log u - 1) u := by
      have h1 := (hasDerivAt_id u).neg.mul (Real.hasDerivAt_log hu.1.ne')
      convert h1 using 1
      · ext x; simp
      · simp; field_simp [hu.1.ne']; ring
    have hb : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) (-Real.log (1 - u) - 1) u := by
      have h1 := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul
        ((Real.hasDerivAt_log h1mu.ne').comp u ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)))
      convert h1 using 1
      · ext x; simp
      · simp; field_simp [h1mu.ne']; ring
    have heq : h = fun x => -x * Real.log x - (1 - x) * Real.log (1 - x) := by ext x; exact h_eq x
    rw [heq]
    convert ha.sub hb using 1
    rw [Real.log_div h1mu.ne' hu.1.ne']; ring
  rw [hd.deriv]
  exact Real.log_pos ((one_lt_div hu.1).mpr (by linarith [hu.2]))

/-! ### Main Krawtchouk Bound for Fixed `(v, s)` and Limit to `a - r` -/

set_option maxHeartbeats 1200000 in
/-- For any `v ∈ (q, 1/2)` and `s ∈ (τ(v), τ(q))`,
    `F_plus (rRate b) (zParam b) ≤ 2 log(1 + l) - 2 s log l - h s + v log(v / ((1 - v) z)) - rRate b`. -/
private lemma F_plus_le_of_v_s {b v s : ℝ} (hb_lo : 49 / 81 ≤ b) (hb1 : b < 1)
    (hv_lo : qParam b < v) (hv_hi : v < 1 / 2)
    (hs_lo : tau v < s) (hs_hi : s < tau (qParam b)) :
    let l := Real.sqrt (tau v / (1 - tau v))
    F_plus (rRate b) (zParam b) ≤
      2 * Real.log (1 + l) - 2 * s * Real.log l - h s + v * Real.log (v / ((1 - v) * zParam b)) - rRate b := by
  intro l
  have hb0 : 0 < b := by linarith
  have hz0 : 0 < zParam b := zParam_pos hb0
  have hz1 : zParam b < 1 := zParam_lt_one hb1
  have hq0 : 0 < qParam b := by unfold qParam; positivity
  have hq_half : qParam b < 1 / 2 := by
    unfold qParam; rw [div_lt_iff₀ (by linarith)]; linarith
  have hv0 : 0 < v := lt_trans hq0 hv_lo
  have hτv := tau_mem_Ioo hv0 hv_hi
  have hτq := tau_mem_Ioo hq0 hq_half
  have hs0 : 0 < s := lt_trans hτv.1 hs_lo
  have hs_half : s < 1 / 2 := lt_trans hs_hi hτq.2
  obtain ⟨hl0, hl1, h1pl2, h2l_div, h1pl_sq, h1ml_sq, hrat_l⟩ := lParam_identities hv0 hv_hi
  -- Strict inequality 2 √(s (1 - s)) > 1 - 2 v
  have hgap_pos : 0 < 2 * Real.sqrt (s * (1 - s)) - (1 - 2 * v) := by
    have hprod_lt : tau v * (1 - tau v) < s * (1 - s) := by nlinarith [hτv.1, hτv.2, hs_lo, hs_half]
    have hrt_lt : Real.sqrt (tau v * (1 - tau v)) < Real.sqrt (s * (1 - s)) :=
      Real.sqrt_lt_sqrt (by nlinarith [hτv.1, hτv.2]) hprod_lt
    linarith [two_sqrt_tau_eq hv0 hv_hi]
  set γ := (2 * Real.sqrt (s * (1 - s)) - (1 - 2 * v)) / 4
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  -- Strict inequality h s < rRate b
  have hhs_lt_r : h s < rRate b :=
    h_strictMonoOn_half ⟨hs0.le, hs_half.le⟩ ⟨hτq.1.le, hτq.2.le⟩ hs_hi
  -- Ratio ρ_z := (1 - l)^2 / (z (1 + l)^2) = v / ((1 - v) z) > 1
  set ρ_z := v / ((1 - v) * zParam b)
  have hρ_gt1 : 1 < ρ_z := by
    dsimp only [ρ_z]
    rw [one_lt_div (mul_pos (by linarith) hz0)]
    have hq_eq : qParam b = zParam b / (1 + zParam b) := rfl
    have hmul : (1 + zParam b) * qParam b = zParam b := by
      rw [hq_eq, mul_div_cancel₀ _ (by linarith)]
    nlinarith
  have hρ_eq : (1 - l) ^ 2 / (zParam b * (1 + l) ^ 2) = ρ_z := by
    dsimp only [ρ_z]
    rw [div_mul_eq_div_div_swap, hrat_l, div_div]
  -- Define band parameters for each n: j0 n = ⌊n s⌋, ℓ n = ⌊√n⌋, j_start n = j0 n - ℓ n
  let j0 : ℕ → ℕ := fun n => Nat.floor ((n : ℝ) * s)
  let ell : ℕ → ℕ := fun n => Nat.floor (Real.sqrt (n : ℝ))
  let jStart : ℕ → ℕ := fun n => j0 n - ell n
  -- Eventually all band and spectral-gap conditions hold
  have hev_band : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 2 ≤ ell n ∧ ell n + 2 ≤ j0 n ∧ j0 n + 1 ≤ n ∧
      (j0 n : ℝ) ≤ (n : ℝ) / 2 ∧
      (∀ j : ℕ, jStart n ≤ j → j ≤ j0 n →
        (n : ℝ) * (2 * Real.sqrt (s * (1 - s)) - γ) ≤
          2 * Real.cos (Real.pi / ((ell n : ℝ) + 1)) * Real.sqrt (((j + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ))) := by
    -- Asymptotics: j0 n / n → s, jStart n / n → s, cos(π/(ℓ n + 1)) → 1
    have hj0_lim : Tendsto (fun n : ℕ => (j0 n : ℝ) / (n : ℝ)) atTop (𝓝 s) := by
      have hlo : Tendsto (fun n : ℕ => s - (n : ℝ)⁻¹) atTop (𝓝 s) := by
        simpa using (tendsto_const_nhds (x := s)).sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hfl := Nat.sub_one_lt_floor ((n : ℝ) * s)
        rw [le_div_iff₀ hn_pos]; field_simp [hn_pos.ne']; linarith
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [div_le_iff₀ hn_pos]; linarith only [Nat.floor_le (mul_nonneg hn_pos.le hs0.le)]
    have hell_div_lim : Tendsto (fun n : ℕ => (ell n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ => Real.sqrt x / x) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
        refine h1.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        have hsq' : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
        field_simp [(Real.sqrt_pos.mpr hx).ne', hx.ne']; linarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsq.comp tendsto_natCast_atTop_atTop) ?_ ?_
      · exact Filter.Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        exact div_le_div_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
    have hell_top : Tendsto (fun n : ℕ => (ell n : ℝ)) atTop atTop := by
      have hsub : Tendsto (fun x : ℝ => Real.sqrt x - 1) atTop atTop :=
        Real.tendsto_sqrt_atTop.atTop_add tendsto_const_nhds
      refine Filter.tendsto_atTop_mono (fun n => (Nat.sub_one_lt_floor (Real.sqrt (n : ℝ))).le)
        (hsub.comp tendsto_natCast_atTop_atTop)
    have hcos_lim : Tendsto (fun n : ℕ => Real.cos (Real.pi / ((ell n : ℝ) + 1))) atTop (𝓝 1) := by
      have harg : Tendsto (fun n : ℕ => Real.pi / ((ell n : ℝ) + 1)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ => ((ell n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (hell_top.atTop_add tendsto_const_nhds)
        simpa [div_eq_mul_inv] using hinv.const_mul Real.pi
      have h0 := (Real.continuous_cos.tendsto 0).comp harg
      rw [Real.cos_zero] at h0
      exact h0.congr fun _ => rfl
    have hlower_lim : Tendsto (fun n : ℕ =>
        2 * Real.cos (Real.pi / ((ell n : ℝ) + 1)) *
          Real.sqrt (((j0 n : ℝ) / (n : ℝ) - (ell n : ℝ) / (n : ℝ)) * (1 - (j0 n : ℝ) / (n : ℝ))))
        atTop (𝓝 (2 * Real.sqrt (s * (1 - s)))) := by
      have h1 := ((hj0_lim.sub hell_div_lim).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hj0_lim))
      rw [sub_zero] at h1
      have h2 := (Real.continuous_sqrt.tendsto _).comp h1
      have h3 := (hcos_lim.const_mul 2).mul h2
      simpa using h3
    have hev1 := hlower_lim.eventually (Ioi_mem_nhds (by linarith : 2 * Real.sqrt (s * (1 - s)) - γ < 2 * Real.sqrt (s * (1 - s))))
    have hev2 := hell_top.eventually (Filter.eventually_ge_atTop (3 : ℝ))
    have hev3 := (hj0_lim.sub hell_div_lim).eventually (Ioi_mem_nhds (by linarith : s / 2 < s - 0))
    have hev4 := hj0_lim.eventually (Iio_mem_nhds (by linarith : s < 1 / 2))
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (4 / s) + 10), hev1, hev2, hev3, hev4] with n hn hlow hell3 hdiff hj0_lt
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hell2 : 2 ≤ ell n := by
      have : (2 : ℝ) ≤ (ell n : ℝ) := by linarith
      exact_mod_cast this
    have hj0_le_half : (j0 n : ℝ) ≤ (n : ℝ) / 2 := by
      have := (div_lt_iff₀ hn_pos).mp hj0_lt; linarith
    have hj0_le_n : j0 n + 1 ≤ n := by
      have : (j0 n : ℝ) + 1 ≤ (n : ℝ) := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        linarith
      exact_mod_cast this
    have hell_le_j0 : ell n + 2 ≤ j0 n := by
      have h1 : (n : ℝ) * (s / 2) < (j0 n : ℝ) - (ell n : ℝ) := by
        have := (lt_div_iff₀ hn_pos).mp (by rwa [← sub_div] at hdiff)
        linarith
      have h2 : 4 / s ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (4 / s) ≤ n))
      have h3 : (2 : ℝ) ≤ (n : ℝ) * (s / 2) := by
        have := mul_le_mul_of_nonneg_right h2 hs0.le
        rw [div_mul_cancel₀ _ hs0.ne'] at this; linarith
      have h4 : (ell n : ℝ) + 2 < (j0 n : ℝ) := by linarith
      have h5 : ell n + 2 < j0 n := by exact_mod_cast h4
      omega
    refine ⟨hn1, hell2, hell_le_j0, hj0_le_n, hj0_le_half, fun j hj_lo hj_hi => ?_⟩
    -- On [jStart n, j0 n], (j+1)*(n-j) ≥ (jStart n)*(n - j0 n) = n^2 * (j0/n - ell/n) * (1 - j0/n)
    have hprod_ge : ((j0 n : ℝ) / (n : ℝ) - (ell n : ℝ) / (n : ℝ)) * (1 - (j0 n : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2 ≤
        ((j + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) := by
      have hj_le_n : j ≤ n := by omega
      have hjs_eq : (jStart n : ℝ) = (j0 n : ℝ) - (ell n : ℝ) := by
        dsimp only [jStart]; exact Nat.cast_sub (by omega)
      have h1 : (j0 n : ℝ) - (ell n : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
        rw [← hjs_eq]; push_cast; linarith [Nat.cast_le (α := ℝ).mpr hj_lo]
      have h2 : (n : ℝ) - (j0 n : ℝ) ≤ ((n - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub hj_le_n]; linarith [Nat.cast_le (α := ℝ).mpr hj_hi]
      have h1_nn : 0 ≤ (j0 n : ℝ) - (ell n : ℝ) := by
        have : (ell n : ℝ) ≤ (j0 n : ℝ) := by exact_mod_cast (by omega : ell n ≤ j0 n)
        linarith
      have h2_nn : 0 ≤ (n : ℝ) - (j0 n : ℝ) := by linarith
      have hmul := mul_le_mul h1 h2 h2_nn (by positivity)
      have hlhs : ((j0 n : ℝ) / (n : ℝ) - (ell n : ℝ) / (n : ℝ)) * (1 - (j0 n : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2 =
          ((j0 n : ℝ) - (ell n : ℝ)) * ((n : ℝ) - (j0 n : ℝ)) := by field_simp [hn_pos.ne']
      linarith
    have hrt_ge : (n : ℝ) * Real.sqrt (((j0 n : ℝ) / (n : ℝ) - (ell n : ℝ) / (n : ℝ)) * (1 - (j0 n : ℝ) / (n : ℝ))) ≤
        Real.sqrt (((j + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ)) := by
      have h1 : (n : ℝ) * Real.sqrt (((j0 n : ℝ) / (n : ℝ) - (ell n : ℝ) / (n : ℝ)) * (1 - (j0 n : ℝ) / (n : ℝ))) =
          Real.sqrt (((j0 n : ℝ) / (n : ℝ) - (ell n : ℝ) / (n : ℝ)) * (1 - (j0 n : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2) := by
        have hnn1 : 0 ≤ ((j0 n : ℝ) / (n : ℝ) - (ell n : ℝ) / (n : ℝ)) * (1 - (j0 n : ℝ) / (n : ℝ)) := by
          have : (ell n : ℝ) ≤ (j0 n : ℝ) := by exact_mod_cast (by omega : ell n ≤ j0 n)
          have h1 : 0 ≤ (j0 n : ℝ) / (n : ℝ) - (ell n : ℝ) / (n : ℝ) := by rw [← sub_div]; exact div_nonneg (by linarith) hn_pos.le
          have h2 : 0 ≤ 1 - (j0 n : ℝ) / (n : ℝ) := by linarith
          exact mul_nonneg h1 h2
        conv_rhs => rw [Real.sqrt_mul hnn1, Real.sqrt_sq hn_pos.le]
        ring
      rw [h1]; exact Real.sqrt_le_sqrt hprod_ge
    have hcos_nn : 0 ≤ Real.cos (Real.pi / ((ell n : ℝ) + 1)) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · linarith [Real.pi_pos, div_pos Real.pi_pos (by positivity : (0 : ℝ) < (ell n : ℝ) + 1)]
      · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    have hmul1 := mul_le_mul_of_nonneg_left hrt_ge (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hcos_nn)
    have hmul2 := mul_le_mul_of_nonneg_left hlow.le hn_pos.le
    have hrew : 2 * Real.cos (Real.pi / ((ell n : ℝ) + 1)) *
        ((n : ℝ) * Real.sqrt (((j0 n : ℝ) / (n : ℝ) - (ell n : ℝ) / (n : ℝ)) * (1 - (j0 n : ℝ) / (n : ℝ)))) =
        (n : ℝ) * (2 * Real.cos (Real.pi / ((ell n : ℝ) + 1)) *
          Real.sqrt (((j0 n : ℝ) / (n : ℝ) - (ell n : ℝ) / (n : ℝ)) * (1 - (j0 n : ℝ) / (n : ℝ)))) := by ring
    linarith
  -- Now construct the polynomial P for every n satisfying hev_band and derive the lower bound on F_min n (M_n n r) z
  let B_n : ℕ → ℝ := fun n =>
    (n : ℝ) * v * ((ell n : ℝ) ^ 2) * ((n : ℝ) + 1) * (1 + l) ^ (2 * n) * l ^ (-2 * (j0 n : ℝ)) *
      Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ))) * ρ_z ^ ((n : ℝ) * v)
  have hB_pos : ∀ n : ℕ, 1 ≤ n → 2 ≤ ell n → 0 < B_n n := fun n hn hell => by
    dsimp only [B_n]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hell_pos : (0 : ℝ) < ell n := Nat.cast_pos.mpr (by omega)
    positivity
  have hF_min_lb : ∀ᶠ n : ℕ in atTop,
      (1 / 8) * γ * (n : ℝ) * (M_n n (rRate b) : ℝ) / B_n n ≤ F_min n (M_n n (rRate b)) (zParam b) := by
    -- Also need diagonal term P(0) ≤ (1/2) * γ * n * (3/4) * M_n n r eventually!
    have hdiag_small : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) * v * ((ell n : ℝ) ^ 2) * Real.exp ((n : ℝ) * h (s)) ≤
          (1 / 4) * γ * (n : ℝ) * (M_n n (rRate b) : ℝ) := by
      have hgap_r : 0 < rRate b - h s := by linarith
      have hlim : Tendsto (fun x : ℝ => 4 * v * x * Real.exp (-x * (rRate b - h s)) / γ) atTop (𝓝 0) := by
        have h1 : Tendsto (fun y : ℝ => y * Real.exp (-y)) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h2 := (h1.comp (Tendsto.atTop_mul_const hgap_r tendsto_id)).const_mul (4 * v / (γ * (rRate b - h s)))
        rw [mul_zero] at h2
        refine h2.congr fun x => ?_
        dsimp only [Function.comp_def, id_eq]
        rw [show -(x * (rRate b - h s)) = -x * (rRate b - h s) by ring]
        field_simp [hγ.ne', hgap_r.ne']
      have hev := (hlim.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (Iio_mem_nhds one_pos)
      filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn h1
      dsimp only [Function.comp_def] at hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h1
      have hell_sq : (ell n : ℝ) ^ 2 ≤ (n : ℝ) := by
        dsimp only [ell]
        have := Nat.floor_le (Real.sqrt_nonneg (n : ℝ))
        calc (Nat.floor (Real.sqrt (n : ℝ)) : ℝ) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
          _ = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hM_ge : Real.exp ((n : ℝ) * rRate b) ≤ (M_n n (rRate b) : ℝ) := Nat.le_ceil _
      have hmul := mul_le_mul_of_nonneg_right hn.le (Real.exp_pos ((n : ℝ) * rRate b)).le
      rw [div_mul_eq_mul_div, div_le_iff₀ hγ] at hmul
      have hexp_comb : Real.exp (-(n : ℝ) * (rRate b - h s)) * Real.exp ((n : ℝ) * rRate b) =
          Real.exp ((n : ℝ) * h s) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul2 : 4 * v * (n : ℝ) * Real.exp ((n : ℝ) * h s) ≤ γ * Real.exp ((n : ℝ) * rRate b) := by
        calc 4 * v * (n : ℝ) * Real.exp ((n : ℝ) * h s)
            = 4 * v * (n : ℝ) * (Real.exp (-(n : ℝ) * (rRate b - h s)) * Real.exp ((n : ℝ) * rRate b)) := by rw [hexp_comb]
          _ = 4 * v * (n : ℝ) * Real.exp (-(n : ℝ) * (rRate b - h s)) * Real.exp ((n : ℝ) * rRate b) := by ring
          _ ≤ 1 * Real.exp ((n : ℝ) * rRate b) * γ := hmul
          _ = γ * Real.exp ((n : ℝ) * rRate b) := by ring
      have hmul3 : (n : ℝ) * v * (ell n : ℝ) ^ 2 * Real.exp ((n : ℝ) * h s) ≤
          (n : ℝ) * v * (n : ℝ) * Real.exp ((n : ℝ) * h s) := by
        have hpos_e : 0 ≤ (n : ℝ) * v * Real.exp ((n : ℝ) * h s) := by positivity
        nlinarith
      have hmul4 : (n : ℝ) * (4 * v * (n : ℝ) * Real.exp ((n : ℝ) * h s)) ≤ (n : ℝ) * (γ * (M_n n (rRate b) : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_trans hmul2 (mul_le_mul_of_nonneg_left hM_ge hγ.le)) hn_pos.le
      linarith
    filter_upwards [hev_band, hdiag_small] with n ⟨hn1, hell2, hell_le_j0, hj0_le_n, hj0_le_half, hspec⟩ hdiag
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hM_pos : (0 : ℝ) < M_n n (rRate b) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    -- Define sine weights α_j on [jStart n + 1, j0 n]
    let α : ℕ → ℝ := fun j =>
      if jStart n + 1 ≤ j ∧ j ≤ j0 n then
        Real.sin (Real.pi * ((j - jStart n : ℕ) : ℝ) / ((ell n : ℝ) + 1))
      else 0
    have hα_nn : ∀ j, 0 ≤ α j := by
      intro j; dsimp only [α]; split_ifs with hj
      · apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        have hle : ((j - jStart n : ℕ) : ℝ) ≤ (ell n : ℝ) + 1 := by
          have : j - jStart n ≤ ell n + 1 := by dsimp only [jStart] at hj ⊢; omega
          exact_mod_cast this
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (ell n : ℝ) + 1)]
        nlinarith [Real.pi_pos]
      · exact le_refl 0
    have hα_le1 : ∀ j, α j ≤ 1 := fun j => by
      dsimp only [α]; split_ifs
      · exact Real.sin_le_one _
      · norm_num
    -- ‖α‖_2^2 = ∑_{j=0}^n α_j^2 ≥ 1/2 (pick k₀ = (ell n + 1) / 2, where π/3 ≤ arg ≤ 2π/3 so sin ≥ √3/2)
    have hα_sq_ge : (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.range (n + 1), (α j) ^ 2 := by
      let k₀ := (ell n + 1) / 2
      have hk0_ge1 : 1 ≤ k₀ := by dsimp only [k₀]; omega
      have hk0_le : k₀ ≤ ell n := by dsimp only [k₀]; omega
      let j₁ := jStart n + k₀
      have hj1_mem : j₁ ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by dsimp only [j₁, jStart]; omega)
      have hj1_in : jStart n + 1 ≤ j₁ ∧ j₁ ≤ j0 n := by dsimp only [j₁, jStart]; omega
      have harg_lo : Real.pi / 4 ≤ Real.pi * ((j₁ - jStart n : ℕ) : ℝ) / ((ell n : ℝ) + 1) := by
        have hsub : j₁ - jStart n = k₀ := by dsimp only [j₁]; omega
        rw [hsub]
        have h4k : (ell n : ℝ) + 1 ≤ 4 * (k₀ : ℝ) := by
          have : ell n + 1 ≤ 4 * k₀ := by dsimp only [k₀]; omega
          exact_mod_cast this
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [Real.pi_pos]
      have harg_hi : Real.pi * ((j₁ - jStart n : ℕ) : ℝ) / ((ell n : ℝ) + 1) ≤ 3 * Real.pi / 4 := by
        have hsub : j₁ - jStart n = k₀ := by dsimp only [j₁]; omega
        rw [hsub]
        have h4k : 4 * (k₀ : ℝ) ≤ 3 * ((ell n : ℝ) + 1) := by
          have : 4 * k₀ ≤ 3 * (ell n + 1) := by dsimp only [k₀]; omega
          exact_mod_cast this
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos]
      have hsin_ge : Real.sqrt 2 / 2 ≤ α j₁ := by
        dsimp only [α]; rw [if_pos hj1_in]
        -- sin x ≥ √2 / 2 on [π/4, 3π/4]
        set θ := Real.pi * ((j₁ - jStart n : ℕ) : ℝ) / ((ell n : ℝ) + 1)
        rcases le_total θ (Real.pi / 2) with hle | hge
        · rw [← Real.sin_pi_div_four]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle harg_lo
        · rw [← Real.sin_pi_sub θ, ← Real.sin_pi_div_four]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
      have hsq : (1 / 2 : ℝ) ≤ (α j₁) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 2) hsin_ge 2
        have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        linarith
      exact le_trans hsq (Finset.single_le_sum (fun _ _ => sq_nonneg _) hj1_mem)
    -- Normalized Krawtchouk and band polynomial G(i) and P(i) = (nv - i) G(i)^2
    let Khat : ℕ → ℕ → ℝ := fun j i => krawtchouk n j i / Real.sqrt (Nat.choose n j : ℝ)
    let G : ℕ → ℝ := fun i => ∑ j ∈ Finset.range (n + 1), α j * Khat j i
    let P : ℕ → ℝ := fun i => ((n : ℝ) * v - (i : ℝ)) * (G i) ^ 2
    -- Spectral gap: ((n * v - i) - γ * n) * G(i) = ∑_{j=0}^n δ_j * Khat j i with δ_j ≥ 0!
    let cAdj : ℕ → ℝ := fun j => Real.sqrt (((j + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ))
    let δ : ℕ → ℝ := fun j =>
      (1 / 2) * ((if 1 ≤ j then cAdj (j - 1) * α (j - 1) else 0) +
                 (if j < n then cAdj j * α (j + 1) else 0) -
                 (n : ℝ) * (1 - 2 * v + 2 * γ) * α j)
    have hδ_nn : ∀ j ∈ Finset.range (n + 1), 0 ≤ δ j := by
      intro j hj
      dsimp only [δ]
      by_cases hin : jStart n + 1 ≤ j ∧ j ≤ j0 n
      · have hj1 : 1 ≤ j := by omega
        have hjn : j < n := by omega
        rw [if_pos hj1, if_pos hjn]
        -- Sine sum identity: α (j - 1) + α (j + 1) = 2 * cos(π / (ell n + 1)) * α j
        have hsine : α (j - 1) + α (j + 1) = 2 * Real.cos (Real.pi / ((ell n : ℝ) + 1)) * α j := by
          set k := j - jStart n
          set ω := Real.pi / ((ell n : ℝ) + 1)
          have hk1 : 1 ≤ k := by omega
          have hk_le : k ≤ ell n := by dsimp only [k, jStart] at hin ⊢; omega
          have hαj : α j = Real.sin ((k : ℝ) * ω) := by
            dsimp only [α]; rw [if_pos hin]; congr 1; dsimp only [k, ω]; ring
          have hα_prev : α (j - 1) = Real.sin (((k : ℝ) - 1) * ω) := by
            dsimp only [α]
            by_cases h1 : jStart n + 1 ≤ j - 1 ∧ j - 1 ≤ j0 n
            · rw [if_pos h1]
              have hsub : ((j - 1 - jStart n : ℕ) : ℝ) = (k : ℝ) - 1 := by
                have : j - 1 - jStart n = k - 1 := by omega
                rw [this, Nat.cast_sub hk1]; simp
              rw [hsub]; congr 1; dsimp only [ω]; ring
            · rw [if_neg h1]
              have hk_eq1 : k = 1 := by omega
              rw [hk_eq1]; simp
          have hα_next : α (j + 1) = Real.sin (((k : ℝ) + 1) * ω) := by
            dsimp only [α]
            by_cases h1 : jStart n + 1 ≤ j + 1 ∧ j + 1 ≤ j0 n
            · rw [if_pos h1]
              have hadd : ((j + 1 - jStart n : ℕ) : ℝ) = (k : ℝ) + 1 := by
                have : j + 1 - jStart n = k + 1 := by omega
                rw [this]; push_cast; ring
              rw [hadd]; congr 1; dsimp only [ω]; ring
            · rw [if_neg h1]
              have hk_eq : k = ell n := by dsimp only [k, jStart] at hin h1 ⊢; omega
              rw [hk_eq]
              have harg : (((ell n : ℝ) + 1) * ω) = Real.pi := by
                dsimp only [ω]; field_simp [(by positivity : (ell n : ℝ) + 1 ≠ 0)]
              rw [harg, Real.sin_pi]
          rw [hαj, hα_prev, hα_next]
          rw [sub_mul, one_mul, add_mul, one_mul, Real.sin_sub, Real.sin_add]; ring
        have hc1 : (n : ℝ) * (2 * Real.sqrt (s * (1 - s)) - γ) ≤
            2 * Real.cos (Real.pi / ((ell n : ℝ) + 1)) * cAdj (j - 1) :=
          hspec (j - 1) (by omega) (by omega)
        have hc2 : (n : ℝ) * (2 * Real.sqrt (s * (1 - s)) - γ) ≤
            2 * Real.cos (Real.pi / ((ell n : ℝ) + 1)) * cAdj j :=
          hspec j (by omega) (by omega)
        -- cAdj (j - 1) * α (j - 1) + cAdj j * α (j + 1) ≥ min * (α (j - 1) + α (j + 1)) = min * 2 cos * α j
        have hcos_pos : 0 < Real.cos (Real.pi / ((ell n : ℝ) + 1)) := by
          apply Real.cos_pos_of_mem_Ioo
          constructor
          · linarith [Real.pi_pos, div_pos Real.pi_pos (by positivity : (0 : ℝ) < (ell n : ℝ) + 1)]
          · exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith [show (2 : ℝ) ≤ ell n by exact_mod_cast hell2])
        have hc_lb1 : (n : ℝ) * (2 * Real.sqrt (s * (1 - s)) - γ) / (2 * Real.cos (Real.pi / ((ell n : ℝ) + 1))) ≤ cAdj (j - 1) :=
          (div_le_iff₀' (by positivity)).mpr hc1
        have hc_lb2 : (n : ℝ) * (2 * Real.sqrt (s * (1 - s)) - γ) / (2 * Real.cos (Real.pi / ((ell n : ℝ) + 1))) ≤ cAdj j :=
          (div_le_iff₀' (by positivity)).mpr hc2
        have hsum_ge : (n : ℝ) * (2 * Real.sqrt (s * (1 - s)) - γ) * α j ≤
            cAdj (j - 1) * α (j - 1) + cAdj j * α (j + 1) := by
          have h1 := mul_le_mul_of_nonneg_right hc_lb1 (hα_nn (j - 1))
          have h2 := mul_le_mul_of_nonneg_right hc_lb2 (hα_nn (j + 1))
          have hcomb : (n : ℝ) * (2 * Real.sqrt (s * (1 - s)) - γ) / (2 * Real.cos (Real.pi / ((ell n : ℝ) + 1))) *
              (α (j - 1) + α (j + 1)) = (n : ℝ) * (2 * Real.sqrt (s * (1 - s)) - γ) * α j := by
            rw [hsine]; field_simp [hcos_pos.ne']
          linarith
        have hgap_ge : (n : ℝ) * (1 - 2 * v + 2 * γ) * α j ≤ (n : ℝ) * (2 * Real.sqrt (s * (1 - s)) - γ) * α j := by
          have : 1 - 2 * v + 2 * γ ≤ 2 * Real.sqrt (s * (1 - s)) - γ := by dsimp only [γ]; linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hn_pos.le) (hα_nn j)
        linarith
      · have hα0 : α j = 0 := by dsimp only [α]; rw [if_neg hin]
        rw [hα0, mul_zero, sub_zero]
        apply mul_nonneg (by norm_num)
        apply add_nonneg
        · split_ifs
          · exact mul_nonneg (Real.sqrt_nonneg _) (hα_nn _)
          · exact le_refl 0
        · split_ifs
          · exact mul_nonneg (Real.sqrt_nonneg _) (hα_nn _)
          · exact le_refl 0
    -- Verify the expansion identity: ((n * v - i) - γ * n) * G i = ∑_{j=0}^n δ j * Khat j i
    have hH_eq : ∀ i ≤ n, (((n : ℝ) * v - (i : ℝ)) - γ * (n : ℝ)) * G i =
        ∑ j ∈ Finset.range (n + 1), δ j * Khat j i := by
      intro i hi
      -- First show (n - 2 i) * G i = ∑ j ∈ range (n + 1), ((if 1 ≤ j then cAdj (j - 1) * α (j - 1) else 0) + (if j < n then cAdj j * α (j + 1) else 0)) * Khat j i
      have hshift : ((n : ℝ) - 2 * (i : ℝ)) * G i =
          ∑ j ∈ Finset.range (n + 1),
            ((if 1 ≤ j then cAdj (j - 1) * α (j - 1) else 0) +
             (if j < n then cAdj j * α (j + 1) else 0)) * Khat j i := by
        dsimp only [G]
        rw [Finset.mul_sum]
        have hstep : ∀ j ∈ Finset.range (n + 1),
            ((n : ℝ) - 2 * (i : ℝ)) * (α j * Khat j i) =
            (if 1 ≤ j then α j * cAdj (j - 1) * Khat (j - 1) i else 0) +
            (if j < n then α j * cAdj j * Khat (j + 1) i else 0) := by
          intro j hj
          have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hch_pos : 0 < (Nat.choose n j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj_le)
          have hrec := krawtchouk_recurrence hi hj_le
          dsimp only [Khat]
          rw [mul_left_comm, ← mul_div_assoc, hrec, add_div, mul_add]
          congr 1
          · split_ifs with hj1
            · have hch_prev : 0 < (Nat.choose n (j - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
              have hnat : j * Nat.choose n j = (n - (j - 1)) * Nat.choose n (j - 1) := by
                have := Nat.choose_succ_right_eq n (j - 1)
                have hj' : j - 1 + 1 = j := by omega
                rw [hj'] at this; linarith
              have hreal : (j : ℝ) * (Nat.choose n j : ℝ) = ((n - (j - 1) : ℕ) : ℝ) * (Nat.choose n (j - 1) : ℝ) := by
                exact_mod_cast hnat
              have hsub_eq : n - j + 1 = n - (j - 1) := by omega
              have hadd_eq : j - 1 + 1 = j := by omega
              rw [hsub_eq]
              dsimp only [cAdj]; rw [hadd_eq]
              have hratio : ((n - (j - 1) : ℕ) : ℝ) / Real.sqrt (Nat.choose n j : ℝ) =
                  Real.sqrt ((j : ℝ) * ((n - (j - 1) : ℕ) : ℝ)) / Real.sqrt (Nat.choose n (j - 1) : ℝ) := by
                rw [div_eq_div_iff (Real.sqrt_pos.mpr hch_pos).ne' (Real.sqrt_pos.mpr hch_prev).ne']
                have hsq_l : (((n - (j - 1) : ℕ) : ℝ) * Real.sqrt (Nat.choose n (j - 1) : ℝ)) ^ 2 =
                    (Real.sqrt ((j : ℝ) * ((n - (j - 1) : ℕ) : ℝ)) * Real.sqrt (Nat.choose n j : ℝ)) ^ 2 := by
                  rw [mul_pow, mul_pow, Real.sq_sqrt hch_prev.le, Real.sq_sqrt (by positivity),
                    Real.sq_sqrt hch_pos.le]
                  linear_combination ((n - (j - 1) : ℕ) : ℝ) * hreal.symm
                exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq_l
              rw [mul_div_right_comm, hratio]; ring
            · simp
          · split_ifs with hjn
            · have hch_next : 0 < (Nat.choose n (j + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
              have hnat : (j + 1) * Nat.choose n (j + 1) = (n - j) * Nat.choose n j := by
                have := Nat.choose_succ_right_eq n j; linarith
              have hreal : ((j + 1 : ℕ) : ℝ) * (Nat.choose n (j + 1) : ℝ) = ((n - j : ℕ) : ℝ) * (Nat.choose n j : ℝ) := by
                exact_mod_cast hnat
              dsimp only [cAdj]
              have hratio : ((j + 1 : ℕ) : ℝ) / Real.sqrt (Nat.choose n j : ℝ) =
                  Real.sqrt (((j + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ)) / Real.sqrt (Nat.choose n (j + 1) : ℝ) := by
                rw [div_eq_div_iff (Real.sqrt_pos.mpr hch_pos).ne' (Real.sqrt_pos.mpr hch_next).ne']
                have hsq_l : (((j + 1 : ℕ) : ℝ) * Real.sqrt (Nat.choose n (j + 1) : ℝ)) ^ 2 =
                    (Real.sqrt (((j + 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ)) * Real.sqrt (Nat.choose n j : ℝ)) ^ 2 := by
                  rw [mul_pow, mul_pow, Real.sq_sqrt hch_next.le, Real.sq_sqrt (by positivity),
                    Real.sq_sqrt hch_pos.le]
                  linear_combination ((j + 1 : ℕ) : ℝ) * hreal
                exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq_l
              rw [mul_div_right_comm, hratio]; ring
            · simp
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        -- Reindex both sums: j ↦ j - 1 in first, j ↦ j + 1 in second!
        have hs1 : ∑ j ∈ Finset.range (n + 1), (if 1 ≤ j then α j * cAdj (j - 1) * Khat (j - 1) i else 0) =
            ∑ j ∈ Finset.range (n + 1), (if j < n then cAdj j * α (j + 1) else 0) * Khat j i := by
          simp_rw [ite_mul, zero_mul]
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
          · intro j hj
            obtain ⟨hjr, hj1⟩ := Finset.mem_filter.mp hj
            rw [Finset.mem_range] at hjr
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
          · intro j₁ hj₁ j₂ hj₂ heq
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            omega
          · intro k hk
            obtain ⟨hkr, hkn⟩ := Finset.mem_filter.mp hk
            refine ⟨k + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
          · intro j hj
            have hj1 := (Finset.mem_filter.mp hj).2
            have hjj : j - 1 + 1 = j := by omega
            rw [hjj]; ring
        have hs2 : ∑ j ∈ Finset.range (n + 1), (if j < n then α j * cAdj j * Khat (j + 1) i else 0) =
            ∑ j ∈ Finset.range (n + 1), (if 1 ≤ j then cAdj (j - 1) * α (j - 1) else 0) * Khat j i := by
          simp_rw [ite_mul, zero_mul]
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj
            obtain ⟨_, hjn⟩ := Finset.mem_filter.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
          · intro j₁ _ j₂ _ heq; omega
          · intro k hk
            obtain ⟨hkr, hk1⟩ := Finset.mem_filter.mp hk
            rw [Finset.mem_range] at hkr
            refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
          · intro j _; rw [Nat.add_sub_cancel]; ring
        rw [hs1, hs2, add_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hcomb : (((n : ℝ) * v - (i : ℝ)) - γ * (n : ℝ)) * G i =
          (1 / 2) * (((n : ℝ) - 2 * (i : ℝ)) * G i - (n : ℝ) * (1 - 2 * v + 2 * γ) * G i) := by ring
      rw [hcomb, hshift]
      dsimp only [G, δ]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    -- Positive semidefiniteness on ANY code C : Fin (M_n n r) → (Fin n → Fin 2):
    -- ∑ a, ∑ b, P (d_H (C a) (C b)) ≥ (1/2) * γ * n * M^2
    have hP_code_lb : ∀ C : Fin (M_n n (rRate b)) → (Fin n → Fin 2),
        (1 / 2) * γ * (n : ℝ) * (M_n n (rRate b) : ℝ) ^ 2 ≤
          ∑ a : Fin (M_n n (rRate b)), ∑ b' : Fin (M_n n (rRate b)), P (hammingDist (C a) (C b')) := by
      intro C
      -- Write P(d) = γ n G(d)^2 + H(d) G(d) where both G and H have nonnegative Walsh coefficients!
      let gW : Finset (Fin n) → ℝ := fun S => α S.card / Real.sqrt (Nat.choose n S.card : ℝ)
      let hW : Finset (Fin n) → ℝ := fun S => δ S.card / Real.sqrt (Nat.choose n S.card : ℝ)
      have hgW_nn : ∀ S : Finset (Fin n), 0 ≤ gW S := fun S => div_nonneg (hα_nn _) (Real.sqrt_nonneg _)
      have hhW_nn : ∀ S : Finset (Fin n), 0 ≤ hW S := fun S =>
        div_nonneg (hδ_nn S.card (Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))))
          (Real.sqrt_nonneg _)
      have hG_walsh : ∀ y : Fin n → Fin 2, G (hammingWeight y) = ∑ S : Finset (Fin n), gW S * walshChar S y := by
        intro y
        have hfib : ∑ S : Finset (Fin n), gW S * walshChar S y =
            ∑ j ∈ Finset.range (n + 1), ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, gW S * walshChar S y := by
          symm
          have h1 := Finset.sum_fiberwise_of_maps_to
            (s := (Finset.univ : Finset (Finset (Fin n))))
            (g := fun S : Finset (Fin n) => S.card)
            (t := Finset.range (n + 1))
            (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))
            (fun S => gW S * walshChar S y)
          rw [← h1]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1; ext S; simp [Finset.mem_powersetCard]
        rw [hfib]
        dsimp only [G, Khat]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hconst : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, gW S * walshChar S y =
            (α j / Real.sqrt (Nat.choose n j : ℝ)) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, walshChar S y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => by
            dsimp only [gW]; rw [(Finset.mem_powersetCard.mp hS).2]
        rw [hconst, sum_walshChar_eq_krawtchouk j y]; ring
      have hH_walsh : ∀ y : Fin n → Fin 2,
          (((n : ℝ) * v - (hammingWeight y : ℝ)) - γ * (n : ℝ)) * G (hammingWeight y) =
          ∑ S : Finset (Fin n), hW S * walshChar S y := by
        intro y
        have hwt_le : hammingWeight y ≤ n := by
          unfold hammingWeight; simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun k => y k = 1)
        rw [hH_eq (hammingWeight y) hwt_le]
        have hfib : ∑ S : Finset (Fin n), hW S * walshChar S y =
            ∑ j ∈ Finset.range (n + 1), ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, hW S * walshChar S y := by
          symm
          have h1 := Finset.sum_fiberwise_of_maps_to
            (s := (Finset.univ : Finset (Finset (Fin n))))
            (g := fun S : Finset (Fin n) => S.card)
            (t := Finset.range (n + 1))
            (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))
            (fun S => hW S * walshChar S y)
          rw [← h1]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1; ext S; simp [Finset.mem_powersetCard]
        rw [hfib]
        dsimp only [Khat]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hconst : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, hW S * walshChar S y =
            (δ j / Real.sqrt (Nat.choose n j : ℝ)) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, walshChar S y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => by
            dsimp only [hW]; rw [(Finset.mem_powersetCard.mp hS).2]
        rw [hconst, sum_walshChar_eq_krawtchouk j y]; ring
      -- Split P(d) = γ n G(d)^2 + (((n v - d) - γ n) G(d)) * G(d)
      have hsplit : ∀ a b' : Fin (M_n n (rRate b)),
          P (hammingDist (C a) (C b')) =
          γ * (n : ℝ) * (G (hammingWeight (xor2 (C a) (C b')))) ^ 2 +
          ((((n : ℝ) * v - (hammingWeight (xor2 (C a) (C b')) : ℝ)) - γ * (n : ℝ)) *
            G (hammingWeight (xor2 (C a) (C b')))) * G (hammingWeight (xor2 (C a) (C b'))) := by
        intro a b'; rw [hammingWeight_xor2]; dsimp only [P]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hswap : ∀ f : Fin (M_n n (rRate b)) → Fin (M_n n (rRate b)) → Finset (Fin n) → Finset (Fin n) → ℝ,
          (∑ a, ∑ b', ∑ S, ∑ T, f a b' S T) = ∑ S, ∑ T, ∑ a, ∑ b', f a b' S T := by
        intro f
        calc ∑ a, ∑ b', ∑ S, ∑ T, f a b' S T
            = ∑ a, ∑ S, ∑ b', ∑ T, f a b' S T := Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ S, ∑ a, ∑ b', ∑ T, f a b' S T := Finset.sum_comm
          _ = ∑ S, ∑ a, ∑ T, ∑ b', f a b' S T := Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ S, ∑ T, ∑ a, ∑ b', f a b' S T := Finset.sum_congr rfl fun S _ => Finset.sum_comm
      -- Second sum ≥ 0
      have hpart2_nn : 0 ≤ ∑ a : Fin (M_n n (rRate b)), ∑ b' : Fin (M_n n (rRate b)),
          ((((n : ℝ) * v - (hammingWeight (xor2 (C a) (C b')) : ℝ)) - γ * (n : ℝ)) *
            G (hammingWeight (xor2 (C a) (C b')))) * G (hammingWeight (xor2 (C a) (C b'))) := by
        have hrew : ∀ a b',
            ((((n : ℝ) * v - (hammingWeight (xor2 (C a) (C b')) : ℝ)) - γ * (n : ℝ)) *
              G (hammingWeight (xor2 (C a) (C b')))) * G (hammingWeight (xor2 (C a) (C b'))) =
            ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
              (hW S * gW T) * walshChar (symmDiff S T) (xor2 (C a) (C b')) := by
          intro a b'
          rw [hH_walsh, hG_walsh, Finset.sum_mul]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => by rw [← walshChar_mul]; ring
        simp_rw [hrew]
        rw [hswap]
        refine Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun T _ => ?_
        simp_rw [← Finset.mul_sum]
        exact mul_nonneg (mul_nonneg (hhW_nn S) (hgW_nn T)) (walshChar_sum_code_nonneg (symmDiff S T) C)
      -- First sum ≥ γ n (∑_j α_j^2) M^2 ≥ (1/2) γ n M^2
      have hpart1_lb : (1 / 2) * γ * (n : ℝ) * (M_n n (rRate b) : ℝ) ^ 2 ≤
          ∑ a : Fin (M_n n (rRate b)), ∑ b' : Fin (M_n n (rRate b)),
            γ * (n : ℝ) * (G (hammingWeight (xor2 (C a) (C b')))) ^ 2 := by
        simp_rw [← Finset.mul_sum]
        have hGsq_lb : (1 / 2 : ℝ) * (M_n n (rRate b) : ℝ) ^ 2 ≤
            ∑ a : Fin (M_n n (rRate b)), ∑ b' : Fin (M_n n (rRate b)),
              (G (hammingWeight (xor2 (C a) (C b')))) ^ 2 := by
          have hrew : ∀ a b',
              (G (hammingWeight (xor2 (C a) (C b')))) ^ 2 =
              ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
                (gW S * gW T) * walshChar (symmDiff S T) (xor2 (C a) (C b')) := by
            intro a b'
            rw [sq, hG_walsh, Finset.sum_mul]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ => by rw [← walshChar_mul]; ring
          simp_rw [hrew]
          rw [hswap]
          have hdiag_le : ∑ S : Finset (Fin n), (gW S) ^ 2 * (M_n n (rRate b) : ℝ) ^ 2 ≤
              ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
                ∑ a : Fin (M_n n (rRate b)), ∑ b' : Fin (M_n n (rRate b)),
                  (gW S * gW T) * walshChar (symmDiff S T) (xor2 (C a) (C b')) := by
            refine Finset.sum_le_sum fun S _ => ?_
            have hT_eq : (gW S) ^ 2 * (M_n n (rRate b) : ℝ) ^ 2 =
                ∑ a : Fin (M_n n (rRate b)), ∑ b' : Fin (M_n n (rRate b)),
                  (gW S * gW S) * walshChar (symmDiff S S) (xor2 (C a) (C b')) := by
              simp only [symmDiff_self, Finset.bot_eq_empty, walshChar_empty, mul_one,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
            rw [hT_eq]
            exact Finset.single_le_sum
              (f := fun T => ∑ a : Fin (M_n n (rRate b)), ∑ b' : Fin (M_n n (rRate b)),
                (gW S * gW T) * walshChar (symmDiff S T) (xor2 (C a) (C b')))
              (fun T _ => by
                simp_rw [← Finset.mul_sum]
                exact mul_nonneg (mul_nonneg (hgW_nn S) (hgW_nn T)) (walshChar_sum_code_nonneg (symmDiff S T) C))
              (Finset.mem_univ S)
          have hnorm_gW : ∑ S : Finset (Fin n), (gW S) ^ 2 = ∑ j ∈ Finset.range (n + 1), (α j) ^ 2 := by
            have hfib : ∑ S : Finset (Fin n), (gW S) ^ 2 =
                ∑ j ∈ Finset.range (n + 1), ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, (gW S) ^ 2 := by
              symm
              have h1 := Finset.sum_fiberwise_of_maps_to
                (s := (Finset.univ : Finset (Finset (Fin n))))
                (g := fun S : Finset (Fin n) => S.card)
                (t := Finset.range (n + 1))
                (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))
                (fun S => (gW S) ^ 2)
              rw [← h1]
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 1; ext S; simp [Finset.mem_powersetCard]
            rw [hfib]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hch_pos : 0 < (Nat.choose n j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj_le)
            have hconst : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, (gW S) ^ 2 =
                (Nat.choose n j : ℝ) * ((α j) ^ 2 / (Nat.choose n j : ℝ)) := by
              have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
                  (gW S) ^ 2 = (α j) ^ 2 / (Nat.choose n j : ℝ) := by
                intro S hS
                dsimp only [gW]; rw [(Finset.mem_powersetCard.mp hS).2, div_pow, Real.sq_sqrt hch_pos.le]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [hconst, mul_div_cancel₀ _ hch_pos.ne']
          rw [← Finset.sum_mul, hnorm_gW] at hdiag_le
          exact le_trans (mul_le_mul_of_nonneg_right hα_sq_ge (sq_nonneg _)) hdiag_le
        have hmul := mul_le_mul_of_nonneg_left hGsq_lb (mul_nonneg hγ.le hn_pos.le)
        linarith
      linarith
    -- Upper bound on diagonal P(0): P(0) ≤ (1/4) * γ * n * M_n n r
    have hP0_ub : P 0 ≤ (1 / 4) * γ * (n : ℝ) * (M_n n (rRate b) : ℝ) := by
      -- G(0) = ∑_{j ∈ band} α j * √(choose n j) ≤ ell n * √(choose n (j0 n))
      have hG0_le : G 0 ≤ (ell n : ℝ) * Real.sqrt (Nat.choose n (j0 n) : ℝ) := by
        dsimp only [G, Khat]
        have hband : Finset.range (n + 1) = (Finset.Icc (jStart n + 1) (j0 n)) ∪
            ((Finset.range (n + 1)) \ (Finset.Icc (jStart n + 1) (j0 n))) := by
          ext j; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc]
          constructor
          · intro hj; by_cases h : jStart n + 1 ≤ j ∧ j ≤ j0 n
            · exact Or.inl h
            · exact Or.inr ⟨hj, h⟩
          · rintro (⟨_, h2⟩ | ⟨hj, _⟩) <;> omega
        rw [hband, Finset.sum_union Finset.disjoint_sdiff]
        have hout : ∑ j ∈ (Finset.range (n + 1)) \ (Finset.Icc (jStart n + 1) (j0 n)),
            α j * (krawtchouk n j 0 / Real.sqrt (Nat.choose n j : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hni : ¬(jStart n + 1 ≤ j ∧ j ≤ j0 n) := by
            simpa [Finset.mem_Icc] using (Finset.mem_sdiff.mp hj).2
          have hα0 : α j = 0 := by dsimp only [α]; rw [if_neg hni]
          rw [hα0, zero_mul]
        rw [hout, add_zero]
        -- On the band, choose n j ≤ choose n (j0 n) since j ≤ j0 n ≤ n / 2
        have hchoose_mono : ∀ j ∈ Finset.Icc (jStart n + 1) (j0 n), Nat.choose n j ≤ Nat.choose n (j0 n) := by
          intro j hj
          have hj_le : j ≤ j0 n := (Finset.mem_Icc.mp hj).2
          have hstep : ∀ k : ℕ, k < j0 n → Nat.choose n k ≤ Nat.choose n (k + 1) := by
            intro k hk
            have hk_half : 2 * k + 1 ≤ n := by
              have : (k : ℝ) + 1 ≤ (j0 n : ℝ) := by exact_mod_cast hk
              have : (2 * k + 1 : ℝ) ≤ (n : ℝ) := by linarith
              exact_mod_cast this
            have h1 := Nat.choose_succ_right_eq n k
            -- (k + 1) * choose n (k + 1) = (n - k) * choose n k, and k + 1 ≤ n - k
            have h2 : k + 1 ≤ n - k := by omega
            have h3 : (k + 1) * Nat.choose n k ≤ (k + 1) * Nat.choose n (k + 1) := by
              calc (k + 1) * Nat.choose n k ≤ (n - k) * Nat.choose n k := Nat.mul_le_mul_right _ h2
                _ = (k + 1) * Nat.choose n (k + 1) := by linarith
            exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos k)
          have haux : ∀ d : ℕ, ∀ k : ℕ, k + d = j0 n → Nat.choose n k ≤ Nat.choose n (j0 n) := by
            intro d; induction d with
            | zero => intro k hk; simp at hk; rw [hk]
            | succ d ih => intro k hk; exact le_trans (hstep k (by omega)) (ih (k + 1) (by omega))
          exact haux (j0 n - j) j (by omega)
        calc ∑ j ∈ Finset.Icc (jStart n + 1) (j0 n), α j * (krawtchouk n j 0 / Real.sqrt (Nat.choose n j : ℝ))
            ≤ ∑ j ∈ Finset.Icc (jStart n + 1) (j0 n), Real.sqrt (Nat.choose n (j0 n) : ℝ) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_le : j ≤ n := by have := (Finset.mem_Icc.mp hj).2; omega
              have hch_pos : 0 < (Nat.choose n j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj_le)
              have hdiv_rt : (Nat.choose n j : ℝ) / Real.sqrt (Nat.choose n j : ℝ) = Real.sqrt (Nat.choose n j : ℝ) := by
                rw [div_eq_iff (Real.sqrt_pos.mpr hch_pos).ne', Real.mul_self_sqrt hch_pos.le]
              rw [krawtchouk_zero, hdiv_rt]
              have hrt_le : Real.sqrt (Nat.choose n j : ℝ) ≤ Real.sqrt (Nat.choose n (j0 n) : ℝ) :=
                Real.sqrt_le_sqrt (Nat.cast_le.mpr (hchoose_mono j hj))
              exact le_trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hα_le1 j)) hrt_le
          _ = (ell n : ℝ) * Real.sqrt (Nat.choose n (j0 n) : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
              congr 1; exact_mod_cast (by dsimp only [jStart]; omega : j0 n + 1 - (jStart n + 1) = ell n)
      have hG0_nn : 0 ≤ G 0 := by
        dsimp only [G, Khat]
        refine Finset.sum_nonneg fun j _ => mul_nonneg (hα_nn j) ?_
        rw [krawtchouk_zero]; exact div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      have hG0_sq : (G 0) ^ 2 ≤ (ell n : ℝ) ^ 2 * Real.exp ((n : ℝ) * h s) := by
        have hch_le : (Nat.choose n (j0 n) : ℝ) ≤ Real.exp ((n : ℝ) * h ((j0 n : ℝ) / (n : ℝ))) :=
          choose_le_exp_entropy hn1 (by omega)
        have hj0_le_s : (j0 n : ℝ) / (n : ℝ) ≤ s := by
          rw [div_le_iff₀ hn_pos, mul_comm]; exact Nat.floor_le (mul_nonneg hn_pos.le hs0.le)
        have hh_le : h ((j0 n : ℝ) / (n : ℝ)) ≤ h s :=
          h_strictMonoOn_half.monotoneOn ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, by linarith⟩ ⟨hs0.le, hs_half.le⟩ hj0_le_s
        have hch_le2 : (Nat.choose n (j0 n) : ℝ) ≤ Real.exp ((n : ℝ) * h s) :=
          le_trans hch_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh_le hn_pos.le))
        calc (G 0) ^ 2 ≤ ((ell n : ℝ) * Real.sqrt (Nat.choose n (j0 n) : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hG0_nn hG0_le 2
          _ = (ell n : ℝ) ^ 2 * (Nat.choose n (j0 n) : ℝ) := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          _ ≤ (ell n : ℝ) ^ 2 * Real.exp ((n : ℝ) * h s) :=
              mul_le_mul_of_nonneg_left hch_le2 (sq_nonneg _)
      dsimp only [P]
      rw [Nat.cast_zero, sub_zero]
      exact le_trans (mul_le_mul_of_nonneg_left hG0_sq (mul_nonneg hn_pos.le hv0.le)) (by linarith)
    -- Upper bound on P(i) for all i ≤ n: P(i) ≤ B_n n * z^i!
    have hPi_ub : ∀ i ≤ n, P i ≤ B_n n * (zParam b) ^ i := by
      intro i hi
      by_cases hiv : (i : ℝ) ≤ (n : ℝ) * v
      · -- Bound |G i| via krawtchouk_cauchy_bound and exp_entropy_div_le_choose
        have hGi_abs : |G i| ≤ (ell n : ℝ) * ((1 - l) ^ i * (1 + l) ^ (n - i) * l ^ (-(j0 n : ℝ))) *
            Real.sqrt ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ)) / 2) := by
          dsimp only [G, Khat]
          have hband : Finset.range (n + 1) = (Finset.Icc (jStart n + 1) (j0 n)) ∪
              ((Finset.range (n + 1)) \ (Finset.Icc (jStart n + 1) (j0 n))) := by
            ext j; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc]
            constructor
            · intro hj; by_cases h : jStart n + 1 ≤ j ∧ j ≤ j0 n
              · exact Or.inl h
              · exact Or.inr ⟨hj, h⟩
            · rintro (⟨_, h2⟩ | ⟨hj, _⟩) <;> omega
          rw [hband, Finset.sum_union Finset.disjoint_sdiff]
          have hout : ∑ j ∈ (Finset.range (n + 1)) \ (Finset.Icc (jStart n + 1) (j0 n)),
              α j * (krawtchouk n j i / Real.sqrt (Nat.choose n j : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hni : ¬(jStart n + 1 ≤ j ∧ j ≤ j0 n) := by simpa [Finset.mem_Icc] using (Finset.mem_sdiff.mp hj).2
            have hα0 : α j = 0 := by dsimp only [α]; rw [if_neg hni]
            rw [hα0, zero_mul]
          rw [hout, add_zero]
          have hterm_ub : ∀ j ∈ Finset.Icc (jStart n + 1) (j0 n),
              |α j * (krawtchouk n j i / Real.sqrt (Nat.choose n j : ℝ))| ≤
              ((1 - l) ^ i * (1 + l) ^ (n - i) * l ^ (-(j0 n : ℝ))) *
                Real.sqrt ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ)) / 2) := by
            intro j hj
            obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Icc.mp hj
            have hj_le_n : j ≤ n := by omega
            rw [abs_mul, abs_div, abs_of_nonneg (hα_nn j), abs_of_nonneg (Real.sqrt_nonneg _)]
            have hcauchy := krawtchouk_cauchy_bound hn1 hi hj_le_n hl0 hl1 h2l_div hiv
            have hl_pow : l ^ (-(j : ℝ)) ≤ l ^ (-(j0 n : ℝ)) := by
              rw [Real.rpow_neg hl0.le, Real.rpow_neg hl0.le, Real.rpow_natCast, Real.rpow_natCast]
              exact inv_anti₀ (pow_pos hl0 _) (pow_le_pow_of_le_one hl0.le hl1.le hj_hi)
            have hnum : |krawtchouk n j i| ≤ (1 - l) ^ i * (1 + l) ^ (n - i) * l ^ (-(j0 n : ℝ)) :=
              le_trans hcauchy (mul_le_mul_of_nonneg_left hl_pow (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)))
            -- Lower bound √(choose n j) ≥ exp((n/2) h((jStart n + 1)/n)) / √(n + 1)
            have hch_lb : Real.exp ((n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ))) / ((n : ℝ) + 1) ≤ (Nat.choose n j : ℝ) := by
              have h1 := exp_entropy_div_le_choose hn1 hj_le_n
              have hh_mono : h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ h ((j : ℝ) / (n : ℝ)) := by
                refine h_strictMonoOn_half.monotoneOn ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, ?_⟩
                  ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, ?_⟩
                  (div_le_div_of_nonneg_right (Nat.cast_le.mpr hj_lo) hn_pos.le)
                · rw [div_le_iff₀ hn_pos]; have h1 : ((jStart n + 1 : ℕ) : ℝ) ≤ (j0 n : ℝ) := by exact_mod_cast (by omega : jStart n + 1 ≤ j0 n)
                  linarith
                · rw [div_le_iff₀ hn_pos]; have h1 : (j : ℝ) ≤ (j0 n : ℝ) := Nat.cast_le.mpr hj_hi
                  linarith
              exact le_trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh_mono hn_pos.le)) (by positivity)) h1
            have hinv_rt : (Real.sqrt (Nat.choose n j : ℝ))⁻¹ ≤
                Real.sqrt ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ)) / 2) := by
              have hrt_lb := Real.sqrt_le_sqrt hch_lb
              rw [Real.sqrt_div (Real.exp_pos _).le] at hrt_lb
              have hpos_e : 0 < Real.sqrt (Real.exp ((n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ)))) / Real.sqrt ((n : ℝ) + 1) :=
                div_pos (Real.sqrt_pos.mpr (Real.exp_pos _)) (Real.sqrt_pos.mpr (by positivity))
              have hinv := inv_anti₀ hpos_e hrt_lb
              rw [inv_div, div_eq_mul_inv] at hinv
              have hrt_exp : (Real.sqrt (Real.exp ((n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ)))))⁻¹ =
                  Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ)) / 2) := by
                have hsq : (Real.exp ((n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ)) / 2)) ^ 2 =
                    Real.exp ((n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ))) := by
                  rw [sq, ← Real.exp_add]; congr 1; ring
                rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_neg]; congr 1; ring
              rw [hrt_exp] at hinv; exact hinv
            calc α j * (|krawtchouk n j i| / Real.sqrt (Nat.choose n j : ℝ))
                ≤ 1 * (|krawtchouk n j i| * (Real.sqrt (Nat.choose n j : ℝ))⁻¹) := by
                  rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (hα_le1 j) (by positivity)
              _ ≤ ((1 - l) ^ i * (1 + l) ^ (n - i) * l ^ (-(j0 n : ℝ))) *
                    (Real.sqrt ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ)) / 2)) := by
                  rw [one_mul]; exact mul_le_mul hnum hinv_rt (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity)
              _ = ((1 - l) ^ i * (1 + l) ^ (n - i) * l ^ (-(j0 n : ℝ))) *
                    Real.sqrt ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ)) / 2) := by ring
          calc |∑ j ∈ Finset.Icc (jStart n + 1) (j0 n), α j * (krawtchouk n j i / Real.sqrt (Nat.choose n j : ℝ))|
              ≤ ∑ j ∈ Finset.Icc (jStart n + 1) (j0 n), |α j * (krawtchouk n j i / Real.sqrt (Nat.choose n j : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.Icc (jStart n + 1) (j0 n),
                  ((1 - l) ^ i * (1 + l) ^ (n - i) * l ^ (-(j0 n : ℝ))) *
                    Real.sqrt ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ)) / 2) :=
                Finset.sum_le_sum hterm_ub
            _ = (ell n : ℝ) * (((1 - l) ^ i * (1 + l) ^ (n - i) * l ^ (-(j0 n : ℝ))) *
                  Real.sqrt ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ)) / 2)) := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                congr 1; exact_mod_cast (by dsimp only [jStart]; omega : j0 n + 1 - (jStart n + 1) = ell n)
            _ = (ell n : ℝ) * ((1 - l) ^ i * (1 + l) ^ (n - i) * l ^ (-(j0 n : ℝ))) *
                  Real.sqrt ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ)) / 2) := by ring
        -- Square hGi_abs and simplify
        have hGi_sq : (G i) ^ 2 ≤ (ell n : ℝ) ^ 2 * ((n : ℝ) + 1) * (1 + l) ^ (2 * n) * l ^ (-2 * (j0 n : ℝ)) *
            Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ))) * (((1 - l) ^ 2 / (1 + l) ^ 2) ^ i) := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hGi_abs 2
          rw [sq_abs] at h1
          have hsq_rhs : ((ell n : ℝ) * ((1 - l) ^ i * (1 + l) ^ (n - i) * l ^ (-(j0 n : ℝ))) *
                Real.sqrt ((n : ℝ) + 1) * Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ)) / 2)) ^ 2 =
              (ell n : ℝ) ^ 2 * ((n : ℝ) + 1) * (1 + l) ^ (2 * n) * l ^ (-2 * (j0 n : ℝ)) *
                Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ))) * (((1 - l) ^ 2 / (1 + l) ^ 2) ^ i) := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            have hexp2 : (Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ)) / 2)) ^ 2 =
                Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ))) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            have hl2 : (l ^ (-(j0 n : ℝ))) ^ 2 = l ^ (-2 * (j0 n : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]; congr 1; push_cast; ring
            have h1l_pow : ((1 + l) ^ (n - i)) ^ 2 * ((1 + l) ^ 2) ^ i = (1 + l) ^ (2 * n) := by
              rw [← pow_mul, ← pow_mul, ← pow_add]
              congr 1; omega
            have h1pl_ne : ((1 + l) ^ 2) ^ i ≠ 0 := pow_ne_zero _ (by positivity)
            rw [hexp2, hl2, div_pow, ← pow_mul ((1 - l)), mul_comm i 2, pow_mul (1 - l) 2 i]
            field_simp [h1pl_ne]
            rw [← h1l_pow]; ring
          linarith
        -- Multiply by (n * v - i) ≤ n * v and bound ((1-l)^2 / (z (1+l)^2))^i = ρ_z^i ≤ ρ_z^{n v}
        have hρ_pow : ((1 - l) ^ 2 / (1 + l) ^ 2) ^ i ≤ ρ_z ^ ((n : ℝ) * v) * (zParam b) ^ i := by
          have h1 : ((1 - l) ^ 2 / (1 + l) ^ 2) ^ i = ρ_z ^ i * (zParam b) ^ i := by
            rw [← mul_pow, ← hρ_eq]
            congr 1; field_simp [hz0.ne', (by positivity : (1 + l) ^ 2 ≠ 0)]
          rw [h1]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hz0.le _)
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hρ_gt1.le hiv
        dsimp only [P, B_n]
        have hnv_le : (n : ℝ) * v - (i : ℝ) ≤ (n : ℝ) * v := by linarith [Nat.cast_nonneg (α := ℝ) i]
        have hnv_nn : 0 ≤ (n : ℝ) * v - (i : ℝ) := by linarith
        calc ((n : ℝ) * v - (i : ℝ)) * (G i) ^ 2
            ≤ ((n : ℝ) * v) * (G i) ^ 2 := mul_le_mul_of_nonneg_right hnv_le (sq_nonneg _)
          _ ≤ ((n : ℝ) * v) * ((ell n : ℝ) ^ 2 * ((n : ℝ) + 1) * (1 + l) ^ (2 * n) * l ^ (-2 * (j0 n : ℝ)) *
                Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ))) * (((1 - l) ^ 2 / (1 + l) ^ 2) ^ i)) :=
              mul_le_mul_of_nonneg_left hGi_sq (by positivity)
          _ ≤ ((n : ℝ) * v) * ((ell n : ℝ) ^ 2 * ((n : ℝ) + 1) * (1 + l) ^ (2 * n) * l ^ (-2 * (j0 n : ℝ)) *
                Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ))) * (ρ_z ^ ((n : ℝ) * v) * (zParam b) ^ i)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ_pow (by positivity)) (by positivity)
          _ = (n : ℝ) * v * (ell n : ℝ) ^ 2 * ((n : ℝ) + 1) * (1 + l) ^ (2 * n) * l ^ (-2 * (j0 n : ℝ)) *
                Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ))) * ρ_z ^ ((n : ℝ) * v) * (zParam b) ^ i := by ring
      · -- For i > n * v, P i ≤ 0 ≤ B_n n * z^i!
        dsimp only [P]
        have hnp : ((n : ℝ) * v - (i : ℝ)) * (G i) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
        exact le_trans hnp (mul_nonneg (hB_pos n hn1 hell2).le (pow_nonneg hz0.le _))
    -- Conclude lower bound on F_min n (M_n n r) (zParam b)
    unfold F_min
    refine le_csInf ⟨F_z (zParam b) (fun _ _ => 0), fun _ _ => 0, rfl⟩ ?_
    rintro _ ⟨C, rfl⟩
    have hlb_C := hP_code_lb C
    -- Split ∑_{a, b'} P(d(a, b')) = M * P(0) + 2 * ∑_{a < b'} P(d(a, b'))
    have hsplit_pairs : ∑ a : Fin (M_n n (rRate b)), ∑ b' : Fin (M_n n (rRate b)), P (hammingDist (C a) (C b')) =
        (M_n n (rRate b) : ℝ) * P 0 +
        2 * ∑ a : Fin (M_n n (rRate b)), ∑ b' ∈ Finset.univ.filter (fun b' => a < b'), P (hammingDist (C a) (C b')) := by
      have hpart : ∀ a : Fin (M_n n (rRate b)),
          ∑ b' : Fin (M_n n (rRate b)), P (hammingDist (C a) (C b')) =
          P 0 + (∑ b' ∈ Finset.univ.filter (fun b' => a < b'), P (hammingDist (C a) (C b'))) +
            (∑ b' ∈ Finset.univ.filter (fun b' => b' < a), P (hammingDist (C a) (C b'))) := by
        intro a
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have h0 : hammingDist (C a) (C a) = 0 := by unfold hammingDist; simp
        rw [h0]
        have hsplit_er : (Finset.univ : Finset (Fin (M_n n (rRate b)))).erase a =
            (Finset.univ.filter (fun b' => a < b')) ∪ (Finset.univ.filter (fun b' => b' < a)) := by
          ext b'; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
          exact ne_iff_lt_or_gt.trans or_comm
        have hdisj : Disjoint (Finset.univ.filter (fun b' : Fin (M_n n (rRate b)) => a < b'))
            (Finset.univ.filter (fun b' : Fin (M_n n (rRate b)) => b' < a)) := by
          rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact lt_asymm h1 h2
        rw [hsplit_er, Finset.sum_union hdisj, add_assoc]
      simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsymm : ∑ a : Fin (M_n n (rRate b)), ∑ b' ∈ Finset.univ.filter (fun b' => b' < a), P (hammingDist (C a) (C b')) =
          ∑ a : Fin (M_n n (rRate b)), ∑ b' ∈ Finset.univ.filter (fun b' => a < b'), P (hammingDist (C a) (C b')) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => ?_
        split_ifs
        · congr 1; unfold hammingDist; congr 1; ext idx; simp [ne_comm]
        · rfl
      rw [hsymm]; ring
    have hupper_off : ∑ a : Fin (M_n n (rRate b)), ∑ b' ∈ Finset.univ.filter (fun b' => a < b'), P (hammingDist (C a) (C b')) ≤
        B_n n * ((M_n n (rRate b) : ℝ) * F_z (zParam b) C) := by
      unfold F_z
      rw [mul_inv_cancel_left₀ hM_pos.ne', Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b' _ => ?_
      have hd_le : hammingDist (C a) (C b') ≤ n := by
        unfold hammingDist; simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun idx => C a idx ≠ C b' idx)
      exact hPi_ub _ hd_le
    rw [hsplit_pairs] at hlb_C
    have h1 : (1 / 4) * γ * (n : ℝ) * (M_n n (rRate b) : ℝ) ^ 2 ≤
        2 * (B_n n * ((M_n n (rRate b) : ℝ) * F_z (zParam b) C)) := by
      have hMP0 : (M_n n (rRate b) : ℝ) * P 0 ≤ (1 / 4) * γ * (n : ℝ) * (M_n n (rRate b) : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hP0_ub hM_pos.le; linarith
      linarith
    rw [div_le_iff₀ (hB_pos n hn1 hell2)]
    have h2 : (1 / 8) * γ * (n : ℝ) * (M_n n (rRate b) : ℝ) * (M_n n (rRate b) : ℝ) ≤
        F_z (zParam b) C * B_n n * (M_n n (rRate b) : ℝ) := by linarith
    exact le_of_mul_le_mul_right h2 hM_pos
  -- Take -(1/n) * log and limsup!
  set RHS := 2 * Real.log (1 + l) - 2 * s * Real.log l - h s + v * Real.log ρ_z - rRate b
  have hlim_rhs : Tendsto (fun n : ℕ =>
      -(1 / (n : ℝ)) * Real.log ((1 / 8) * γ * (n : ℝ) * (M_n n (rRate b) : ℝ) / B_n n)) atTop (𝓝 RHS) := by
    -- Compute -(1/n) * log(B_n n) → 2 log(1+l) - 2 s log l - h s + v log ρ_z, and -(1/n) * log(M_n n r) → -rRate b!
    have hlog_inv : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
      have hlog_o : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hcomp := hlog_o.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have hrat : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
        have h1' := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [add_zero] at h1'
        refine h1'.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        dsimp only [Function.comp_def]; field_simp [(Nat.cast_pos.mpr hn).ne']
      have hp := hcomp.mul hrat; rw [zero_mul] at hp
      refine hp.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      dsimp only [Function.comp_def]; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
    have hlog_n : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have hlog_o : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      exact hlog_o.comp tendsto_natCast_atTop_atTop
    have hlog_ell : Tendsto (fun n : ℕ => Real.log (ell n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_n ?_ ?_
      · filter_upwards [hev_band] with n ⟨hn1, hell2, _, _, _, _⟩
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ell n))) (Nat.cast_nonneg n)
      · filter_upwards [hev_band] with n ⟨hn1, hell2, _, _, _, _⟩
        have hle : (ell n : ℝ) ≤ (n : ℝ) := by
          dsimp only [ell]
          have h1 := Nat.floor_le (Real.sqrt_nonneg (n : ℝ))
          have h2 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
            have hn1' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
            exact Real.sqrt_le_iff.mpr ⟨by linarith only [hn1'], by nlinarith only [hn1']⟩
          linarith
        exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (by omega : 0 < ell n)) hle) (Nat.cast_nonneg n)
    have hj0_lim : Tendsto (fun n : ℕ => (j0 n : ℝ) / (n : ℝ)) atTop (𝓝 s) := by
      have hlo : Tendsto (fun n : ℕ => s - (n : ℝ)⁻¹) atTop (𝓝 s) := by
        simpa using (tendsto_const_nhds (x := s)).sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hfl := Nat.sub_one_lt_floor ((n : ℝ) * s)
        rw [le_div_iff₀ hn_pos]; field_simp [hn_pos.ne']; linarith
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [div_le_iff₀ hn_pos]; linarith only [Nat.floor_le (mul_nonneg hn_pos.le hs0.le)]
    have hjStart_lim : Tendsto (fun n : ℕ => ((jStart n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 s) := by
      have hsq : Tendsto (fun n : ℕ => (ell n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
        have h2 : Tendsto (fun x : ℝ => Real.sqrt x / x) atTop (𝓝 0) := by
          refine h1.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
          have hsq' : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
          field_simp [(Real.sqrt_pos.mpr hx).ne', hx.ne']; linarith
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h2.comp tendsto_natCast_atTop_atTop)
          (Filter.Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn
              exact div_le_div_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) (Nat.cast_nonneg _))
      have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hcomb := (hj0_lim.sub hsq).add hinv
      simp only [sub_zero, add_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [hev_band] with n ⟨hn1, _, hell_le_j0, _, _, _⟩
      dsimp only [jStart, Function.comp_def]
      push_cast; rw [Nat.cast_sub (by omega : ell n ≤ j0 n)]
      field_simp [(Nat.cast_pos.mpr hn1).ne']
    have hh_lim : Tendsto (fun n : ℕ => h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 (h s)) := by
      have hcont_h : Continuous h := by
        have : h = fun p => Real.negMulLog p + Real.negMulLog (1 - p) := by
          ext p; rw [h_eq, Real.negMulLog_def]; dsimp only; ring
        rw [this]
        exact Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
      exact (hcont_h.tendsto s).comp hjStart_lim
    have hlogM_lim : Tendsto (fun n : ℕ => Real.log (M_n n (rRate b) : ℝ) / (n : ℝ)) atTop (𝓝 (rRate b)) := by
      have hhi : Tendsto (fun n : ℕ => rRate b + Real.log 2 / (n : ℝ)) atTop (𝓝 (rRate b)) := by
        have hinv := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (Real.log 2)
        rw [mul_zero] at hinv
        have h := (tendsto_const_nhds (x := rRate b)).add hinv
        rw [add_zero] at h
        exact h.congr fun n => by dsimp only [Function.comp_def]; ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have h1 : (n : ℝ) * rRate b ≤ Real.log (M_n n (rRate b) : ℝ) := by
          rw [← Real.log_exp ((n : ℝ) * rRate b)]
          exact Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)
        exact (le_div_iff₀ hn_pos).mpr (by linarith)
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hle : (M_n n (rRate b) : ℝ) ≤ 2 * Real.exp ((n : ℝ) * rRate b) := by
          unfold M_n
          have hhs_pos : 0 < h s := by
            have := h_strictMonoOn_half ⟨le_refl 0, by norm_num⟩ ⟨hs0.le, hs_half.le⟩ hs0
            simpa [h] using this
          have hr0 : 0 < rRate b := lt_trans hhs_pos hhs_lt_r
          have he1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * rRate b) := Real.one_le_exp (mul_nonneg hn_pos.le hr0.le)
          linarith [Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * rRate b)).le]
        have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))) hle
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
        rw [div_le_iff₀ hn_pos]; field_simp [hn_pos.ne']; linarith
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hcomb : Tendsto (fun n : ℕ =>
        Real.log (8 * v / γ) * (n : ℝ)⁻¹ + 2 * (Real.log (ell n : ℝ) / (n : ℝ)) +
        Real.log ((n : ℝ) + 1) / (n : ℝ) + 2 * Real.log (1 + l) +
        (-2 * Real.log l) * ((j0 n : ℝ) / (n : ℝ)) - h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ)) +
        v * Real.log ρ_z - Real.log (M_n n (rRate b) : ℝ) / (n : ℝ)) atTop (𝓝 RHS) := by
      have h1 := ((hinv.const_mul (Real.log (8 * v / γ))).add (hlog_ell.const_mul 2)).add hlog_inv
        |>.add (tendsto_const_nhds (x := 2 * Real.log (1 + l)))
        |>.add (hj0_lim.const_mul (-2 * Real.log l))
        |>.sub hh_lim
        |>.add (tendsto_const_nhds (x := v * Real.log ρ_z))
        |>.sub hlogM_lim
      have hval : Real.log (8 * v / γ) * 0 + 2 * 0 + 0 + 2 * Real.log (1 + l) + (-2 * Real.log l) * s - h s +
          v * Real.log ρ_z - rRate b = RHS := by
        dsimp only [RHS]; ring
      rw [← hval]
      refine h1.congr fun n => by ring
    refine hcomb.congr' ?_
    filter_upwards [hev_band] with n ⟨hn1, hell2, _, _, _, _⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hell_pos : (0 : ℝ) < ell n := Nat.cast_pos.mpr (by omega)
    have hM_pos : (0 : ℝ) < M_n n (rRate b) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    have hB := hB_pos n hn1 hell2
    have h18 : (1 / 8 : ℝ) ≠ 0 := by norm_num
    have h18γ : (1 / 8 : ℝ) * γ ≠ 0 := mul_ne_zero h18 hγ.ne'
    have h18γn : (1 / 8 : ℝ) * γ * (n : ℝ) ≠ 0 := mul_ne_zero h18γ hn_pos.ne'
    have hnum_ne : (1 / 8 : ℝ) * γ * (n : ℝ) * (M_n n (rRate b) : ℝ) ≠ 0 := mul_ne_zero h18γn hM_pos.ne'
    have hp1 : (n : ℝ) * v ≠ 0 := mul_ne_zero hn_pos.ne' hv0.ne'
    have hp2 : (n : ℝ) * v * (ell n : ℝ) ^ 2 ≠ 0 := mul_ne_zero hp1 (pow_ne_zero 2 hell_pos.ne')
    have hp3 : (n : ℝ) * v * (ell n : ℝ) ^ 2 * ((n : ℝ) + 1) ≠ 0 := mul_ne_zero hp2 (by linarith)
    have hp4 : (n : ℝ) * v * (ell n : ℝ) ^ 2 * ((n : ℝ) + 1) * (1 + l) ^ (2 * n) ≠ 0 :=
      mul_ne_zero hp3 (pow_ne_zero _ (by linarith))
    have hp5 : (n : ℝ) * v * (ell n : ℝ) ^ 2 * ((n : ℝ) + 1) * (1 + l) ^ (2 * n) * l ^ (-2 * (j0 n : ℝ)) ≠ 0 :=
      mul_ne_zero hp4 (Real.rpow_pos_of_pos hl0 _).ne'
    have hp6 : (n : ℝ) * v * (ell n : ℝ) ^ 2 * ((n : ℝ) + 1) * (1 + l) ^ (2 * n) * l ^ (-2 * (j0 n : ℝ)) *
        Real.exp (-(n : ℝ) * h (((jStart n + 1 : ℕ) : ℝ) / (n : ℝ))) ≠ 0 :=
      mul_ne_zero hp5 (Real.exp_pos _).ne'
    dsimp only [B_n]
    rw [Real.log_div hnum_ne hB.ne',
      Real.log_mul h18γn hM_pos.ne', Real.log_mul h18γ hn_pos.ne', Real.log_mul h18 hγ.ne',
      Real.log_mul hp6 (Real.rpow_pos_of_pos (by linarith : 0 < ρ_z) _).ne',
      Real.log_mul hp5 (Real.exp_pos _).ne',
      Real.log_mul hp4 (Real.rpow_pos_of_pos hl0 _).ne',
      Real.log_mul hp3 (pow_ne_zero _ (by linarith)),
      Real.log_mul hp2 (by linarith : (n : ℝ) + 1 ≠ 0),
      Real.log_mul hp1 (pow_ne_zero 2 hell_pos.ne'),
      Real.log_mul hn_pos.ne' hv0.ne',
      Real.log_pow, Real.log_pow, Real.log_rpow hl0, Real.log_exp, Real.log_rpow (by linarith : 0 < ρ_z)]
    have hlog8 : Real.log (8 * v / γ) = Real.log v - Real.log (1 / 8) - Real.log γ := by
      rw [Real.log_div (mul_ne_zero (by norm_num) hv0.ne') hγ.ne', Real.log_mul (by norm_num) hv0.ne',
        one_div, Real.log_inv]; ring
    rw [hlog8]
    push_cast
    field_simp [hn_pos.ne']; ring
  -- Conclude F_plus ≤ RHS from hF_min_lb and hlim_rhs
  unfold F_plus
  rw [← hlim_rhs.limsup_eq]
  refine Filter.limsup_le_limsup ?_ ?_ hlim_rhs.isBoundedUnder_le
  · filter_upwards [hev_band, hF_min_lb] with n ⟨hn1, hell2, _, _, _, _⟩ hlb
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hM_pos : (0 : ℝ) < M_n n (rRate b) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    have hpos_lb : 0 < (1 / 8) * γ * (n : ℝ) * (M_n n (rRate b) : ℝ) / B_n n :=
      div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hγ) hn_pos) hM_pos) (hB_pos n hn1 hell2)
    have hlog := Real.log_le_log hpos_lb hlb
    exact mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hn_pos.le))
  · -- IsCoboundedUnder (· ≤ ·) of -(1/n) * log(F_min): F_min ≤ M_n ≤ 2 e^{n r}, so -(1/n) log F_min ≥ -(r + log 2)
    refine IsBoundedUnder.isCoboundedUnder_le ⟨-(rRate b + Real.log 2), ?_⟩
    simp only [Filter.eventually_map]
    filter_upwards [hev_band, hF_min_lb] with n ⟨hn1, hell2, _, _, _, _⟩ hlb
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hM_pos : (0 : ℝ) < M_n n (rRate b) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    have hF_pos : 0 < F_min n (M_n n (rRate b)) (zParam b) :=
      lt_of_lt_of_le (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hγ) hn_pos) hM_pos) (hB_pos n hn1 hell2)) hlb
    have hF_le_M : F_min n (M_n n (rRate b)) (zParam b) ≤ (M_n n (rRate b) : ℝ) := by
      unfold F_min
      have hbdd : BddBelow {e : ℝ | ∃ C : Fin (M_n n (rRate b)) → (Fin n → Fin 2), e = F_z (zParam b) C} := by
        refine ⟨0, ?_⟩
        rintro _ ⟨C, rfl⟩; unfold F_z
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hz0.le _)
      refine le_trans (csInf_le hbdd ⟨fun _ _ => 0, rfl⟩) ?_
      unfold F_z
      have hsum_le : ∑ i : Fin (M_n n (rRate b)), ∑ j ∈ Finset.univ.filter (fun j : Fin (M_n n (rRate b)) => i < j),
          (zParam b) ^ (hammingDist (fun _ : Fin n => (0 : Fin 2)) (fun _ => 0)) ≤
          (M_n n (rRate b) : ℝ) * (M_n n (rRate b) : ℝ) := by
        calc _ ≤ ∑ _i : Fin (M_n n (rRate b)), ∑ _j : Fin (M_n n (rRate b)), (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => le_trans (Finset.sum_le_sum fun _ _ => pow_le_one₀ hz0.le hz1.le)
                (Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le_one)
          _ = (M_n n (rRate b) : ℝ) * (M_n n (rRate b) : ℝ) := by simp
      calc (M_n n (rRate b) : ℝ)⁻¹ * _ ≤ (M_n n (rRate b) : ℝ)⁻¹ * ((M_n n (rRate b) : ℝ) * (M_n n (rRate b) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hM_pos.le)
        _ = (M_n n (rRate b) : ℝ) := by field_simp [hM_pos.ne']
    have hMn_le : (M_n n (rRate b) : ℝ) ≤ 2 * Real.exp ((n : ℝ) * rRate b) := by
      unfold M_n
      have hhs_pos : 0 < h s := by
        have := h_strictMonoOn_half ⟨le_refl 0, by norm_num⟩ ⟨hs0.le, hs_half.le⟩ hs0
        simpa [h] using this
      have hr0 : 0 < rRate b := lt_trans hhs_pos hhs_lt_r
      have he1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * rRate b) := Real.one_le_exp (mul_nonneg hn_pos.le hr0.le)
      linarith [Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * rRate b)).le]
    have hlog := Real.log_le_log hF_pos (le_trans hF_le_M hMn_le)
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (one_div_nonneg.mpr hn_pos.le))
    have hrew : -(1 / (n : ℝ)) * (Real.log 2 + (n : ℝ) * rRate b) = -(rRate b + Real.log 2 / (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    have hdiv_le : Real.log 2 / (n : ℝ) ≤ Real.log 2 :=
      div_le_self (Real.log_nonneg (by norm_num)) (by exact_mod_cast hn1)
    linarith

/-! ### Lemma 2: `F_plus (rRate b) (zParam b) ≤ aParam b - rRate b` -/

/-- Lemma 2 (Appendix C): for `49/81 ≤ b < 1`, `F_plus (rRate b) (zParam b) ≤ aParam b - rRate b`. -/
theorem lemma2_krawtchouk_bound {b : ℝ} (hb_lo : 49 / 81 ≤ b) (hb1 : b < 1) :
    F_plus (rRate b) (zParam b) ≤ aParam b - rRate b := by
  have hb0 : 0 < b := by linarith
  have hz0 : 0 < zParam b := zParam_pos hb0
  have hz1 : zParam b < 1 := zParam_lt_one hb1
  have hq0 : 0 < qParam b := by unfold qParam; positivity
  have hq_half : qParam b < 1 / 2 := by unfold qParam; rw [div_lt_iff₀ (by linarith)]; linarith
  -- Step 1: For every v ∈ (q, 1/2), let s ↓ τ(v) to get F_plus (rRate b) (zParam b) ≤ log 2 - h v + dParam b * v - rRate b
  have hstep_v : ∀ v : ℝ, qParam b < v → v < 1 / 2 →
      F_plus (rRate b) (zParam b) ≤ Real.log 2 - h v + dParam b * v - rRate b := by
    intro v hv_lo hv_hi
    have hv0 : 0 < v := lt_trans hq0 hv_lo
    have hτv := tau_mem_Ioo hv0 hv_hi
    have hτ_lt : tau v < tau (qParam b) := tau_strictAntiOn ⟨hq0, hq_half⟩ ⟨hv0, hv_hi⟩ hv_lo
    set l := Real.sqrt (tau v / (1 - tau v))
    obtain ⟨hl0, hl1, _, _, h1pl_sq, _, _⟩ := lParam_identities hv0 hv_hi
    let φ : ℝ → ℝ := fun s =>
      2 * Real.log (1 + l) - 2 * s * Real.log l - h s + v * Real.log (v / ((1 - v) * zParam b)) - rRate b
    have hφ_cont : Continuous φ := by
      have hcont_h : Continuous h := by
        have : h = fun p => Real.negMulLog p + Real.negMulLog (1 - p) := by
          ext p; rw [h_eq, Real.negMulLog_def]; dsimp only; ring
        rw [this]
        exact Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
      dsimp only [φ]
      fun_prop
    -- Evaluate φ (tau v) = log 2 - h v + dParam b * v - rRate b
    have hφ_at_τ : φ (tau v) = Real.log 2 - h v + dParam b * v - rRate b := by
      dsimp only [φ]
      have h1mτ : 0 < 1 - tau v := by linarith
      have h1mv : 0 < 1 - v := by linarith
      have h2log1pl : 2 * Real.log (1 + l) = Real.log 2 + Real.log (1 - v) - Real.log (1 - tau v) := by
        have h1 : 2 * Real.log (1 + l) = Real.log ((1 + l) ^ 2) := by rw [Real.log_pow]; ring
        rw [h1, h1pl_sq, Real.log_div (by positivity) h1mτ.ne', Real.log_mul (by norm_num) h1mv.ne']
      have h2logl : 2 * Real.log l = Real.log (tau v) - Real.log (1 - tau v) := by
        have h1 : 2 * Real.log l = Real.log (l ^ 2) := by rw [Real.log_pow]; ring
        have hlsq : l ^ 2 = tau v / (1 - tau v) := Real.sq_sqrt (div_nonneg hτv.1.le h1mτ.le)
        rw [h1, hlsq, Real.log_div hτv.1.ne' h1mτ.ne']
      have hlog_v : Real.log (v / ((1 - v) * zParam b)) = Real.log v - Real.log (1 - v) + dParam b := by
        rw [Real.log_div hv0.ne' (mul_pos h1mv hz0).ne', Real.log_mul h1mv.ne' hz0.ne']
        unfold dParam; ring
      rw [h2log1pl, show 2 * tau v * Real.log l = tau v * (2 * Real.log l) by ring, h2logl,
        hlog_v, h_eq (tau v), h_eq v]
      ring
    -- Take s_k = tau v + (tau q - tau v) / (k + 2) → tau v
    let sSeq : ℕ → ℝ := fun k => tau v + (tau (qParam b) - tau v) / ((k : ℝ) + 2)
    have hs_lim : Tendsto sSeq atTop (𝓝 (tau v)) := by
      have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      have h1 := (tendsto_const_nhds (x := tau v)).add (hinv.const_mul (tau (qParam b) - tau v))
      rw [mul_zero, add_zero] at h1
      exact h1.congr fun k => by dsimp only [sSeq, Function.comp_def]; ring
    have hφ_lim : Tendsto (fun k => φ (sSeq k)) atTop (𝓝 (φ (tau v))) := (hφ_cont.tendsto _).comp hs_lim
    rw [← hφ_at_τ]
    refine ge_of_tendsto hφ_lim (Filter.Eventually.of_forall fun k => ?_)
    have hs_lo : tau v < sSeq k := by
      dsimp only [sSeq]; linarith [div_pos (by linarith : 0 < tau (qParam b) - tau v) (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    have hs_hi : sSeq k < tau (qParam b) := by
      dsimp only [sSeq]
      have hlt : (tau (qParam b) - tau v) / ((k : ℝ) + 2) < tau (qParam b) - tau v :=
        div_lt_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    exact F_plus_le_of_v_s hb_lo hb1 hv_lo hv_hi hs_lo hs_hi
  -- Step 2: Let v ↓ qParam b and use h(q) = log(1 + z) + d * q!
  let ψ : ℝ → ℝ := fun v => Real.log 2 - h v + dParam b * v - rRate b
  have hψ_cont : Continuous ψ := by
    have hcont_h : Continuous h := by
      have : h = fun p => Real.negMulLog p + Real.negMulLog (1 - p) := by
        ext p; rw [h_eq, Real.negMulLog_def]; dsimp only; ring
      rw [this]
      exact Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
    dsimp only [ψ]; fun_prop
  have hψ_at_q : ψ (qParam b) = aParam b - rRate b := by
    dsimp only [ψ]
    have h1pz : 0 < 1 + zParam b := by linarith
    have h1mq : 1 - qParam b = 1 / (1 + zParam b) := by
      unfold qParam; field_simp [h1pz.ne']; ring
    have hhq : h (qParam b) = Real.log (1 + zParam b) + dParam b * qParam b := by
      rw [h_eq, h1mq]
      have hlog_q : Real.log (qParam b) = Real.log (zParam b) - Real.log (1 + zParam b) := by
        unfold qParam; exact Real.log_div hz0.ne' h1pz.ne'
      have hlog_1mq : Real.log (1 / (1 + zParam b)) = -Real.log (1 + zParam b) := by
        rw [one_div, Real.log_inv]
      rw [hlog_q, hlog_1mq]
      unfold dParam
      have hmul : (1 / (1 + zParam b)) * Real.log (1 + zParam b) + qParam b * Real.log (1 + zParam b) =
          Real.log (1 + zParam b) := by
        have : 1 / (1 + zParam b) + qParam b = 1 := by unfold qParam; field_simp [h1pz.ne']
        linear_combination this * Real.log (1 + zParam b)
      linarith
    have ha_eq : aParam b = Real.log 2 - Real.log (1 + zParam b) := by
      unfold aParam xParam
      have h1px : 1 + (1 - zParam b) / (1 + zParam b) = 2 / (1 + zParam b) := by
        field_simp [h1pz.ne']; ring
      rw [h1px, Real.log_div (by norm_num : (2 : ℝ) ≠ 0) h1pz.ne']
    rw [hhq, ha_eq]; ring
  let vSeq : ℕ → ℝ := fun k => qParam b + (1 / 2 - qParam b) / ((k : ℝ) + 2)
  have hv_lim : Tendsto vSeq atTop (𝓝 (qParam b)) := by
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    have h1 := (tendsto_const_nhds (x := qParam b)).add (hinv.const_mul (1 / 2 - qParam b))
    rw [mul_zero, add_zero] at h1
    exact h1.congr fun k => by dsimp only [vSeq, Function.comp_def]; ring
  have hψ_lim : Tendsto (fun k => ψ (vSeq k)) atTop (𝓝 (ψ (qParam b))) := (hψ_cont.tendsto _).comp hv_lim
  rw [← hψ_at_q]
  refine ge_of_tendsto hψ_lim (Filter.Eventually.of_forall fun k => ?_)
  have hv_lo : qParam b < vSeq k := by
    dsimp only [vSeq]; linarith [div_pos (by linarith : 0 < 1 / 2 - qParam b) (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
  have hv_hi : vSeq k < 1 / 2 := by
    dsimp only [vSeq]
    have hlt : (1 / 2 - qParam b) / ((k : ℝ) + 2) < 1 / 2 - qParam b :=
      div_lt_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  exact hstep_v (vSeq k) hv_lo hv_hi

end InfoTheory.PaperProofs.CompoundBscZReliability
