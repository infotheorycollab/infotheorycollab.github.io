module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Uniform
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Signs

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Cuts

open Finset
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] {n : ℕ}

def tau (K : Type*) [Field K] [DecidableEq K] [Fintype K] : ℝ := quadraticChar K (-1)
def chi (x : K) : ℝ := quadraticChar K x
def sign (a : Fin n ↪ K) (i : Fin n) := ∏ j ∈ univ.erase i, chi (a i - a j)
def population (X : Finset K) (y : K) := ∏ x ∈ X, chi (y-x)
def cost (K : Type*) [Field K] [DecidableEq K] [Fintype K] (n r : ℕ) :=
  avg (univ.powersetCard r : Finset (Finset K)) fun X => |sample (univ \ X) (population X) (n-r)|

theorem chi_sq {x : K} (hx : x ≠ 0) : chi x ^ 2 = 1 := by
  unfold chi
  exact_mod_cast quadraticChar_sq_one hx

theorem tau_sq (K : Type*) [Field K] [DecidableEq K] [Fintype K] : tau K ^ 2 = 1 :=
  chi_sq (neg_ne_zero.mpr one_ne_zero)

theorem reverse_chi (x y : K) : chi (x-y) = tau K * chi (y-x) := by
  unfold chi tau
  rw [show x-y = -1*(y-x) by ring,map_mul,Int.cast_mul]

theorem sign_sq (a : Fin n ↪ K) (i : Fin n) : sign a i ^ 2 = 1 := by
  unfold sign
  rw [← prod_pow]
  exact prod_eq_one fun j hj => chi_sq (sub_ne_zero.mpr (a.injective.ne (mem_erase.mp hj).1.symm))

theorem inside (a : Fin n ↪ K) (A : Finset (Fin n)) :
    (∏ i ∈ A, ∏ j ∈ A.erase i, chi (a i-a j)) = tau K ^ A.card.choose 2 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [prod_insert hx,erase_insert hx]
    have he (i) (hi : i ∈ A) :
        (∏ j ∈ (insert x A).erase i, chi (a i-a j)) =
          chi (a i-a x) * ∏ j ∈ A.erase i, chi (a i-a j) := by
      have hne : x ≠ i := by rintro rfl; contradiction
      rw [erase_insert_of_ne hne,prod_insert (by simp [hx])]
    rw [prod_congr rfl he,prod_mul_distrib,ih,← mul_assoc,← prod_mul_distrib,
      card_insert_of_notMem hx,show (A.card+1).choose 2 = A.card + A.card.choose 2 by
        rw [Nat.choose_succ_succ' _ 1,Nat.choose_one_right],pow_add]
    congr 1
    apply prod_eq_pow_card
    intro i hi
    have hne : i ≠ x := by rintro rfl; contradiction
    rw [reverse_chi, mul_assoc,← sq,chi_sq (sub_ne_zero.mpr (a.injective.ne hne)),mul_one]

theorem total (a : Fin n ↪ K) : ∏ i, sign a i = tau K ^ n.choose 2 := by
  simpa [sign] using inside a univ

theorem split (a : Fin n ↪ K) (A : Finset (Fin n)) :
    ∏ i ∈ A, sign a i =
      (tau K ^ A.card.choose 2 * (tau K ^ A.card)^(n-A.card)) *
        ∏ y ∈ (univ \ A).map a, population (A.map a) y := by
  let B := univ \ A
  have hB : B.card = n-A.card := by unfold B; rw [card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin]
  have he (i) (hi : i ∈ A) : sign a i =
      (∏ j ∈ A.erase i, chi (a i-a j)) * ∏ j ∈ B, chi (a i-a j) := by
    have hs : univ.erase i = A.erase i ∪ B := by
      ext j
      simp only [B,mem_erase,mem_union,mem_sdiff,mem_univ]
      grind
    unfold sign
    rw [hs,prod_union (show Disjoint (A.erase i) B from disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp hy).2 (mem_erase.mp hx).2)]
  rw [prod_congr rfl he,prod_mul_distrib,inside,prod_comm,prod_map]
  have hp (j) (_ : j ∈ B) :
      (∏ i ∈ A, chi (a i-a j)) = tau K ^ A.card * population (A.map a) (a j) := by
    unfold population
    rw [prod_map,prod_congr rfl (show ∀ i ∈ A, chi (a i-a j) = tau K * chi (a j-a i)
      from fun _ _ => reverse_chi _ _),prod_mul_distrib,prod_const]
  rw [prod_congr rfl hp,prod_mul_distrib,prod_const,hB,mul_assoc]

theorem cost_bound (hn : n ≤ Fintype.card K) (A : Finset (Fin n)) :
    |avg univ (fun a : Fin n ↪ K => ∏ i ∈ A, sign a i)| ≤ cost K n A.card := by
  let k := tau K ^ A.card.choose 2 * (tau K ^ A.card)^(n-A.card)
  have ht : |tau K| = 1 := by rcases sq_eq_one_iff.mp (tau_sq K) with h|h <;> simp [h]
  have hk : |k| = 1 := by simp [k,abs_mul,abs_pow,ht]
  have hr : A.card ≤ n := by simpa using card_le_univ A
  let g (X Y : Finset K) := ∏ y ∈ Y, population X y
  have he : avg univ (fun a : Fin n ↪ K => ∏ i ∈ A, sign a i) =
      k * avg (pairs K A.card (n-A.card)) (fun p => g p.1 p.2) := by
    rw [← uniform_pair hn A g]
    unfold avg
    rw [sum_congr rfl (fun a _ => split a A),← mul_sum,mul_div_assoc]
  rw [he,abs_mul,hk,one_mul,pairs_avg (by omega : A.card+(n-A.card) ≤ Fintype.card K)]
  unfold cost avg
  rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (univ.powersetCard A.card : Finset (Finset K)).card)]
  simp only [card_powersetCard]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact abs_sum_le_sum_abs _ _


variable {ε : Fin n → ℝ}

def coeff (ε : Fin n → ℝ) (a : Fin n ↪ K) (A : Finset (Fin n)) :=
  ∏ i ∈ A, ε i * sign a i

theorem walsh (hε : ∀ i, ε i ^ 2 = 1) (a : Fin n ↪ K) :
    (2:ℝ)^n * (if sign a = ε then 1 else 0) = ∑ A ∈ univ.powerset, coeff ε a A := by
  unfold coeff
  rw [← prod_one_add]
  by_cases he : sign a = ε
  · rw [ite_eq_left he,mul_one,he]
    simp_rw [← sq,hε]
    norm_num
  rw [ite_eq_right he,mul_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  symm
  apply prod_eq_zero (mem_univ i)
  rcases sq_eq_one_iff.mp (hε i) with h|h <;>
    rcases sq_eq_one_iff.mp (sign_sq a i) with h'|h' <;> simp [h,h'] at hi ⊢

theorem complement (hε : ∀ i, ε i ^ 2 = 1) (hs : ∏ i, ε i = tau K ^ n.choose 2)
    (a : Fin n ↪ K) (A : Finset (Fin n)) : coeff ε a (univ \ A) = coeff ε a A := by
  have he : coeff ε a univ = 1 := by
    unfold coeff
    rw [prod_mul_distrib,hs,total,← sq,← pow_mul,mul_comm _ 2,pow_mul,tau_sq,one_pow]
  have hh : coeff ε a A ^ 2 = 1 := by
    unfold coeff
    rw [← prod_pow]
    exact prod_eq_one fun i _ => by rw [mul_pow,hε,sign_sq,one_mul]
  unfold coeff at *
  rw [← prod_sdiff (subset_univ A)] at he
  linear_combination (∏ i ∈ A, ε i * sign a i)*he -
    (∏ i ∈ univ \ A, ε i * sign a i)*hh

def term (K : Type*) [Field K] [DecidableEq K] [Fintype K] (ε : Fin n → ℝ)
    (A : Finset (Fin n)) := avg univ (fun a : Fin n ↪ K => coeff ε a A)

theorem term_bound (hn : n ≤ Fintype.card K) (hε : ∀ i, ε i ^ 2 = 1)
    (A : Finset (Fin n)) : |term K ε A| ≤ cost K n A.card := by
  have he : |∏ i ∈ A, ε i| = 1 := by
    rw [abs_prod]
    exact prod_eq_one fun i _ => by rcases sq_eq_one_iff.mp (hε i) with h|h <;> simp [h]
  unfold term avg coeff
  simp_rw [prod_mul_distrib]
  rw [← mul_sum,mul_div_assoc,abs_mul,he,one_mul]
  exact cost_bound hn A

def level (K : Type*) [Field K] [DecidableEq K] [Fintype K] (ε : Fin n → ℝ) (r : ℕ) :=
  ∑ A ∈ univ.powersetCard r, term K ε A

def short (K : Type*) [Field K] [DecidableEq K] [Fintype K] (n r : ℕ) :=
  if 0 < r ∧ r ≤ n/2 then n.choose r * cost K n r else 0

theorem short_nonneg (K : Type*) [Field K] [DecidableEq K] [Fintype K] (n r : ℕ) :
    0 ≤ short K n r := by
  unfold short cost avg
  split <;> positivity

theorem level_bound (hn : n ≤ Fintype.card K) (hε : ∀ i, ε i ^ 2 = 1)
    (hs : ∏ i, ε i = tau K ^ n.choose 2) {r : ℕ} (hr : 0 < r) (hr' : r < n) :
    |level K ε r| ≤ short K n r + short K n (n-r) := by
  have ht (A : Finset (Fin n)) : term K ε A = term K ε (univ \ A) := by
    unfold term
    exact congrArg (avg univ) (funext fun a => (complement hε hs a A).symm)
  have hc : (univ.powersetCard r : Finset (Finset (Fin n))).card = n.choose r := by simp
  unfold level
  apply (abs_sum_le_sum_abs _ _).trans
  by_cases hl : r ≤ n/2
  · refine le_trans ?_ (le_add_of_nonneg_right (short_nonneg K n _))
    unfold short
    rw [ite_eq_left ⟨hr,hl⟩,← hc,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun A hA => by
      simpa only [(mem_powersetCard.mp hA).2] using term_bound hn hε A
  refine le_trans ?_ (le_add_of_nonneg_left (short_nonneg K n _))
  unfold short
  rw [ite_eq_left (by omega : 0 < n-r ∧ n-r ≤ n/2),Nat.choose_symm hr'.le,← hc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun A hA => ?_
  rw [ht A]
  simpa [card_sdiff_of_subset (subset_univ A),(mem_powersetCard.mp hA).2]
    using term_bound hn hε (univ \ A)

def probability (K : Type*) [Field K] [DecidableEq K] [Fintype K] (ε : Fin n → ℝ) :=
  avg univ (fun a : Fin n ↪ K => if sign a = ε then (1:ℝ) else 0)

theorem expected_walsh (K : Type*) [Field K] [DecidableEq K] [Fintype K]
    (hε : ∀ i, ε i ^ 2 = 1) :
    (2:ℝ)^n * probability K ε = ∑ r ∈ range (n+1), level K ε r := by
  unfold probability avg
  rw [← mul_div_assoc,mul_sum,sum_congr rfl (fun a _ => walsh hε a),sum_comm,sum_div]
  rw [sum_powerset,card_univ,Fintype.card_fin]
  rfl

theorem cut_bound (hn : 2 ≤ n) (hq : n ≤ Fintype.card K) (hε : ∀ i, ε i ^ 2 = 1)
    (hs : ∏ i, ε i = tau K ^ n.choose 2) :
    |(2:ℝ)^(n-1) * probability K ε - 1| ≤
      ∑ r ∈ Icc 1 (n/2), n.choose r * cost K n r := by
  have ht := tuple_exists hq
  have he (A : Finset (Fin n)) (hA : A = ∅ ∨ A = univ) : term K ε A = 1 := by
    have hu : ∀ a : Fin n ↪ K, coeff ε a A = 1 := by
      intro a
      rcases hA with rfl|rfl
      · simp [coeff]
      have h := complement hε hs a ∅
      simpa [coeff] using h
    unfold term avg
    simp_rw [hu]
    simp [hq]
  let F (r : ℕ) := level K ε r - (if r = 0 then 1 else 0) - (if r = n then 1 else 0)
  have hf (r) (hr : r ∈ range (n+1)) :
      |F r| ≤ short K n r + short K n (n-r) := by
    have hp := add_nonneg (short_nonneg K n r) (short_nonneg K n (n-r))
    by_cases h0 : r = 0
    · subst r
      simpa [F,level,he ∅ (Or.inl rfl),show 0 ≠ n by omega] using hp
    by_cases h1 : r = n
    · subst r
      have hh : (univ.powersetCard n : Finset (Finset (Fin n))) = {univ} := by
        simpa using powersetCard_self (s := (univ : Finset (Fin n)))
      simpa [F,level,hh,he univ (Or.inr rfl),h0] using hp
    have := mem_range.mp hr
    simpa [F,h0,h1] using level_bound hq hε hs (show 0 < r by omega) (by omega)
  have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hf)
  have hu : ∑ r ∈ range (n+1), short K n r =
      ∑ r ∈ Icc 1 (n/2), n.choose r * cost K n r := by
    unfold short
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [mem_filter,mem_range,mem_Icc]
    omega
  have hr := sum_range_reflect (short K n) (n+1)
  rw [Nat.add_sub_cancel] at hr
  rw [sum_add_distrib,hr,hu] at hh
  unfold F at hh
  rw [sum_sub_distrib,sum_sub_distrib,← expected_walsh K hε] at hh
  simp only [sum_ite_eq',mem_range,Nat.lt_succ_self,Nat.zero_lt_succ,ite_true] at hh
  rw [show (2:ℝ)^n * probability K ε - 1 - 1 =
      2*(2^(n-1)*probability K ε - 1) by
        have hpow : (2:ℝ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
        rw [hpow]; ring,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))] at hh
  linarith


theorem lag_sign (a : Fin n ↪ K) (i : Fin n) :
    sign a i = chi (lagProd (univ.map a) (a i)) := by
  unfold sign lagProd chi
  rw [← Finset.map_erase,prod_map,map_prod]
  push_cast
  rfl

theorem population_eval (X : Finset K) (y : K) :
    population X y = chi (∏ x ∈ X, (y-x)) := by
  unfold population chi
  rw [map_prod]
  push_cast
  rfl

theorem population_sum (X : Finset K) :
    ∑ y ∈ univ \ X, population X y = ∑ y : K, chi (∏ x ∈ X, (y-x)) := by
  rw [← sum_sdiff (subset_univ X) (f := fun y => chi (∏ x ∈ X, (y-x))),
    sum_eq_zero (s := X) (fun y hy => by rw [prod_eq_zero hy (sub_self y)]; simp [chi]),add_zero]
  exact sum_congr rfl fun _ _ => population_eval _ _

theorem cost_ordered {r : ℕ} (hr : r ≤ Fintype.card K) :
    cost K n r = avg univ fun a : Fin r ↪ K =>
      |sample (univ \ univ.map a) (population (univ.map a)) (n-r)| :=
  (tuple_avg hr (fun X => |sample (univ \ X) (population X) (n-r)|)).symm

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Cuts
