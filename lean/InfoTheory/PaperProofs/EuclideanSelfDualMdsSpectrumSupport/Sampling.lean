module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum

open Finset Real
variable {α : Type*} [DecidableEq α]

/-- Double counting along the edges of the subset lattice. -/
theorem insert_erase_sum (T : Finset α) (j : ℕ) (f : Finset α → α → ℝ) :
    ∑ S ∈ T.powersetCard j, ∑ x ∈ T \ S, f S x =
      ∑ U ∈ T.powersetCard (j+1), ∑ x ∈ U, f (U.erase x) x := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1,p.2⟩) (fun p _ => ⟨p.1.erase p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S,x⟩ h
    obtain ⟨hs,hx⟩ := mem_sigma.mp h
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp hs
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hx
    simp only [mem_sigma,mem_powersetCard]
    exact ⟨
      ⟨insert_subset ht hu,by rw [card_insert_of_notMem (show x ∉ S from hn),show S.card = j from hc]⟩,mem_insert_self _ _⟩
  · rintro ⟨U,x⟩ h
    obtain ⟨hu,hx⟩ := mem_sigma.mp h
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp hu
    simp only [mem_sigma,mem_powersetCard]
    exact ⟨
      ⟨(erase_subset _ _).trans ht,by rw [card_erase_of_mem (show x ∈ U from hx),show U.card = j+1 from hc]; omega⟩,
      mem_sdiff.mpr ⟨ht hx,notMem_erase _ _⟩⟩
  · rintro ⟨S,x⟩ h
    simp [(mem_sdiff.mp (mem_sigma.mp h).2).2]
  · rintro ⟨U,x⟩ h
    simp [(mem_sigma.mp h).2]
  · rintro ⟨S,x⟩ h
    simp [(mem_sdiff.mp (mem_sigma.mp h).2).2]

def rawProduct (T : Finset α) (z : α → ℝ) (j : ℕ) :=
  ∑ S ∈ T.powersetCard j, ∏ x ∈ S, z x

/-- Mean product from a uniform j-subset of the labeled population. -/
def sample (T : Finset α) (z : α → ℝ) (j : ℕ) :=
  rawProduct T z j / T.card.choose j

variable {T : Finset α} {z : α → ℝ}

theorem product_recurrence (hz : ∀ x ∈ T, z x ^ 2 = 1) (j : ℕ) :
    (∑ x ∈ T, z x) * rawProduct T z (j+1) =
      ((j:ℝ)+2) * rawProduct T z (j+2) + ((T.card:ℝ)-j) * rawProduct T z j := by
  have hout := insert_erase_sum T (j+1) (fun S x => z x * ∏ y ∈ S, z y)
  have hin := insert_erase_sum T j (fun S _ => ∏ y ∈ S, z y)
  unfold rawProduct
  rw [mul_sum]
  calc
    _ = (∑ S ∈ T.powersetCard (j+1), ∑ x ∈ T \ S, z x * ∏ y ∈ S, z y) +
        ∑ S ∈ T.powersetCard (j+1), ∑ x ∈ S, ∏ y ∈ S.erase x, z y := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun S hS => ?_
      have hs := (mem_powersetCard.mp hS).1
      rw [← sum_sdiff (f := z) hs,add_mul,sum_mul,sum_mul]
      congr 1
      refine sum_congr rfl fun x hx => ?_
      rw [← mul_prod_erase S z hx, ← mul_assoc,← sq,hz _ (hs hx),one_mul]
    _ = _ := by
      rw [hout,← hin,mul_sum,mul_sum]
      congr 1
      · refine sum_congr rfl fun S hS => ?_
        have hs := (mem_powersetCard.mp hS).2
        rw [sum_congr rfl (fun x hx => mul_prod_erase S z hx),sum_const,nsmul_eq_mul,hs]
        push_cast
        ring
      · refine sum_congr rfl fun S hS => ?_
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
        rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),hc]

theorem sample_recurrence (hz : ∀ x ∈ T, z x ^ 2 = 1) {j : ℕ} (hj : j+2 ≤ T.card) :
    ((T.card:ℝ)-j-1) * sample T z (j+2) =
      (∑ x ∈ T, z x) * sample T z (j+1) - ((j:ℝ)+1) * sample T z j := by
  have hh (i : ℕ) (hi : i ≤ T.card) : rawProduct T z i = T.card.choose i * sample T z i :=
    (mul_div_cancel₀ _ (by exact_mod_cast (Nat.choose_pos hi).ne' : (T.card.choose i : ℝ) ≠ 0)).symm
  have hn (i : ℕ) (hi : i ≤ T.card) :
      (T.card.choose (i+1):ℝ) * (i+1:ℝ) = T.card.choose i * (T.card-i:ℝ) := by
    have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq T.card i)
    push_cast [hi] at he
    exact he
  have h := product_recurrence hz j
  rw [hh _ hj,hh _ (by omega : j+1 ≤ T.card),hh _ (by omega : j ≤ T.card)] at h
  have h1 := hn j (by omega)
  have h2 := hn (j+1) (by omega)
  push_cast at h2
  have hp : 0 < (T.card.choose (j+1):ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j+1 ≤ T.card)
  apply mul_left_cancel₀ hp.ne'
  linear_combination -h - sample T z (j+2) * h2 + sample T z j * h1

omit [DecidableEq α] in
theorem sample_unit (hz : ∀ x ∈ T, z x ^ 2 = 1) (j : ℕ) :
    |sample T z j| ≤ 1 := by
  have hs : |rawProduct T z j| ≤ T.card.choose j := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ = ∑ _S ∈ T.powersetCard j, (1:ℝ) := by
        refine sum_congr rfl fun S hS => ?_
        rw [abs_prod]
        refine prod_eq_one fun x hx => ?_
        rcases sq_eq_one_iff.mp (hz _ ((mem_powersetCard.mp hS).1 hx)) with h | h <;> simp [h]
      _ ≤ (T.card.choose j:ℝ) := by simp
  unfold sample
  rw [abs_div,abs_of_nonneg (show (0 : ℝ) ≤ T.card.choose j by positivity)]
  exact div_le_one_of_le₀ hs (by positivity)


/-- Lemma 2(ii). The population can distinguish equal signs by their labels. -/
theorem sample_bound (hz : ∀ x ∈ T, z x ^ 2 = 1) {m : ℕ}
    (hm : 1 ≤ m) (hm' : m ≤ T.card) :
    |sample T z m| ≤ min 1
      ((|∑ x ∈ T, z x| / ((T.card:ℝ)-m+1) + √(((m:ℝ)-1)/((T.card:ℝ)-m+1)))^m) := by
  apply le_min (sample_unit hz m)
  let D := ∑ x ∈ T, z x
  let R := (T.card:ℝ)-m+1
  let a := |D|/R
  let b := √(((m:ℝ)-1)/R)
  let c := a+b
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm2 : (m:ℝ) ≤ T.card := by exact_mod_cast hm'
  have hr : 0 < R := by unfold R; linarith
  have hq : 0 < (T.card:ℝ) := by linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have he : |D| * c + ((m:ℝ)-1) ≤ R*c^2 := by
    have ha' : R*a = |D| := mul_div_cancel₀ _ hr.ne'
    have hb' : R*b^2 = (m:ℝ)-1 := by
      unfold b
      rw [Real.sq_sqrt (div_nonneg (by linarith) hr.le),mul_div_cancel₀ _ hr.ne']
    rw [← ha',← hb']
    unfold c
    nlinarith [mul_nonneg (mul_nonneg hr.le ha) hb]
  have h (j : ℕ) (hj : j ≤ m) : |sample T z j| ≤ c^j := by
    induction j using Nat.twoStepInduction with
    | zero => simp [sample,rawProduct]
    | one =>
      have he1 : sample T z 1 = D / T.card := by
        simp [sample,rawProduct,powersetCard_one,D]
      rw [he1,abs_div,abs_of_pos hq,pow_one]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) hr (by unfold R; linarith)).trans
        (le_add_of_nonneg_right hb)
    | more j ih ih' =>
      have hj' : (j:ℝ)+2 ≤ m := by exact_mod_cast hj
      have ht : R ≤ (T.card:ℝ)-j-1 := by unfold R; linarith
      apply le_of_mul_le_mul_left _ hr
      calc
        _ ≤ ((T.card:ℝ)-j-1) * |sample T z (j+2)| :=
          mul_le_mul_of_nonneg_right ht (abs_nonneg _)
        _ = |D * sample T z (j+1) - ((j:ℝ)+1)*sample T z j| := by
          rw [← abs_of_pos (hr.trans_le ht),← abs_mul,sample_recurrence hz (hj.trans hm')]
        _ ≤ |D| * c^(j+1) + ((m:ℝ)-1)*c^j := by
          apply (abs_sub _ _).trans
          rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < j+1)]
          exact add_le_add (mul_le_mul_of_nonneg_left (ih' (by omega)) (abs_nonneg _))
            (mul_le_mul (by linarith) (ih (by omega)) (abs_nonneg _) (by linarith))
        _ = (|D| * c + ((m:ℝ)-1))*c^j := by ring
        _ ≤ R*c^2*c^j := mul_le_mul_of_nonneg_right he (by positivity)
        _ = R*c^(j+2) := by ring
  exact h m le_rfl

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum
