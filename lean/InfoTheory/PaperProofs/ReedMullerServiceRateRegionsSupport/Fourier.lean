module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Simplex
import Mathlib.Algebra.BigOperators.Field
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.TopOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Positive Fourier certificates for the simplex ratio
-/
@[expose] public section
open Finset
open scoped symmDiff
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r k : ℕ}

noncomputable def sign (A x : Cube m) : ℝ := if dot A x = 0 then 1 else -1

theorem sign_sum (A I : Cube m) :
    ∑ x ∈ I.powerset, sign A x = if A ⊆ Iᶜ then 2^I.card else 0 := by
  by_cases h : A ⊆ Iᶜ
  · rw [ite_eq_left h]
    have hs (x) (hx : x ∈ I.powerset) : sign A x = 1 := by
      have he : A ∩ x = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun j hj hj' =>
        mem_compl.mp (h hj) (mem_powerset.mp hx hj'))
      simp [sign,dot_eq,he]
    rw [sum_congr rfl hs]
    simp
  · obtain ⟨j,hj,hj'⟩ := not_subset.mp h
    have hh : (A ∩ I).Nonempty := ⟨j,mem_inter.mpr ⟨hj,by simpa using hj'⟩⟩
    have he (x) : sign A x = 2 * (if dot A x = 0 then (1:ℝ) else 0) - 1 := by
      unfold sign
      split <;> norm_num
    simp_rw [he]
    rw [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,sum_const,nsmul_eq_mul,
      nsmul_eq_mul,mul_one,mul_one,card_powerset,Nat.cast_pow,Nat.cast_ofNat,ite_eq_right h]
    have hd : ((plane I A).card : ℝ) * 2 = 2^I.card := by exact_mod_cast plane_half hh
    unfold plane at hd
    linarith

theorem sign_min {D : Finset (Cube m)} (hr : r < m) (hc : Degree (m-r-1) (bits D))
    (hz : ∅ ∈ D) (hd : D.card = 2^(r+1)) (A : Cube m) :
    0 ≤ ∑ x ∈ D, sign A x := by
  have hne : bits D ∅ * (1 + dot A ∅) ≠ 0 := by simp [bits,hz,dot_eq]
  have h := min_weight (mask_degree hc A) ⟨∅,hne⟩
  rw [show m - (m-r-1+1) = r by omega] at h
  have h₁ : 2^r ≤ (D.filter fun x => dot A x = 0).card := by
    apply h.trans
    apply card_le_card
    intro x hx
    have hh := (mem_filter.mp hx).2
    apply mem_filter.mpr
    refine ⟨by by_contra he; simp [bits,he] at hh,?_⟩
    by_contra he
    have he' := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ he
    simp [he',CharTwo.add_self_eq_zero] at hh
  have he (x) : sign A x = 2*(if dot A x = 0 then (1:ℝ) else 0) - 1 := by
    unfold sign
    split <;> norm_num
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,mul_one,mul_one,hd,pow_succ]
  have h₂ : (2:ℝ)^r ≤ (D.filter fun x => dot A x = 0).card := by exact_mod_cast h₁
  push_cast
  linarith

noncomputable def fourier (m k : ℕ) (x : Cube m) :=
  (∑ A ∈ layer m k, sign A x) / (m.choose k : ℝ)

theorem fourier_sum (k : ℕ) (I : Cube m) :
    ∑ x ∈ I.powerset, fourier m k x = 2^I.card * (m-I.card).choose k / (m.choose k : ℝ) := by
  unfold fourier
  rw [← sum_div,sum_comm]
  simp_rw [sign_sum]
  have he : (layer m k).filter (fun A => A ⊆ Iᶜ) = Iᶜ.powersetCard k := by
    ext x
    simp [layer,mem_powersetCard,and_comm]
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,card_powersetCard,card_compl,Fintype.card_fin,mul_comm]

theorem fourier_invariant {x y : Cube m} (he : x.card = y.card) :
    fourier m k x = fourier m k y := by
  obtain ⟨g,rfl⟩ := coord_perm he
  have heq : (layer m k).image g.finsetCongr = layer m k := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ g.finsetCongr.injective])
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    simpa [layer] using hv
  unfold fourier
  congr 1
  conv_rhs => rw [← heq,sum_image g.finsetCongr.injective.injOn]
  refine sum_congr rfl fun A _ => ?_
  have h : g.finsetCongr (A ∩ x) = g.finsetCongr A ∩ g.finsetCongr x := by
    ext; simp
  simp only [sign,dot_eq,← h]; simp

theorem fourier_zero (hk : k ≤ m) : fourier m k ∅ = 1 := by
  have he : (0:ℝ) < m.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  simp [fourier,sign,dot_eq,layer_card,he.ne']

theorem fourier_flip (A x : Cube m) (j : Fin m) :
    sign A (x ∆ {j}) = (if j ∈ A then -1 else 1) * sign A x := by
  by_cases hj : j ∈ A
  · unfold sign
    rw [dot_translate hj,ite_eq_left hj]
    by_cases he : dot A x = 0
    · simp [he]
    have h₁ := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ he
    simp [h₁,CharTwo.add_self_eq_zero]
  · have hh : A ∩ (x ∆ {j}) = A ∩ x := by
      ext
      simp only [mem_inter,mem_symmDiff,mem_singleton]
      grind
    simp [sign,dot_eq,hh,hj]

theorem fourier_eigen (k : ℕ) (x : Cube m) :
    ∑ j : Fin m, fourier m k (x ∆ {j}) = (m-2*(k:ℝ))*fourier m k x := by
  unfold fourier
  rw [← sum_div,sum_comm,← mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro A hA
  have he : A.card = k := (mem_filter.mp hA).2
  simp_rw [fourier_flip]
  rw [← sum_mul]
  have h (j) : (if j ∈ A then (-1:ℝ) else 1) = 1 - 2*(if j ∈ A then 1 else 0) := by
    split <;> norm_num
  simp_rw [h]
  rw [sum_sub_distrib,← mul_sum,← sum_filter,show univ.filter (fun j => j ∈ A) = A by ext; simp]
  simp [he]

noncomputable def spectrum (m k j : ℕ) :=
  if h : ∃ x : Cube m, x.card = j then fourier m k h.choose else 0

theorem fourier_value (k : ℕ) (x : Cube m) :
    fourier m k x = spectrum m k x.card := by
  unfold spectrum
  split
  · rename_i h; exact fourier_invariant h.choose_spec.symm
  · rename_i h; exact (h ⟨x,rfl⟩).elim

theorem spectrum_zero (hk : k ≤ m) : spectrum m k 0 = 1 := by
  simpa using (fourier_value k (∅ : Cube m)).symm.trans (fourier_zero hk)

theorem spectrum_recurrence (k : ℕ) {j : ℕ} (hj : j < m) :
    (m - (j:ℝ)) * spectrum m k (j+1) =
      (m - 2*(k:ℝ)) * spectrum m k j - j * spectrum m k (j-1) := by
  obtain ⟨x,_,hx⟩ := exists_subset_card_eq (show j ≤ (univ : Cube m).card by simpa using hj.le)
  have h := fourier_eigen k x
  have hi (i) : fourier m k (x ∆ {i}) =
      if i ∈ x then spectrum m k (j-1) else spectrum m k (j+1) := by
    rw [fourier_value]
    by_cases he : i ∈ x
    · rw [ite_eq_left he,show x ∆ {i} = x.erase i by
        ext; simp only [mem_symmDiff,mem_singleton,mem_erase]; grind,
        card_erase_of_mem he,hx]
    · rw [ite_eq_right he,show x ∆ {i} = insert i x by
        ext; simp only [mem_symmDiff,mem_singleton,mem_insert]; grind,
        card_insert_of_notMem he,hx]
  simp_rw [hi] at h
  rw [sum_ite,show univ.filter (fun i => i ∈ x) = x by ext; simp,
    show univ.filter (fun i => i ∉ x) = xᶜ by ext; simp,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_compl,Fintype.card_fin,hx,
    Nat.cast_sub hj.le,fourier_value,hx] at h
  linarith

theorem spectrum_symm (he : Even k) {j : ℕ} (hj : j ≤ m) :
    spectrum m k (m-j) = spectrum m k j := by
  obtain ⟨x,_,hx⟩ := exists_subset_card_eq (show j ≤ (univ : Cube m).card by simpa)
  rw [← hx,show m - x.card = xᶜ.card by rw [card_compl,Fintype.card_fin],← fourier_value,← fourier_value]
  unfold fourier
  congr 1
  apply sum_congr rfl
  intro A hA
  have heq : A ∩ xᶜ = A \ x := by ext; simp
  have hsum := card_sdiff_add_card_inter A x
  rw [show A.card = k from (mem_filter.mp hA).2] at hsum
  have h₀ : (k : ZMod 2) = 0 := by
    obtain ⟨n,rfl⟩ := he
    rw [Nat.cast_add,CharTwo.add_self_eq_zero]
  have h₁ : ((A \ x).card : ZMod 2) = (A ∩ x).card := by
    apply add_right_cancel (b := ((A ∩ x).card : ZMod 2))
    rw [CharTwo.add_self_eq_zero,← Nat.cast_add,hsum,h₀]
  simp [sign,dot_eq,heq,h₁]

theorem spectrum_step {j : ℕ} (hj : j < m) {b b' c : ℝ}
    (hj' : |spectrum m k j| ≤ b) (hj'' : |spectrum m k (j-1)| ≤ b')
    (hs : |m - 2*(k:ℝ)| *b + j*b' ≤ (m - (j:ℝ))*c) :
    |spectrum m k (j+1)| ≤ c := by
  have hp : 0 < m - (j:ℝ) := sub_pos.mpr (by exact_mod_cast hj)
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,spectrum_recurrence k hj,abs_of_pos hp]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hj' (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hj'' (Nat.cast_nonneg _))).trans hs

theorem spectrum_middle (hm : 64 ≤ m) (hk : k ≤ m) (hd : |m - 2*(k:ℝ)| ≤ 5)
    {j : ℕ} (hj : 2 ≤ j) (hu : 2*j ≤ m+1) :
    |spectrum m k j| ≤ (7/6)/(m:ℝ) := by
  have hm' : (64:ℝ) ≤ m := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by linarith
  have h₁ : spectrum m k 1 = (m-2*(k:ℝ))/m := by
    have h := spectrum_recurrence k (show 0 < m by omega)
    simp [spectrum_zero hk] at h
    rw [eq_div_iff mp.ne',mul_comm]
    exact h
  have h₂ : |spectrum m k 2| ≤ (7/6)/(m:ℝ) := by
    have h := spectrum_recurrence k (show 1 < m by omega)
    simp only [Nat.cast_one,Nat.reduceAdd,Nat.reduceSub,h₁,spectrum_zero hk,one_mul] at h
    have hp : 0 < (m:ℝ)-1 := by linarith
    rw [le_div_iff₀ mp]
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,← abs_of_pos hp,← abs_mul,h,abs_of_pos hp,← abs_of_pos mp,← abs_mul,
      abs_of_pos mp,sub_mul,mul_assoc,div_mul_cancel₀ _ mp.ne',one_mul]
    rw [abs_le] at hd ⊢
    constructor <;> nlinarith [sq_nonneg ((m:ℝ)-2*k)]
  have h₃ : |spectrum m k 3| ≤ (1/3)/(m:ℝ) := by
    apply spectrum_step (j := 2) (by omega) h₂ (show |spectrum m k 1| ≤ 5/m by
      rw [h₁,abs_div,abs_of_pos mp]; exact div_le_div_of_nonneg_right hd mp.le)
    push_cast
    field_simp
    linarith
  have h₄ : |spectrum m k 4| ≤ (1/3)/(m:ℝ) := by
    apply spectrum_step (j := 3) (by omega) h₃ h₂
    push_cast
    field_simp
    linarith
  have small (i : ℕ) (hi : 3 ≤ i) (hi' : 2*i+3 ≤ m) :
      |spectrum m k i| ≤ (1/3)/(m:ℝ) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      obtain _|i := i
      · omega
      by_cases h : i = 2
      · subst i; exact h₃
      by_cases h : i = 3
      · subst i; exact h₄
      apply spectrum_step (j := i) (by omega) (ih i (by omega) (by omega) (by omega))
        (ih (i-1) (by omega) (by omega) (by omega))
      have hu : 2*(i:ℝ)+5 ≤ m := by exact_mod_cast (show 2*i+5 ≤ m by omega)
      field_simp
      linarith
  have mid (i : ℕ) (hi : 3 ≤ i) (hi' : 2*i+1 ≤ m) :
      |spectrum m k i| ≤ (1/2)/(m:ℝ) := by
    by_cases h : 2*i+3 ≤ m
    · exact (small i hi h).trans (div_le_div_of_nonneg_right (by norm_num) mp.le)
    obtain _|i := i
    · omega
    apply spectrum_step (j := i) (by omega) (small i (by omega) (by omega))
      (small (i-1) (by omega) (by omega))
    have hu : 2*(i:ℝ)+3 ≤ m := by exact_mod_cast (show 2*i+3 ≤ m by omega)
    field_simp
    linarith
  by_cases h : j = 2
  · subst j; exact h₂
  by_cases h' : 2*j+1 ≤ m
  · exact (mid j (by omega) h').trans (div_le_div_of_nonneg_right (by norm_num) mp.le)
  obtain _|j := j
  · omega
  apply spectrum_step (j := j) (by omega) (mid j (by omega) (by omega))
    (mid (j-1) (by omega) (by omega))
  have hle : 2*(j:ℝ)+1 ≤ m := by exact_mod_cast (show 2*j+1 ≤ m by omega)
  field_simp
  linarith

noncomputable def cubeBias (m k l : ℕ) : ℝ :=
  (2:ℝ)^l * (m-l).choose k / m.choose k

theorem cube_step {l : ℕ} (hl : l < m) :
    cubeBias m k (l+1) * ((m:ℝ)-l) = cubeBias m k l * (2 * ((m-l-k : ℕ) : ℝ)) := by
  have hh := Nat.choose_mul_succ_eq (m-(l+1)) k
  rw [show m-(l+1)+1 = m-l by omega] at hh
  have he : (((m-(l+1)).choose k : ℝ)) * (m-l : ℕ) =
      ((m-l).choose k : ℝ) * (m-l-k : ℕ) := by exact_mod_cast hh
  rw [Nat.cast_sub hl.le] at he
  unfold cubeBias
  rw [pow_succ,div_mul_eq_mul_div,div_mul_eq_mul_div]
  congr 1
  rw [mul_assoc,he]
  ring

theorem bias_nonneg (m k l : ℕ) : 0 ≤ cubeBias m k l := by unfold cubeBias; positivity

theorem cube_step_bound (hk : m < 2*k) {l : ℕ} (hl : l < m) :
    cubeBias m k (l+1) ≤ cubeBias m k l ∧
    (4*l ≥ m → 3*cubeBias m k (l+1) ≤ 2*cubeBias m k l) := by
  have h := cube_step (k := k) hl
  have hp : 0 < (m:ℝ)-l := sub_pos.mpr (by exact_mod_cast hl)
  have hv : 2*((m-l-k:ℕ):ℝ) ≤ (m:ℝ)-l := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 2*(m-l-k)+l ≤ m by omega)
  refine ⟨(mul_le_mul_iff_left₀ hp).mp ?_,?_⟩
  · rw [h]; exact mul_le_mul_of_nonneg_left hv (bias_nonneg _ _ _)
  intro he
  have hh : 6*((m-l-k:ℕ):ℝ) + 2*l ≤ 2*m := by
    exact_mod_cast (show 6*(m-l-k)+2*l ≤ 2*m by omega)
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_le_mul_of_nonneg_left hh (bias_nonneg m k l)]

theorem bias_bound (hm : 64 ≤ m) (hr : m ≤ 2*r+1) (hk : m < 2*k) (hk' : k ≤ m)
    {l : ℕ} (hl : 1 ≤ l) (hl' : l < r) (hr' : r < m) :
    cubeBias m k l * ((2:ℝ)^(r+1))^2 ≤ (2^(r+1)-2^l)*(2^(r+1)-2*2^l) := by
  have hm' : (64:ℝ) ≤ m := by exact_mod_cast hm
  have hx : cubeBias m k 0 = 1 := by
    simp [cubeBias,(Nat.cast_pos.mpr (Nat.choose_pos hk') : 0 < (m.choose k : ℝ)).ne']
  have mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m) : cubeBias m k j ≤ cubeBias m k i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (cube_step_bound hk (by omega : j < m)).1.trans (ih (by omega))
  let Q := (2:ℝ)^(r+1)
  let s := (2:ℝ)^l
  have hp : 0 < Q := by unfold Q; positivity
  have hs : 0 < s := by unfold s; positivity
  change cubeBias m k l * Q^2 ≤ (Q-s)*(Q-2*s)
  by_cases hsmall : 16*l < 5*m
  · have hpow (n : ℕ) (hn : 7 ≤ n) : 12*(n:ℝ) ≤ 2^n := by
      induction n,hn using Nat.le_induction with
      | base => norm_num
      | succ n h ih =>
        rw [Nat.cast_succ,pow_succ]
        have h' : (7:ℝ) ≤ n := by exact_mod_cast h
        linarith
    have hq : 3*m*s ≤ Q := by
      have he : 3*(m:ℝ) ≤ 2 * 2^(r-l) := by
        have hle : 3*(m:ℝ) ≤ 24*((r-l:ℕ):ℝ) := by exact_mod_cast (show 3*m ≤ 24*(r-l) by omega)
        linarith [hpow (r-l) (by omega)]
      have hle := mul_le_mul_of_nonneg_right he hs.le
      unfold s at hle
      rw [mul_assoc (2:ℝ),← pow_add,show r-l+l = r by omega,mul_comm (2:ℝ)] at hle
      unfold Q
      rwa [pow_succ]
    have hb : cubeBias m k l * m ≤ m-1 := by
      have h₁ := cube_step (k := k) (show 0 < m by omega)
      rw [hx,Nat.cast_zero,sub_zero,Nat.sub_zero,one_mul] at h₁
      have h₂ : 2*((m-k:ℕ):ℝ)+1 ≤ m := by exact_mod_cast (show 2*(m-k)+1 ≤ m by omega)
      linarith [mul_le_mul_of_nonneg_right (mono 1 l hl (by omega)) (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by linarith)
    linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg Q),
      mul_le_mul_of_nonneg_right hq hp.le,mul_nonneg (Nat.cast_nonneg m) (sq_nonneg s)]
  · have hq : 4*s ≤ Q := by
      unfold s Q
      rw [show (4:ℝ) = 2^2 by norm_num,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h₁ := (cube_step_bound hk (show l-3 < m by omega)).2 (by omega)
    have h₂ := (cube_step_bound hk (show l-2 < m by omega)).2 (by omega)
    have h₃ := (cube_step_bound hk (show l-1 < m by omega)).2 (by omega)
    rw [show l-3+1=l-2 by omega] at h₁
    rw [show l-2+1=l-1 by omega] at h₂
    rw [show l-1+1=l by omega] at h₃
    have hb : 8*cubeBias m k l ≤ 3 := by linarith [mono 0 (l-3) (by omega) (by omega)]
    linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg Q),
      mul_nonneg (show 0 ≤ Q-4*s by linarith) (show 0 ≤ 5*Q-4*s by linarith)]

theorem simplex_price (hr : 2 ≤ r) (hm : r+2 ≤ m)
    (f : Cube m → ℝ) (hf : ∀ x, 0 ≤ f x)
    (ht : ∑ x,f x = 2^m)
    (hz : f ∅ = 2^(r+1) - 2^m/intercept r m 0)
    (hv : ∀ I : Object r m, ∑ x ∈ I.val.powerset, f x ≤ 2^(r+1) - 2^m/intercept r m I.val.card)
    (hd : ∀ D : Finset (Cube m), ∅ ∈ D → Degree (m-r-1) (bits D) →
      2^(r+1) ≤ ∑ x ∈ D, f x) :
    IsGreatest (monomialRatios r m) (targetRatio r m) := by
  let N := (2:ℝ)^m
  let p := fun I : Object r m => N/intercept r m I.val.card
  let w := fun x : Cube m => if x = ∅ then N/intercept r m 0 else f x
  have hr' : r < m := by omega
  have hN : 0 < N := by unfold N; positivity
  have h₀ := intercept_pos hr' (Nat.zero_le r)
  have hw (x) : 0 ≤ w x := by
    unfold w
    split
    · exact (div_pos hN h₀).le
    exact hf x
  have hdual : Dual (monomial r m) w p := by
    intro I R hR
    by_cases h : ∅ ∈ R
    · apply le_trans _ (single_le_sum (f := w) (fun x _ => hw x) h)
      rw [show w ∅ = N/intercept r m 0 by simp [w]]
      apply div_le_div_of_nonneg_left hN.le h₀
      have hi := pow_step I.property
      have h₁ : (1:ℝ) ≤ 2^I.val.card := one_le_pow₀ (by norm_num)
      have h₂ : (2:ℝ)^(r+1) ≤ 2^m := pow_le_pow_right₀ (by norm_num) (by omega)
      have h₃ := pow_step (Nat.zero_le r)
      unfold intercept
      rw [add_le_add_iff_left,div_le_div_iff₀ h₃ hi,pow_zero]
      linarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
    let D := R ∆ I.val.powerset
    have hdeg : Degree (m-r-1) (bits D) := by
      have he : bits D = fun x => bits R x + bits I.val.powerset x := by
        funext x
        by_cases a : x ∈ R <;> by_cases b : x ∈ I.val.powerset <;>
          simp [D,bits,mem_symmDiff,a,b,CharTwo.add_self_eq_zero]
      rw [he]
      exact (coset I hr').mp hR
    have h₁ := hd D (by simp [D,mem_symmDiff,h]) hdeg
    have h₂ : ∑ x ∈ D, f x ≤ ∑ x ∈ R, f x + ∑ x ∈ I.val.powerset, f x := by
      have hh := sum_le_sum_of_subset_of_nonneg
        (show D ⊆ R ∪ I.val.powerset from symmDiff_subset_union) (f := f) (fun x _ _ => hf x)
      linarith [sum_union_inter (s₁ := R) (s₂ := I.val.powerset) (f := f),
        sum_nonneg (s := R ∩ I.val.powerset) (fun x _ => hf x)]
    have he : ∑ x ∈ R, w x = ∑ x ∈ R, f x := by
      apply sum_congr rfl
      intro x hx
      exact ite_eq_right (show x ≠ ∅ by rintro rfl; contradiction)
    rw [he]
    unfold p N
    linarith [hv I]
  have hsum : ∑ x,w x = N*targetRatio r m := by
    have he (x) : w x = f x + if x = ∅ then N/intercept r m 0 - f ∅ else 0 := by
      by_cases h : x = ∅ <;> simp [h,w]
    simp_rw [he]
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),ht,hz]
    unfold targetRatio N
    field_simp
    ring
  refine ⟨ratio_lower hr hm,?_⟩
  rintro z ⟨a,ha,rfl⟩
  apply le_of_mul_le_mul_left _ hN
  rw [mul_sum,← hsum]
  have h := hdual.bound hw ha
  simpa only [mul_one,p,div_mul_eq_mul_div,mul_div_assoc] using h

theorem lower_gap (hm : 64 ≤ m) (hr : m ≤ 2*r+1) : 48 * m ≤ 2^r := by
  have hh (n : ℕ) (hn : 32 ≤ n) : 48 * (2*n+1) ≤ 2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n h ih =>
      rw [pow_succ]
      omega
  exact (Nat.mul_le_mul_left _ hr).trans (hh r (by omega))

theorem fourier_large_word (hm : 64 ≤ m) (hr : m ≤ 2*r+1) (hk : k ≤ m)
    (he : Even k) (hd : |(m:ℝ)-2*k| ≤ 5) {T : ℝ} (ht : 0 ≤ T)
    (ht' : 4*T ≤ m) (hf : ∀ x, 0 ≤ 1 + T * fourier m k x)
    {D : Finset (Cube m)} (hD : 3 * 2^r ≤ D.card) :
    2^(r+1) ≤ ∑ x ∈ D, (1 + T * fourier m k x) := by
  let E := layer m 1 ∪ layer m (m-1)
  have hE : E.card ≤ 2*m := by
    apply (card_union_le _ _).trans
    rw [layer_card,layer_card,Nat.choose_symm (show 1 ≤ m by omega),Nat.choose_one_right]
    omega
  have hb {j : ℕ} (hj : j ≤ m) (h1 : j ≠ 1) (h2 : j ≠ m-1) :
      17/24 ≤ 1 + T*spectrum m k j := by
    by_cases h0 : j = 0
    · rw [h0,spectrum_zero hk]; linarith
    by_cases hl : j = m
    · rw [hl,show spectrum m k m = 1 by
        simpa [spectrum_zero hk] using spectrum_symm he (show 0 ≤ m by omega)]
      linarith
    have hs : |spectrum m k j| ≤ (7/6)/(m:ℝ) := by
      by_cases h : 2*j ≤ m+1
      · exact spectrum_middle hm hk hd (by omega) h
      rw [← spectrum_symm he hj]
      exact spectrum_middle hm hk hd (by omega) (by omega)
    have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hh := mul_le_mul_of_nonneg_left (abs_le.mp hs).1 ht
    have ht'' : T*((7/6)/m) ≤ 7/24 := by
      rw [← mul_div_assoc,div_le_iff₀ mp]
      linarith
    linarith
  have hs (x) (hx : x ∈ D \ E) : 17/24 ≤ 1 + T*fourier m k x := by
    have hn := (mem_sdiff.mp hx).2
    simp only [E,mem_union,layer,mem_filter,mem_univ,true_and,not_or] at hn
    rw [fourier_value]
    exact hb (by simpa using card_le_univ x) hn.1 hn.2
  have hc : 3*2^r - 2*m ≤ (D \ E).card := by
    have h := card_sdiff_add_card_inter D E
    have he := card_le_card (show D ∩ E ⊆ E from inter_subset_right)
    omega
  have hc' : 3*(2:ℝ)^r ≤ (D \ E).card + 2*(m:ℝ) := by
    exact_mod_cast (show 3*2^r ≤ (D \ E).card + 2*m by omega)
  have hl : 48*(m:ℝ) ≤ 2^r := by exact_mod_cast lower_gap hm hr
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show D \ E ⊆ D from sdiff_subset)
    (fun x _ _ => hf x))
  apply le_trans _ (sum_le_sum hs)
  rw [sum_const,nsmul_eq_mul,pow_succ]
  linarith

theorem spectrum_pos (hm : 64 ≤ m) (hk : k ≤ m) (he : Even k)
    (hd : |(m:ℝ)-2*k| ≤ 5) {T : ℝ} (ht : 0 ≤ T)
    (ht' : 4*T ≤ m) (hd' : T*|(m:ℝ)-2*k| ≤ m) (x : Cube m) :
    0 ≤ 1 + T*fourier m k x := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have aux (j : ℕ) (hj : 2*j ≤ m+1) : 0 ≤ 1 + T*spectrum m k j := by
    rcases j with _|j
    · rw [spectrum_zero hk]; linarith
    rcases j with _|j
    · have h := spectrum_recurrence k (show 0 < m by omega)
      simp [spectrum_zero hk] at h
      apply nonneg_of_mul_nonneg_left _ mp
      have h' := mul_le_mul_of_nonneg_left (neg_le_abs ((m:ℝ)-2*k)) ht
      linarith [congrArg (fun t => T*t) h]
    have h := spectrum_middle hm hk hd (j := j+2) (by omega) hj
    have hh := mul_le_mul_of_nonneg_left (abs_le.mp h).1 ht
    have ht'' : T*((7/6)/m) ≤ 1 := by
      rw [← mul_div_assoc,div_le_iff₀ mp]
      linarith
    linarith
  rw [fourier_value]
  by_cases h : 2*x.card ≤ m+1
  · exact aux _ h
  have hh := card_le_univ x
  rw [Fintype.card_fin] at hh
  rw [← spectrum_symm he hh]
  exact aux _ (by omega)

theorem positive_dual (hm : 64 ≤ m) (hr : m ≤ 2*r+1) (hr' : r+2 ≤ m)
    (hN : 16*(2:ℝ)^(2*r) ≤ m*2^m) :
    IsGreatest (monomialRatios r m) (targetRatio r m) := by
  let k := if m = 2*r+1 then 2*((m+1)/4+1) else 2*(m/4+1)
  have hke : Even k := by unfold k; split <;> exact even_two_mul _
  have hk : k ≤ m := by unfold k; split <;> omega
  have hk' : m < 2*k := by unfold k; split <;> omega
  have hkr : m-r < k := by unfold k; split <;> omega
  have h₅ : |(m:ℝ)-2*k| ≤ 5 := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hk'.le)),sub_le_iff_le_add]
    exact_mod_cast (show 2*k ≤ 5+m by unfold k; split <;> omega)
  let Q := (2:ℝ)^(r+1)
  let N := (2:ℝ)^m
  let A := intercept r m 0
  let T := Q-1-N/A
  let f (x) := 1 + T * fourier m k x
  have h₀ : 0 < A := intercept_pos (by omega) (Nat.zero_le _)
  have h₁ : (64:ℝ) ≤ m := by exact_mod_cast hm
  have hq : 2 ≤ Q := le_self_pow₀ (by norm_num) (by omega)
  have hn : 0 < N := by unfold N; positivity
  have hid : (Q-1)*A = N+Q-2 := by simpa [Q,N,A] using intercept_id r m 0 (by omega)
  have ht : 0 ≤ T := by
    unfold T
    rw [sub_nonneg,div_le_iff₀ h₀]
    linarith
  have htq : T*(N+Q-2) ≤ Q^2 := by
    rw [← hid]
    unfold T
    rw [sub_mul,mul_left_comm (N/A),div_mul_cancel₀ _ h₀.ne',← mul_assoc]
    linarith [congrArg (fun x => (Q-1)*x) hid]
  have htn : T*N ≤ Q^2 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr hq)]
  have hQ : Q^2 = 4*(2:ℝ)^(2*r) := by
    unfold Q
    rw [pow_succ _ r,mul_pow,← pow_mul,mul_comm r 2]
    ring
  have ht' : 4*T ≤ m := by
    apply le_of_mul_le_mul_right _ hn
    rw [hQ] at htn
    unfold N at *
    linarith
  have hd' : T*|(m:ℝ)-2*k| ≤ m := by
    by_cases h : m = 2*r+1
    · have hu : T ≤ 2 := by
        apply le_of_mul_le_mul_right _ hn
        rw [hQ] at htn
        unfold N at *
        rw [h,pow_succ] at htn ⊢
        linarith
      nlinarith
    have h₄ : |(m:ℝ)-2*k| ≤ 4 := by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hk'.le)),sub_le_iff_le_add]
      exact_mod_cast (show 2*k ≤ 4+m by unfold k; split <;> omega)
    nlinarith
  have hf : ∀ x, 0 ≤ f x := spectrum_pos hm hk hke h₅ ht ht' hd'
  apply simplex_price (by omega) hr' f hf
  · have hs := fourier_sum k (univ : Cube m)
    rw [show (univ : Cube m).powerset = univ by ext; simp,card_univ,Fintype.card_fin,
      Nat.sub_self,Nat.choose_eq_zero_of_lt (show 0 < k by omega),Nat.cast_zero,mul_zero,zero_div] at hs
    unfold f
    rw [sum_add_distrib,← mul_sum,hs]
    simp
  · unfold f
    rw [fourier_zero hk]
    change 1+T*1 = Q-N/A
    unfold T
    ring
  · intro I
    let l := I.val.card
    let s := (2:ℝ)^l
    have hl : l ≤ r := I.property
    have hs : 0 < s := by unfold s; positivity
    have hs' : 2*s ≤ Q := by
      unfold s Q
      rw [mul_comm,pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by norm_num)
    unfold f
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_powerset,Nat.cast_pow,
      Nat.cast_ofNat,← mul_sum,fourier_sum]
    change s + T*cubeBias m k l ≤ Q - N/intercept r m l
    by_cases hl₀ : l = 0
    · rw [show s = 1 by simp [s,hl₀],hl₀]
      have he : cubeBias m k 0 = 1 := by
        simp [cubeBias,(Nat.cast_pos.mpr (Nat.choose_pos hk) : 0 < (m.choose k : ℝ)).ne']
      rw [he]
      unfold T A
      linarith
    have hb : cubeBias m k l * Q^2 ≤ (Q-s)*(Q-2*s) := by
      by_cases he : l = r
      · have hz : cubeBias m k l = 0 := by simp [cubeBias,he,Nat.choose_eq_zero_of_lt hkr]
        rw [hz,zero_mul]
        exact mul_nonneg (by linarith) (by linarith)
      exact bias_bound hm hr hk' hk (by omega) (by omega) (by omega)
    let B := intercept r m l
    have hid' : (Q-s)*B = N+Q-2*s := intercept_id _ _ _ hl
    have hp : 0 < B := intercept_pos (by omega) hl
    have hb' := bias_nonneg m k l
    have hsl : 1 ≤ s := one_le_pow₀ (by norm_num)
    have hstep : T*cubeBias m k l*(N+Q-2*s) ≤ (Q-s)*(Q-2*s) := by
      apply le_trans _ hb
      have he := mul_le_mul_of_nonneg_left htq hb'
      linarith [mul_nonneg (mul_nonneg ht hb') (sub_nonneg.mpr hsl)]
    rw [le_sub_comm,div_le_iff₀ hp]
    apply le_of_mul_le_mul_left _ (show 0 < Q-s by linarith)
    have he : (Q-(s+T*cubeBias m k l))*((Q-s)*B) =
        (Q-(s+T*cubeBias m k l))*(N+Q-2*s) := by rw [hid']
    linarith
  · intro D hz hd
    rw [show m-r-1 = m-(r+1) by omega] at hd
    by_cases h : 3*2^r ≤ D.card
    · exact fourier_large_word hm hr hk hke h₅ ht ht' hf h
    have hsize := second_weight (show r+1 ≤ m by omega) hd ⟨_,hz⟩ (by rw [pow_succ]; omega)
    rw [← Nat.sub_sub] at hd
    have hpos : 0 ≤ ∑ x ∈ D,fourier m k x := by
      unfold fourier
      rw [← sum_div,sum_comm]
      exact div_nonneg (sum_nonneg (fun A _ => sign_min (by omega) hd hz hsize A))
        (Nat.cast_nonneg _)
    unfold f
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,hsize,Nat.cast_pow,Nat.cast_ofNat]
    exact le_add_of_nonneg_right (mul_nonneg ht hpos)

/-- All large ambient dimensions in Theorem 2. The remaining
finite parameters below the parity threshold admit exact certificates. -/
theorem rho_large (hm : 64 ≤ m) (hr : 2 ≤ r) (hi : r+2 ≤ m)
    (h : 16*(2:ℝ)^(2*r) ≤ m*2^m ∨ 2*r ≤ m+1) :
    IsGreatest (monomialRatios r m) (targetRatio r m) := by
  by_cases hc : 2*r+2 ≤ m
  · exact ratio_tail hr hc
  apply positive_dual hm (by omega) hi
  rcases h with h|h
  · exact h
  have hm' : (64:ℝ) ≤ m := by exact_mod_cast hm
  have hpow : (2:ℝ)^(2*r) ≤ 2^(m+1) := pow_le_pow_right₀ (by norm_num) h
  rw [pow_succ] at hpow
  linarith [show 0 ≤ (2:ℝ)^m by positivity,mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ (2:ℝ)^m by positivity)]

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
