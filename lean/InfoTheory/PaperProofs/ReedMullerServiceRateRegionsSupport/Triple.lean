module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A three-layer price bound for codimension two

The spectral multiplier of the two outer layers is obtained from
the middle character by one step of the three-term recurrence.
For normals of weights one and two the multipliers coincide.
Every proper nonzero normal gives at least as much mass to its
hyperplane as these extremizers.
-/

@[expose] public section
open Finset
open scoped symmDiff
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r t k d : ℕ}

theorem layer_sign {k : ℕ} (hk : k ≤ m) (A : Cube m) :
    ∑ x ∈ layer m k, sign A x = (m.choose k:ℝ) * spectrum m k A.card := by
  have hp : (0:ℝ) < m.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hs (x) : sign A x = sign x A := by rw [sign,sign,dot_comm]
  simp_rw [hs]
  rw [← fourier_value,fourier,mul_div_cancel₀ _ hp.ne']

theorem reciprocity {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    spectrum m i j = spectrum m j i := by
  have aux {a b : ℕ} (ha : a ≤ m) :
      ∑ A ∈ layer m b, ∑ x ∈ layer m a, sign A x =
        (m.choose b:ℝ) * ((m.choose a:ℝ) * spectrum m a b) := by
    have h (A) (hA : A ∈ layer m b) : ∑ x ∈ layer m a, sign A x =
        (m.choose a:ℝ) * spectrum m a b := by rw [layer_sign ha,(mem_filter.mp hA).2]
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,layer_card]
  have hs (x A : Cube m) : sign x A = sign A x := by rw [sign,sign,dot_comm]
  have h := aux (b := j) hi
  rw [sum_comm] at h
  conv_lhs at h => arg 2; ext; arg 2; ext; rw [hs]
  rw [aux hj,mul_left_comm] at h
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne')
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne') h)).symm

theorem reflection {j : ℕ} (hj : j ≤ m) :
    spectrum m k (m-j) = (if (k : ZMod 2) = 0 then 1 else -1) * spectrum m k j := by
  obtain ⟨x,_,hx⟩ := exists_subset_card_eq (show j ≤ (univ : Cube m).card by simpa)
  have hs : fourier m k xᶜ = (if (k : ZMod 2) = 0 then 1 else -1) * fourier m k x := by
    unfold fourier
    rw [← mul_div_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro A hA
    have heq : A ∩ xᶜ = A \ x := by ext; simp
    have hsum := card_sdiff_add_card_inter A x
    rw [show A.card = k from (mem_filter.mp hA).2] at hsum
    have h₁ : ((A \ x).card : ZMod 2) = k + (A ∩ x).card := by
      rw [← hsum,Nat.cast_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    rw [sign,sign,dot_eq,dot_eq,heq,h₁]
    generalize (k : ZMod 2) = a
    generalize ((A ∩ x).card : ZMod 2) = b
    have ht : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases ht a with rfl|rfl <;> rcases ht b with rfl|rfl <;>
      simp [CharTwo.add_self_eq_zero]
  rw [fourier_value,fourier_value,card_compl,Fintype.card_fin,hx] at hs
  exact hs

noncomputable def price3 (d : ℕ) (a b : ℝ) (x : Cube m) :=
    a * (mark (layer m (d-1)) x + mark (layer m (d+1)) x) + b * mark (layer m d) x

theorem price3_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : Cube m) :
    0 ≤ price3 d a b x := by
  have h k : 0 ≤ mark (layer m k) x := by unfold mark; split <;> norm_num
  exact add_nonneg (mul_nonneg ha (add_nonneg (h _) (h _))) (mul_nonneg hb (h _))

theorem price3_integral (d : ℕ) (a b : ℝ) (f : Cube m → ℝ) :
    ∑ x, price3 d a b x * f x =
      a*((∑ x ∈ layer m (d-1), f x) + ∑ x ∈ layer m (d+1), f x) +
      b*(∑ x ∈ layer m d, f x) := by
  have he k : ∑ x, mark (layer m k) x * f x = ∑ x ∈ layer m k, f x := by
    simp [mark,ite_mul]
  simp_rw [price3,add_mul,mul_assoc,add_mul,sum_add_distrib,← mul_sum,sum_add_distrib,he]

theorem price3_count (d : ℕ) (a b : ℝ) (I : Cube m) :
    ∑ x ∈ I.powerset, price3 d a b x =
      a*((I.card.choose (d-1):ℝ) + I.card.choose (d+1)) + b*I.card.choose d := by
  have he k : ∑ x ∈ layer m k, mark I.powerset x = (I.card.choose k:ℝ) := by
    have hh : (layer m k).filter (fun x => x ∈ I.powerset) = I.powersetCard k := by
      ext; simp [layer,and_comm]
    simp only [mark,← sum_filter,hh,sum_const,nsmul_eq_mul,mul_one,card_powersetCard]
  have h := price3_integral d a b (mark I.powerset)
  simp_rw [he] at h
  simp only [mark,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter] at h
  exact h

theorem middle_counts (hn : m+1 = 2*d) (hd : 3 ≤ d) :
    m.choose (d-1) = m.choose d ∧
    (m.choose (d+1):ℝ) * (d+1:ℝ) = m.choose d * (d-1:ℝ) := by
  constructor
  · rw [show d-1 = m-d by omega,Nat.choose_symm (by omega)]
  have h := Nat.choose_succ_right_eq m d
  rw [show m-d = d-1 by omega] at h
  rw [show (d:ℝ)-1 = ((d-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega)]; norm_num]
  exact_mod_cast h

theorem full_mass (hn : m+1 = 2*d) (hd : 3 ≤ d) (a b : ℝ) :
    (∑ x : Cube m, price3 d a b x) * (d+1:ℝ) =
      (m.choose d:ℝ) * (2*d*a + (d+1:ℝ)*b) := by
  have h := price3_count d a b (univ : Cube m)
  simp only [powerset_univ,card_univ,Fintype.card_fin,(middle_counts hn hd).1] at h
  rw [h]
  linarith [congrArg (fun x => a*x) (middle_counts hn hd).2]

theorem price3_sign (hn : m+1 = 2*d) (hd : 3 ≤ d) (a b : ℝ) (A : Cube m) :
    let e := if (A.card : ZMod 2) = 0 then (1:ℝ) else -1
    (∑ x, price3 d a b x * sign A x) * (d+1:ℝ) =
      (m.choose d:ℝ) * (((m:ℝ)-2*A.card+e)*a + (d+1:ℝ)*b) * spectrum m d A.card := by
  have hA := card_le_univ A
  rw [Fintype.card_fin] at hA
  have hr := spectrum_recurrence A.card (show d < m by omega)
  have he := reflection (k := A.card) (show d ≤ m by omega)
  rw [show m-d = d-1 by omega] at he
  have hm : (m:ℝ)+1 = 2*d := by exact_mod_cast hn
  rw [price3_integral,layer_sign (by omega),layer_sign (by omega),layer_sign (by omega),
    (middle_counts hn hd).1,reciprocity (by omega) hA,reciprocity (by omega) hA,
    reciprocity (by omega) hA,he]
  dsimp only
  rw [show (m:ℝ)-(d:ℝ) = (d:ℝ)-1 by linarith,he] at hr
  linarith [congrArg (fun x => x*a*spectrum m A.card (d+1)) (middle_counts hn hd).2,
    congrArg (fun x => x*a*(m.choose d:ℝ)) hr]

theorem triple_bound (hn : m+1 = 2*d) (hd : 3 ≤ d)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 2*a ≤ b) {A : Cube m} (hA : A.card < m) :
    let W := ∑ x, price3 d a b x * sign A x
    0 ≤ m * (W * (d+1:ℝ)) +
       (m.choose d:ℝ) * (((m:ℝ)-3)*a + (d+1:ℝ)*b) := by
  let e := if (A.card : ZMod 2) = 0 then (1:ℝ) else -1
  have hm : (m:ℝ)+1 = 2*d := by exact_mod_cast hn
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hm' : 0 < (m:ℝ) := by linarith
  have hp : 0 ≤ (m.choose d:ℝ) * (((m:ℝ)-3)*a + (d+1:ℝ)*b) :=
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by linarith) ha)
      (mul_nonneg (by positivity) (by linarith)))
  dsimp only
  rw [price3_sign hn hd a b A]
  by_cases hz : A.card = 0
  · rw [hz,spectrum_zero (by omega)]
    simp only [Nat.cast_zero,ite_true,mul_zero,sub_zero]
    have : 0 ≤ b := by linarith
    exact add_nonneg (by positivity) hp
  have hC : 0 ≤ ((m:ℝ)-2*A.card+e)*a + (d+1:ℝ)*b := by
    have he : -1 ≤ e := by unfold e; split <;> norm_num
    have hc : (A.card:ℝ)+1 ≤ m := by exact_mod_cast hA
    linarith [mul_le_mul_of_nonneg_right (show -(2*((d:ℝ)+1)) ≤ m-2*(A.card:ℝ)+e
      by linarith) ha, mul_le_mul_of_nonneg_left hb (show 0 ≤ (d:ℝ)+1 by positivity)]
  have hC' : (m:ℝ)-2*A.card+e ≤ m-3 := by
    by_cases h : A.card = 1
    · simp [e,h]; linarith
    have hc : (2:ℝ) ≤ A.card := by exact_mod_cast (show 2 ≤ A.card by omega)
    have he : e ≤ 1 := by unfold e; split <;> norm_num
    linarith
  have hs : -1 ≤ (m:ℝ)*spectrum m d A.card := by
    have hu : |spectrum m d A.card| ≤ 1/(m:ℝ) := by
      have he : m = 2*(d-1)+1 := by omega
      have ht := middle_spectrum (t := d-1) (j := A.card) (by omega) (by omega) (by omega)
      rw [← he,Nat.sub_add_cancel (by omega : 1 ≤ d)] at ht
      have he' : (m:ℝ) = 2*((d-1:ℕ):ℝ)+1 := by exact_mod_cast he
      simpa only [← he'] using ht
    have hl := (abs_le.mp hu).1
    rw [← neg_div,div_le_iff₀ hm',mul_comm] at hl
    exact hl
  have h := mul_le_mul_of_nonneg_right hs (mul_nonneg (Nat.cast_nonneg (m.choose d)) hC)
  have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC' ha)
    (Nat.cast_nonneg (m.choose d) : (0:ℝ) ≤ _)
  change 0 ≤ m * ((m.choose d:ℝ) * (((m:ℝ)-2*A.card+e)*a + (d+1:ℝ)*b) *
    spectrum m d A.card) + _
  linarith

noncomputable def flatMass (d : ℕ) (a b : ℝ) (l : ℕ) :=
  a*((l.choose (d-1):ℝ) + l.choose (d+1)) + b*l.choose d

theorem mass_mono {l l' : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : l ≤ l') :
    flatMass d a b l ≤ flatMass d a b l' := by
  unfold flatMass
  have h (k) : (l.choose k:ℝ) ≤ l'.choose k := by exact_mod_cast Nat.choose_le_choose k hl
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (h _) (h _)) ha)
    (mul_le_mul_of_nonneg_left (h _) hb)

theorem triple_counts (hm : r+2 = m) (hn : m+1 = 2*d) (hd : 3 ≤ d) :
    2*(m:ℝ)*r.choose (d-1) = (m.choose d:ℝ)*d ∧
    2*(m:ℝ)*r.choose d = (m.choose d:ℝ)*(d-2:ℝ) ∧
    2*(m:ℝ)*(d+1:ℝ)*r.choose (d+1) = (m.choose d:ℝ)*(d-2:ℝ)*(d-3:ℝ) := by
  have h₁ : (m:ℝ)*(r+1).choose d = (m.choose d:ℝ)*(d-1:ℝ) := by
    have h := Nat.choose_mul_succ_eq (r+1) d
    rw [hm, show m-d=d-1 by omega,mul_comm] at h
    rw [show (d:ℝ)-1 = ((d-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega)]; norm_num]
    exact_mod_cast h
  have h₂ : (2*((d:ℝ)-1))*r.choose d = ((r+1).choose d:ℝ)*(d-2:ℝ) := by
    have h := Nat.choose_mul_succ_eq r d
    rw [show r+1-d=d-2 by omega,mul_comm] at h
    rw [show 2*((d:ℝ)-1) = ((r+1:ℕ):ℝ) by push_cast; linarith [show (r:ℝ)+3=2*d by exact_mod_cast (show r+3=2*d by omega)]]
    rw [show (d:ℝ)-2 = ((d-2:ℕ):ℝ) by rw [Nat.cast_sub (by omega)]; norm_num]
    exact_mod_cast h
  have h₃ : (r.choose (d+1):ℝ)*(d+1:ℝ) = (r.choose d:ℝ)*(d-3:ℝ) := by
    have h := Nat.choose_succ_right_eq r d
    rw [show r-d=d-3 by omega] at h
    rw [show (d:ℝ)-3 = ((d-3:ℕ):ℝ) by rw [Nat.cast_sub (by omega)]; norm_num]
    exact_mod_cast h
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h : 2*(m:ℝ)*r.choose d = (m.choose d:ℝ)*(d-2:ℝ) := by
    apply mul_left_cancel₀ (show (d:ℝ)-1 ≠ 0 by linarith)
    linarith [congrArg (fun x => x*((d:ℝ)-2)) h₁,congrArg (fun x => x*(m:ℝ)) h₂]
  have he : (r+1).choose d = r.choose (d-1) + r.choose d := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ d by omega)] using Nat.choose_succ_succ' r (d-1)
  rw [he,Nat.cast_add] at h₁
  refine ⟨by linarith,h,?_⟩
  linarith [congrArg (fun x => x*((d:ℝ)-3)) h,congrArg (fun x => x*(m:ℝ)) h₃]

theorem proper_mass (hm : r+2 = m) (hn : m+1 = 2*d) (hd : 3 ≤ d)
    {a b z : ℝ} (ha : 0 ≤ a) (hb : 2*a ≤ b)
    (he : (m.choose d:ℝ) * (2*(d-1:ℝ)*a + d*b) = 2*m*z)
    {A : Cube m} (hA : A.card < m) :
    z + flatMass d a b r ≤ ∑ x ∈ plane univ A, price3 d a b x := by
  have hu := triple_bound hn hd ha hb hA
  have hh := full_mass hn hd a b
  have hs : ∑ x, price3 d a b x * sign A x =
      2*(∑ x ∈ plane univ A, price3 d a b x) - (∑ x : Cube m, price3 d a b x) := by
    have h (x) : price3 d a b x * sign A x =
        2*(if dot A x = 0 then price3 d a b x else 0) - price3 d a b x := by
      unfold sign
      split <;> ring
    simp_rw [h]
    rw [sum_sub_distrib,← mul_sum,← sum_filter,plane,powerset_univ]
  dsimp only at hu
  rw [hs] at hu
  obtain ⟨h₁,h₂,h₃⟩ := triple_counts hm hn hd
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hx : (m:ℝ) = 2*d-1 := by
    have h : (m:ℝ)+1 = 2*d := by exact_mod_cast hn
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*(m:ℝ)*(d+1:ℝ) by positivity)
  unfold flatMass
  have hh' := congrArg (fun x => x*(m:ℝ)) hh
  have hw := congrArg (fun x => x*((d:ℝ)+1)) he
  have hu₁ := congrArg (fun x => x*a*((d:ℝ)+1)) h₁
  have hu₂ := congrArg (fun x => x*b*((d:ℝ)+1)) h₂
  have hu₃ := congrArg (fun x => x*a) h₃
  rw [hx] at hu hh' hw hu₁ hu₂ hu₃ ⊢
  linarith only [hu,hh',hw,hu₁,hu₂,hu₃]

theorem mass_slack (hm : r+2 = m) (hn : m+1 = 2*d) (hd : 3 ≤ d)
    {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : (m.choose d:ℝ) * (2*(d-1:ℝ)*a + d*b) = 2*m*z) :
    z ≤ 3 * (flatMass d a b r - flatMass d a b (r-1)) := by
  have hx : (r:ℝ)+3 = 2*d := by exact_mod_cast (show r+3=2*d by omega)
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hr : 0 < (r:ℝ) := by linarith
  have hi (k : ℕ) :
      (r:ℝ) * ((r.choose k:ℝ) - (r-1).choose k) = (r.choose k:ℝ)*k := by
    by_cases h : k ≤ r
    · have h' := Nat.choose_mul_succ_eq (r-1) k
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at h'
      have h'' : ((r-1).choose k:ℝ)*r = (r.choose k:ℝ)*(r-k:ℝ) := by
        rw [← Nat.cast_sub h]
        exact_mod_cast h'
      linarith
    rw [Nat.choose_eq_zero_of_lt (by omega : r < k),
      Nat.choose_eq_zero_of_lt (by omega : r-1 < k)]
    simp
  have h1 := hi (d-1)
  rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at h1
  have h2 := hi (d+1)
  rw [Nat.cast_add,Nat.cast_one] at h2
  obtain ⟨h₁,h₂,h₃⟩ := triple_counts hm hn hd
  have hf : 2*m*(r:ℝ)*(flatMass d a b r - flatMass d a b (r-1)) =
      (m.choose d:ℝ) * ((d*(d-1:ℝ)+(d-2:ℝ)*(d-3:ℝ))*a + (d-2:ℝ)*d*b) := by
    unfold flatMass
    linarith only [congrArg (fun x => x*(m:ℝ)*a) h1,congrArg (fun x => x*(m:ℝ)*a) h2,
      congrArg (fun x => x*(m:ℝ)*b) (hi d),congrArg (fun x => x*((d:ℝ)-1)*a) h₁,
      congrArg (fun x => x*(d:ℝ)*b) h₂,congrArg (fun x => x*a) h₃]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(m:ℝ)*r by positivity)
  rw [mul_right_comm _ _ z,← he,mul_left_comm _ (3:ℝ),hf,mul_assoc,← mul_assoc (3:ℝ),mul_comm (3:ℝ),mul_assoc]
  rw [mul_assoc (m.choose d:ℝ) 3]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hA : (r:ℝ)*2*(d-1:ℝ) ≤ 3*(d*(d-1:ℝ)+(d-2:ℝ)*(d-3:ℝ)) := by
    nlinarith [sq_nonneg ((d:ℝ)-2)]
  have hB : (r:ℝ) ≤ 3*(d-2:ℝ) := by linarith
  linarith [mul_le_mul_of_nonneg_right hA ha,
    mul_le_mul_of_nonneg_right hB (show 0 ≤ (d:ℝ)*b by positivity)]

theorem cod_route_form (hm : r+2 = m) {I : Object r m}
    {R : Finset (Cube m)} (hR : Recover (monomial r m) I R) (hz : ∅ ∉ R) :
    ∃ A, R = I.val.powerset ∆ plane univ A := by
  have hdeg := (coset I (by omega)).mp hR
  rw [show m-r-1 = 1 by omega] at hdeg
  obtain ⟨A,ha⟩ := affine_word hdeg
  refine ⟨A,?_⟩
  ext x
  have hx := ha x
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (dot A x) with h|h <;>
    by_cases hr : x ∈ R <;> by_cases hi : x ⊆ I.val <;>
    simp [hr,hi,bits,h,hz,plane,mem_symmDiff,CharTwo.add_self_eq_zero] at hx ⊢

theorem triple_route (hm : r+2 = m) (hn : m+1 = 2*d) (hd : 3 ≤ d)
    {a b z : ℝ} (ha : 0 ≤ a) (hb : 2*a ≤ b)
    (he : (m.choose d:ℝ) * (2*(d-1:ℝ)*a + d*b) = 2*m*z)
    {A : Cube m} (hA : A.card < m) (I : Object r m) :
    let w := ∑ x ∈ I.val.powerset ∆ plane univ A, price3 d a b x
    z ≤ w ∧ (I.val.card < r → 4*z ≤ 3*w) := by
  have hb' : 0 ≤ b := by linarith
  have hi := I.property
  have hp := proper_mass hm hn hd ha hb he hA
  let R := I.val.powerset ∆ plane univ A
  let c := ∑ x ∈ R, price3 d a b x
  have h : ∑ x ∈ plane univ A, price3 d a b x ≤ flatMass d a b I.val.card + c := by
    have hs : plane univ A ⊆ I.val.powerset ∪ R := by
      intro x hx
      simp only [mem_union,R,mem_symmDiff]
      tauto
    apply (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => price3_nonneg ha hb' x)).trans
    rw [show flatMass d a b I.val.card = ∑ x ∈ I.val.powerset, price3 d a b x from
      (price3_count d a b _).symm]
    unfold c
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg (fun x _ => price3_nonneg ha hb' x))
  change z ≤ c ∧ (I.val.card < r → 4*z ≤ 3*c)
  constructor
  · linarith [mass_mono (d := d) ha hb' hi]
  intro hlt
  linarith [mass_mono (d := d) ha hb' (show I.val.card ≤ r-1 by omega),
    mass_slack hm hn hd ha hb' he]

noncomputable def evenRoute (I : Cube m) := I.powerset ∆ plane univ univ

theorem even_route_valid (hm : r+2 = m) (I : Object r m) :
    Recover (monomial r m) I (evenRoute I.val) := by
  apply (coset I (by omega)).mpr
  have he : (fun x => bits (evenRoute I.val) x + bits I.val.powerset x) =
      bits (plane univ univ : Finset (Cube m)) := by
    funext x
    by_cases hx : x ∈ plane univ (univ : Cube m) <;> by_cases hi : x ∈ I.val.powerset <;>
      simp only [bits,evenRoute,mem_symmDiff,hx,hi] <;> simp [CharTwo.add_self_eq_zero]
  rw [he]
  have h := plane_degree (univ : Cube m) univ
  rw [card_univ,Fintype.card_fin,Nat.sub_self,show 0+1 = m-r-1 by omega] at h
  exact h

theorem even_route_mass (_hn : m+1 = 2*d) (hd : 3 ≤ d) (ho : Odd d)
    (a b : ℝ) (I : Cube m) :
    ∑ x ∈ evenRoute I, price3 d a b x =
     a * (((m.choose (d-1):ℝ) + m.choose (d+1)) -
       (I.card.choose (d-1) + (I.card.choose (d+1):ℝ))) + b*I.card.choose d := by
  have h₀ : (d : ZMod 2) = 1 := by
    obtain ⟨i,hi⟩ := ho
    rw [hi,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,show (2 : ZMod 2) = 0 by decide]
    simp
  have h₁ : ((d-1:ℕ) : ZMod 2) = 0 := by rw [Nat.cast_sub (by omega),h₀,Nat.cast_one,sub_self]
  have h₂ : ((d+1:ℕ) : ZMod 2) = 0 := by rw [Nat.cast_add,h₀,Nat.cast_one]; decide
  have h (k : ℕ) : ∑ x ∈ layer m k, mark I.powerset x = (I.card.choose k:ℝ) := by
    have hh : (layer m k).filter (fun x => x ∈ I.powerset) = I.powersetCard k := by
      ext; simp [layer,and_comm]
    simp only [mark,← sum_filter,hh,sum_const,nsmul_eq_mul,mul_one,card_powersetCard]
  have hs (k : ℕ) (hk : (k : ZMod 2) = 0) :
      ∑ x ∈ layer m k, mark (evenRoute I) x = (m.choose k:ℝ) - I.card.choose k := by
    have hx (x) (h' : x ∈ layer m k) : mark (evenRoute I) x = 1 - mark I.powerset x := by
      by_cases hi : x ⊆ I <;>
        simp [mark,evenRoute,mem_symmDiff,plane,dot_eq,(mem_filter.mp h').2,hk,hi]
    rw [sum_congr rfl hx,sum_sub_distrib,h,sum_const,nsmul_eq_mul,mul_one,layer_card]
  have hu : ∑ x ∈ layer m d, mark (evenRoute I) x = (I.card.choose d:ℝ) := by
    rw [← h]
    apply sum_congr rfl
    intro x hx
    simp [mark,evenRoute,mem_symmDiff,plane,dot_eq,(mem_filter.mp hx).2,h₀]
  have hh := price3_integral d a b (mark (evenRoute I))
  rw [hs _ h₁,hs _ h₂,hu] at hh
  simp only [mark,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter] at hh
  rw [hh]
  ring

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
