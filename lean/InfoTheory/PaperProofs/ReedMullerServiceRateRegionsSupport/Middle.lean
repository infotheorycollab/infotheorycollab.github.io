module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Inversion
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Fourier
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Shifted
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.CodimPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The middle-sphere converse in codimension two

Use a single odd-dimensional sphere. In even ambient dimension delete
the last coordinate to obtain the two adjacent price layers.
-/

@[expose] public section
open Finset
open scoped symmDiff
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r t k : ℕ}

theorem spectrum_abs {j : ℕ} (hj : j ≤ m) :
    |spectrum m k (m-j)| = |spectrum m k j| := by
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
  rw [hs,abs_mul]
  split <;> simp

theorem middle_spectrum (ht : 2 ≤ t) {j : ℕ} (hj : 0 < j) (hj' : j < 2*t+1) :
    |spectrum (2*t+1) (t+1) j| ≤ 1/(2*(t:ℝ)+1) := by
  let n := 2*t+1
  let k := t+1
  have hp : (0:ℝ) < n := by unfold n; positivity
  have hd : (n:ℝ) - 2*k = -1 := by unfold n k; push_cast; ring
  have h₁ : spectrum n k 1 = -(1/(n:ℝ)) := by
    have h := spectrum_recurrence k (show 0 < n by unfold n; omega)
    simp [spectrum_zero (show k ≤ n by unfold k n; omega),hd] at h
    rw [← neg_div,eq_div_iff hp.ne',mul_comm]
    exact h
  have h₂ : spectrum n k 2 = -(1/(n:ℝ)) := by
    have h := spectrum_recurrence k (show 1 < n by unfold n; omega)
    simp [spectrum_zero (show k ≤ n by unfold k n; omega),h₁,hd] at h
    have hp' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by unfold n; omega)
    apply mul_left_cancel₀ (sub_pos.mpr hp').ne'
    rw [one_div]; linarith [mul_inv_cancel₀ hp.ne']
  have aux (i : ℕ) (hi : 0 < i) (hi' : i ≤ t+1) : |spectrum n k i| ≤ 1/(n:ℝ) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      rcases i with _|i
      · omega
      by_cases h : i = 0
      · subst i; rw [h₁,abs_neg,abs_of_pos (by positivity)]
      by_cases h : i = 1
      · subst i; rw [h₂,abs_neg,abs_of_pos (by positivity)]
      apply spectrum_step (j := i) (by unfold n; omega)
        (ih i (by omega) (by omega) (by omega)) (ih (i-1) (by omega) (by omega) (by omega))
      rw [hd,abs_neg,abs_one,← add_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [le_sub_iff_add_le]
      exact_mod_cast (show 1+i+i ≤ n by unfold n; omega)
  have h : |spectrum n k j| ≤ 1/(n:ℝ) := by
    by_cases h : j ≤ t+1
    · exact aux _ hj h
    rw [← spectrum_abs hj'.le]
    exact aux _ (by omega) (by omega)
  simpa [n,k] using h

theorem middle_bound (ht : 2 ≤ t) (A : Cube (2*t+1))
    (hfull : A.card < 2*t+1 ∨ Even (t+1)) :
    -1/(2*(t:ℝ)+1) ≤ fourier (2*t+1) (t+1) A := by
  have hk : t+1 ≤ 2*t+1 := by omega
  rw [fourier_value]
  have hp : (0:ℝ) < 2*t+1 := by positivity
  by_cases h0 : A.card = 0
  · rw [h0,spectrum_zero hk,div_le_iff₀ hp]; linarith
  by_cases ha : A.card < 2*t+1
  · rw [neg_div]
    exact (abs_le.mp (middle_spectrum ht (by omega) ha)).1
  have hn : A.card = 2*t+1 := by
    have h := card_le_univ A
    rw [Fintype.card_fin] at h
    omega
  have he := spectrum_symm (hfull.resolve_left ha) (show 0 ≤ 2*t+1 by omega)
  rw [Nat.sub_zero,spectrum_zero hk] at he
  rw [hn,he,div_le_iff₀ hp]; linarith

def project {n : ℕ} (g : Fin m ↪ Fin n) (y : Cube n) : Cube m :=
  univ.filter fun i => g i ∈ y

theorem project_dot {n : ℕ} (g : Fin m ↪ Fin n) (y : Cube n) (A : Cube m) :
    dot A (project g y) = dot (A.map g) y := by
  have he : (A ∩ project g y).map g = A.map g ∩ y := by
    ext j
    simp only [mem_map,mem_inter,project,mem_filter,mem_univ]
    grind
  rw [dot_eq,dot_eq,← he,card_map]

theorem sphere_hits (ht : 2 ≤ t) (A : Cube (2*t+1)) (hfull : A.card < 2*t+1 ∨ Even (t+1)) :
    (t:ℝ) * (2*t+1).choose (t+1) ≤ (2*t+1:ℝ) *
      ((layer (2*t+1) (t+1)).filter (fun x => dot A x = 0)).card := by
  have h := middle_bound ht A hfull
  have hp : (0:ℝ) < (2*t+1).choose (t+1) := by
    exact_mod_cast Nat.choose_pos (show t+1 ≤ 2*t+1 by omega)
  have he (x) : sign x A = 2 * (if dot A x = 0 then (1:ℝ) else 0) - 1 := by
    rw [sign,dot_eq,dot_eq,inter_comm]
    split <;> norm_num
  unfold fourier at h
  rw [div_le_div_iff₀ (by positivity) hp] at h
  simp_rw [he] at h
  rw [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,sum_const,nsmul_eq_mul,
      nsmul_eq_mul,mul_one,mul_one,layer_card] at h
  linarith

theorem shadow {n : ℕ} (g : Fin m ↪ Fin n) (I : Cube m) {l : ℕ}
    (h : l ≤ m-I.card) :
    ((layer n k).filter (fun y => project g y ⊆ I)).card ≤ (n-l).choose k := by
  have hs : (layer n k).filter (fun y => project g y ⊆ I) ⊆
      ((Iᶜ.map g)ᶜ).powersetCard k := by
    intro y hy
    obtain ⟨hy,hI⟩ := mem_filter.mp hy
    refine mem_powersetCard.mpr ⟨fun j hj => mem_compl.mpr ?_,(mem_filter.mp hy).2⟩
    intro hj'
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj'
    exact mem_compl.mp hi (hI (by simpa [project]))
  have h' := card_le_card hs
  rw [card_powersetCard,card_compl,card_map,card_compl,Fintype.card_fin,Fintype.card_fin] at h'
  exact h'.trans (Nat.choose_le_choose k (by omega))

theorem lift_hits (hm : r+2 = m) (ht : 2 ≤ t) (g : Fin m ↪ Fin (2*t+1))
    (he : m < 2*t+1 ∨ Even (t+1)) {I : Object r m}
    {R : Finset (Cube m)} (hR : Recover (monomial r m) I R) (hz : ∅ ∉ R)
    {l : ℕ} (hl : l ≤ m-I.val.card) :
    (t:ℝ) * (2*t+1).choose (t+1) ≤ (2*t+1:ℝ) *
      (((layer (2*t+1) (t+1)).filter (fun y => project g y ∈ R)).card +
        ((2*t+1-l).choose (t+1) : ℝ)) := by
  have hdeg := (coset I (by omega)).mp hR
  rw [show m-r-1 = 1 by omega] at hdeg
  obtain ⟨A,ha⟩ := affine_word hdeg
  have hs : (layer (2*t+1) (t+1)).filter (fun x => dot (A.map g) x = 0) ⊆
      (layer (2*t+1) (t+1)).filter (fun y => project g y ∈ R) ∪
      (layer (2*t+1) (t+1)).filter (fun y => project g y ⊆ I.val) := by
    intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    by_cases h : project g x ∈ R
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨hx,?_⟩
    by_contra hn
    specialize ha (project g x)
    simp [bits,h,hz,hn,project_dot,hd] at ha
  have hb := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (shadow g I.val hl) _))
  have hfull : (A.map g).card < 2*t+1 ∨ Even (t+1) := by
    rw [card_map]
    have hc := card_le_univ A
    rw [Fintype.card_fin] at hc
    exact he.imp_left (fun h => lt_of_le_of_lt hc h)
  apply (sphere_hits ht _ hfull).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast hb

theorem shadow_bound (ht : 2 ≤ t) :
    2*(2*t+1:ℝ)*((2*t-1).choose (t+1)) = (t-1:ℝ)*(2*t+1).choose (t+1) ∧
    3*(2*t+1:ℝ)*((2*t-2).choose (t+1)) ≤ (t-2:ℝ)*(2*t+1).choose (t+1) := by
  have hstep (i : ℕ) (hi : t ≤ i) :
      (i.choose (t+1):ℝ) * (i+1:ℝ) = ((i+1).choose (t+1):ℝ) * (i-t:ℝ) := by
    rw [← Nat.cast_sub hi]
    have h := Nat.choose_mul_succ_eq i (t+1)
    rw [Nat.add_sub_add_right] at h
    exact_mod_cast h
  have h₁ := hstep (2*t) (by omega)
  have h₂ := hstep (2*t-1) (by omega)
  have h₃ := hstep (2*t-2) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*t),Nat.cast_sub (by omega : 1 ≤ 2*t)] at h₂
  rw [show 2*t-2+1 = 2*t-1 by omega,Nat.cast_sub (by omega : 2 ≤ 2*t)] at h₃
  push_cast at h₁ h₂ h₃
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have h : 2*(2*t+1:ℝ)*((2*t-1).choose (t+1)) = (t-1:ℝ)*(2*t+1).choose (t+1) := by
    apply mul_left_cancel₀ (show (t:ℝ) ≠ 0 by linarith)
    linarith [congrArg (fun x => ((t:ℝ)-1)*x) h₁,congrArg (fun x => (2*(t:ℝ)+1)*x) h₂]
  refine ⟨h,?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*(2*t-1:ℝ) by linarith)
  have h₄ := mul_nonneg (show 0 ≤ (t:ℝ)-2 by linarith)
    (show 0 ≤ (((2*t+1).choose (t+1)):ℝ) by positivity)
  linarith [congrArg (fun x => ((t:ℝ)-2)*x) h,
    congrArg (fun x => (2*(t:ℝ)+1)*x) h₃,
    mul_nonneg (show 0 ≤ (t:ℝ)+1 by positivity) h₄]

noncomputable def sphereUnit (t : ℕ) : ℝ :=
  (2*(2*(t:ℝ)+1))/((t+1:ℝ)*(2*t+1).choose (t+1))

theorem sphere_charge (hm : r+2 = m) (ht : 2 ≤ t) (g : Fin m ↪ Fin (2*t+1))
    (he : m < 2*t+1 ∨ Even (t+1)) {I : Object r m}
    {R : Finset (Cube m)} (hR : Recover (monomial r m) I R) (hz : ∅ ∉ R) :
    let L := sphereUnit t * ((layer (2*t+1) (t+1)).filter (fun y => project g y ∈ R)).card
    1 ≤ L ∧ 1 / intercept r m I.val.card ≤ L/4 := by
  have hp : (0:ℝ) < (2*t+1).choose (t+1) := by
    exact_mod_cast Nat.choose_pos (show t+1 ≤ 2*t+1 by omega)
  have hd : 0 < (t+1:ℝ)*(2*t+1).choose (t+1) := by positivity
  have hi := I.property
  obtain ⟨h₂,h₃⟩ := shadow_bound ht
  have h : 1 ≤ sphereUnit t * ((layer (2*t+1) (t+1)).filter (fun y => project g y ∈ R)).card := by
    rw [sphereUnit,div_mul_eq_mul_div,le_div_iff₀ hd]
    have h' := lift_hits hm ht g he hR hz (show 2 ≤ m-I.val.card by omega)
    rw [show 2*t+1-2 = 2*t-1 by omega] at h'
    linarith
  refine ⟨h,?_⟩
  by_cases hl : I.val.card = r
  · have hid : intercept r m r = 4 := by
      unfold intercept
      rw [← hm,pow_add,pow_succ _ r,show (2:ℝ)^r*2 - 2^r = 2^r by ring]
      field_simp
      ring
    rw [hl,hid]
    exact div_le_div_of_nonneg_right h (by norm_num)
  apply le_trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3)
    (intercept_three hm.symm hi).le)
  rw [sphereUnit,div_mul_eq_mul_div,le_div_iff₀ (by norm_num),le_div_iff₀ hd]
  have h' := lift_hits hm ht g he hR hz (show 3 ≤ m-I.val.card by omega)
  rw [show 2*t+1-3 = 2*t-2 by omega] at h'
  linarith

theorem middle_converse (hm : r+2 = m) (ht : 2 ≤ t) (g : Fin m ↪ Fin (2*t+1))
    (he : m < 2*t+1 ∨ Even (t+1)) :
    (∀ z ∈ Totals (monomial r m) (fun _ => 1), z ≤ 5 - 2/(t+1:ℝ)) ∧
    (∀ z ∈ monomialRatios r m, z ≤ 1 + 1/intercept r m 0 - 1/(2*(t+1:ℝ))) := by
  let S := layer (2*t+1) (t+1)
  let w (x) := ∑ y ∈ S, if x = project g y then sphereUnit t else 0
  have hw x : 0 ≤ w x := by
    apply sum_nonneg
    intro y _
    split
    · unfold sphereUnit; positivity
    · exact le_rfl
  have hsum (R : Finset (Cube m)) :
      ∑ x ∈ R, w x = sphereUnit t * (S.filter (fun y => project g y ∈ R)).card := by
    unfold w
    rw [sum_comm]
    simp_rw [sum_ite_eq']
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have htot : ∑ x,w x = 4 - 2/(t+1:ℝ) := by
    have hp : (0:ℝ) < (2*t+1).choose (t+1) := by
      exact_mod_cast Nat.choose_pos (show t+1 ≤ 2*t+1 by omega)
    rw [hsum,filter_true_of_mem (by simp),layer_card,sphereUnit]
    field_simp
    ring
  have hc (a b : ℝ) (p : Object r m → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (h₀ : ∀ I, p I ≤ a)
      (h₁ : ∀ I R, Recover (monomial r m) I R → ∅ ∉ R → p I ≤ b * ∑ x ∈ R, w x)
      (f) (hf : Serves (monomial r m) (fun _ => 1) f) :
      ∑ I, p I * f I ≤ a + b*(4-2/(t+1:ℝ)) := by
    let c (x : Cube m) := (if x = ∅ then a else 0) + b*w x
    have hn x : 0 ≤ c x := by
      unfold c
      exact add_nonneg (by split <;> first | assumption | exact le_rfl) (mul_nonneg hb (hw x))
    have hdual : Dual (monomial r m) c p := by
      intro I R hR
      unfold c
      rw [sum_add_distrib,sum_ite_eq',← mul_sum]
      split
      · exact (h₀ I).trans (le_add_of_nonneg_right
          (mul_nonneg hb (sum_nonneg fun x _ => hw x)))
      · rename_i hz
        rw [zero_add]
        exact h₁ I R hR hz
    have h := hdual.bound hn hf
    simp only [mul_one,c,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,htot] at h
    exact h
  constructor
  · rintro _ ⟨f,hf,rfl⟩
    have h := hc 1 1 (fun _ => 1) zero_le_one zero_le_one (fun _ => le_rfl) (by
      intro I R hR hz
      rw [hsum,one_mul]
      exact (sphere_charge hm ht g he hR hz).1) f hf
    simp only [one_mul] at h
    linarith
  rintro _ ⟨f,hf,rfl⟩
  have hp := intercept_pos (show r < m by omega) (Nat.zero_le _)
  have h := hc (1/intercept r m 0) (1/4) (fun I => 1/intercept r m I.val.card)
    (by positivity) (by norm_num) (by
      intro I
      by_cases hz : I.val.card = 0
      · rw [hz]
      exact one_div_le_one_div_of_le hp (intercept_strict hm.le I.property (by omega)).le)
    (by
      intro I R hR hz
      rw [hsum,one_div 4,inv_mul_eq_div]
      exact (sphere_charge hm ht g he hR hz).2) f hf
  simp only [one_div,inv_mul_eq_div] at h
  apply h.trans
  apply le_of_eq
  field_simp
  ring

theorem even_exact (hm : r+2 = m) (ht : 2 ≤ t) (h : m = 2*t) :
    IsGreatest (Totals (monomial r m) (fun _ => 1)) (5 - 4/(m+2:ℝ)) ∧
    IsGreatest (monomialRatios r m) (1+1/intercept r m 0 - 1/(m+2:ℝ)) := by
  subst h
  obtain ⟨ha,hb⟩ := even_achievable hm rfl
  obtain ⟨hx,hy⟩ := middle_converse hm ht Fin.castSuccEmb (.inl (by omega))
  refine ⟨⟨ha,?_⟩,⟨hb,?_⟩⟩
  · intro z hz
    apply (hx z hz).trans
    push_cast
    apply le_of_eq
    field_simp
    ring
  intro z hz
  apply (hy z hz).trans
  push_cast
  rw [mul_add,mul_one]

theorem odd_exact (hm : r+2 = m) (ht : 2 ≤ t) (h : m = 2*t+1) (he : Odd t) :
    IsGreatest (Totals (monomial r m) (fun _ => 1)) (5 - 4/(m+1:ℝ)) ∧
    IsGreatest (monomialRatios r m) (1+1/intercept r m 0 - 1/(m+1:ℝ)) := by
  subst h
  obtain ⟨ha,hb⟩ := odd_achievable hm rfl
  obtain ⟨hx,hy⟩ := middle_converse hm ht (Function.Embedding.refl _) (.inr (he.add_one))
  refine ⟨⟨ha,?_⟩,⟨hb,?_⟩⟩
  · intro z hz
    apply (hx z hz).trans
    push_cast
    apply le_of_eq
    field_simp
    ring
  intro z hz
  apply (hy z hz).trans
  push_cast
  rw [mul_add,mul_one,add_assoc (2*(t:ℝ))]; norm_num

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
