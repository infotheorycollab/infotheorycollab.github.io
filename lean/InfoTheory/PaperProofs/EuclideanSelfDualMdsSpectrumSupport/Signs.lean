module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Criterion
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Even
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Signs

open Finset Real
open scoped Classical
variable {α : Type*} [DecidableEq α] {S U A : Finset α} {z : α → ℝ} {n r : ℕ}

def Constant (S : Finset α) (z : α → ℝ) : Prop :=
  (∀ x ∈ S, z x = 1) ∨ (∀ x ∈ S, z x = -1)

omit [DecidableEq α] in
theorem expand (hs : S.Nonempty) (hz : ∀ x ∈ S, z x ^ 2 = 1) :
    (if Constant S z then (2:ℝ)^S.card else 0) =
      ∑ r ∈ range (S.card+1), if Even r then 2 * rawProduct S z r else 0 := by
  have he : (if Constant S z then (2:ℝ)^S.card else 0) =
      (∏ i ∈ S, (1+z i)) + ∏ i ∈ S, (1+(-z i)) := by
    obtain ⟨i,hi⟩ := hs
    by_cases h : Constant S z
    · rw [ite_eq_left h]
      rcases h with h | h
      · rw [prod_eq_pow_card (b := (2:ℝ)) (fun j hj => by rw [h j hj]; norm_num),
          prod_eq_zero hi (by rw [h i hi]; norm_num),add_zero]
      · rw [prod_eq_zero hi (by rw [h i hi]; norm_num),zero_add]
        exact (prod_eq_pow_card (fun j hj => by rw [h j hj]; norm_num)).symm
    rw [ite_eq_right h]
    unfold Constant at h
    push Not at h
    obtain ⟨j,hj,hj'⟩ := h.1
    obtain ⟨k,hk,hk'⟩ := h.2
    rw [prod_eq_zero hj (by rw [(sq_eq_one_iff.mp (hz j hj)).resolve_left hj']; norm_num),
      prod_eq_zero hk (by rw [(sq_eq_one_iff.mp (hz k hk)).resolve_right hk']; norm_num),zero_add]
  rw [he,prod_one_add,prod_one_add,sum_powerset,sum_powerset,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hp (T) (hT : T ∈ S.powersetCard j) :
      (∏ i ∈ T, -z i) = (-1:ℝ)^j * ∏ i ∈ T, z i := by
    rw [prod_neg,(mem_powersetCard.mp hT).2]
  rw [sum_congr rfl hp,← mul_sum]
  unfold rawProduct
  rcases Nat.even_or_odd j with hj | hj
  · rw [ite_eq_left hj,hj.neg_one_pow]; ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hj),hj.neg_one_pow]; ring

omit [DecidableEq α] in
theorem even_count (hs : S.Nonempty) :
    ∑ r ∈ range (S.card+1), (if Even r then 2 * (S.card.choose r : ℝ) else 0) = 2^S.card := by
  simpa [Constant,rawProduct] using (expand (z := fun _ => 1) hs (by simp)).symm

/-- Split a uniformly sampled n-set with a marked r-set into two disjoint
samples, without any assertion about independence. -/
theorem cut_sum (U : Finset α) (hr : r ≤ n) (f : Finset α → Finset α → ℝ) :
    ∑ S ∈ U.powersetCard n, ∑ A ∈ S.powersetCard r, f S A =
      ∑ A ∈ U.powersetCard r, ∑ B ∈ (U \ A).powersetCard (n-r), f (A ∪ B) A := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2,p.1 \ p.2⟩) (fun p _ => ⟨p.1 ∪ p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S,A⟩ h
    obtain ⟨hS,hA⟩ := mem_sigma.mp h
    obtain ⟨hs,hn⟩ := mem_powersetCard.mp hS
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp hA
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨ha.trans hs,hc⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff hs (Subset.refl _),by rw [card_sdiff_of_subset ha,hn,hc]⟩⟩
  · rintro ⟨A,B⟩ h
    obtain ⟨hA,hB⟩ := mem_sigma.mp h
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp hA
    obtain ⟨hb,hd⟩ := mem_powersetCard.mp hB
    have he : Disjoint A B := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hb h2)).2 h1
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨union_subset ha (hb.trans sdiff_subset),?_⟩,
      mem_powersetCard.mpr ⟨subset_union_left,hc⟩⟩
    rw [card_union_of_disjoint he,hc,hd]; omega
  · rintro ⟨S,A⟩ h
    simp [union_sdiff_of_subset (mem_powersetCard.mp (mem_sigma.mp h).2).1]
  · rintro ⟨A,B⟩ h
    have hb : B ⊆ U \ A := (mem_powersetCard.mp (mem_sigma.mp h).2).1
    have he : (A ∪ B) \ A = B := by
      ext x
      simp only [mem_sdiff,mem_union]
      have : x ∈ B → x ∉ A := fun hx => (mem_sdiff.mp (hb hx)).2
      tauto
    simp [he]
  · rintro ⟨S,A⟩ h
    simp [union_sdiff_of_subset (mem_powersetCard.mp (mem_sigma.mp h).2).1]

variable {w : α → α → ℝ}

/-- The diagonal is set to one so products can be taken over the full set. -/
structure Signing (U : Finset α) (w : α → α → ℝ) : Prop where
  symm : ∀ i ∈ U, ∀ j ∈ U, w i j = w j i
  sq : ∀ i ∈ U, ∀ j ∈ U, w i j ^ 2 = 1
  diag : ∀ i ∈ U, w i i = 1

def vertex (w : α → α → ℝ) (S : Finset α) (x : α) := ∏ y ∈ S, w x y

omit [DecidableEq α] in
theorem Signing.squares (hw : Signing U w) (hs : S ⊆ U) {x : α} (hx : x ∈ U) :
    vertex w S x ^ 2 = 1 := by
  unfold vertex
  rw [← prod_pow]
  exact prod_eq_one fun _ hy => hw.sq x hx _ (hs hy)

theorem Signing.internal (hw : Signing U w) (hs : S ⊆ U) : ∏ x ∈ S, vertex w S x = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨h1,h2⟩ := insert_subset_iff.mp hs
    rw [prod_insert ha]
    unfold vertex at *
    simp_rw [prod_insert ha]
    rw [prod_mul_distrib,ih h2,hw.diag a h1,one_mul,mul_one,
      prod_congr (s₁ := S) rfl (show ∀ x ∈ S, w x a = w a x from fun _ hx => hw.symm _ (h2 hx) _ h1)]
    simpa only [vertex,_root_.sq] using hw.squares h2 h1

theorem Signing.cut (hw : Signing U w) (ha : A ⊆ U) {B : Finset α} (hb : B ⊆ U \ A) :
    ∏ x ∈ A, vertex w (A ∪ B) x = ∏ y ∈ B, vertex w A y := by
  have hd : Disjoint A B := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hb h2)).2 h1
  have he := hw.internal ha
  unfold vertex at *
  simp_rw [prod_union hd]
  rw [prod_mul_distrib,he,one_mul,prod_comm]
  exact prod_congr rfl fun y hy => prod_congr rfl fun x hx =>
    hw.symm _ (ha hx) _ (mem_sdiff.mp (hb hy)).1

theorem Signing.reflect (hw : Signing U w) (hs : S ⊆ U) (hr : r ≤ S.card) :
    rawProduct S (vertex w S) r = rawProduct S (vertex w S) (S.card-r) := by
  unfold rawProduct
  refine sum_bij' (fun A _ => S \ A) (fun A _ => S \ A) ?_ ?_ ?_ ?_ ?_
  · intro A ha
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp ha
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset ha,hc]⟩
  · intro A ha
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp ha
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset ha,hc]; omega⟩
  · exact fun _ ha => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ha).1
  · exact fun _ ha => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ha).1
  intro A ha
  have hA := (mem_powersetCard.mp ha).1
  have he := hw.internal hs
  rw [← prod_sdiff hA] at he
  have hu : (∏ x ∈ A, vertex w S x)^2 = 1 := by
    rw [← prod_pow]
    exact prod_eq_one fun _ hx => hw.squares hs (hs (hA hx))
  linear_combination (∏ x ∈ S \ A, vertex w S x) * hu - (∏ x ∈ A, vertex w S x) * he


/-- The upper tangent at 1 for log suffices for the cut-dependent exponent. -/
theorem power_bound {a x y : ℝ} (ha : 0 < a) (hb : a ≤ 1/16)
    (hx : 1 ≤ x) (hx' : x ≤ 2) (hy : 0 ≤ y) : (x*a)^(x*y) ≤ a^y := by
  have hx0 : 0 < x := by linarith
  have hl : log a ≤ -2 := by
    have hh := log_le_log ha hb
    rw [show (1:ℝ)/16 = (2^4)⁻¹ by norm_num,log_inv,log_pow] at hh
    norm_num at hh
    linarith [log_two_gt_d9]
  have h : x * (log x + log a) ≤ log a := by
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hx0) hx0.le,
      mul_le_mul_of_nonneg_right hx' (sub_nonneg.mpr hx),
      mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hx)]
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow (by positivity),log_rpow ha,
    log_mul hx0.ne' ha.ne']
  linarith [mul_le_mul_of_nonneg_left h hy]

def loss (N n : ℕ) : ℝ := (3*n/(2*N-n:ℝ))^((n:ℝ)/4)

theorem ratio {N : ℕ} (hn : 2 ≤ n) (hN : 49*n ≤ 2*N) :
    0 < 3*n/(2*N-n:ℝ) ∧ 3*n/(2*N-n:ℝ) ≤ 1/16 := by
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hNr : 49*(n:ℝ) ≤ 2*N := by exact_mod_cast hN
  have hp : 0 < 2*(N:ℝ)-n := by linarith
  exact ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith)⟩

theorem loss_bound {N : ℕ} (hn : 2 ≤ n) (hN : 49*n ≤ 2*N) :
    0 < loss N n ∧ loss N n ≤ 1/(2:ℝ)^n := by
  obtain ⟨ha,hb⟩ := ratio hn hN
  refine ⟨rpow_pos_of_pos ha _,(rpow_le_rpow ha.le hb (by positivity : 0 ≤ (n:ℝ)/4)).trans ?_⟩
  rw [show (1:ℝ)/16 = (2^4)⁻¹ by norm_num,inv_rpow (by norm_num : 0 ≤ (2:ℝ)^4),
    ← rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ))]
  norm_num
  rw [show 4*((n:ℝ)/4) = n by ring,rpow_natCast]

theorem cut_loss {N l : ℕ} (hn : 2 ≤ n) (hN : 49*n ≤ 2*N)
    (hr : r ≤ n-r) (he : n-r = 2*l) :
    (3*(2*l:ℝ)/(N-r:ℕ))^l ≤ loss N n := by
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hNr : 49*(n:ℝ) ≤ 2*N := by exact_mod_cast hN
  have hl : (r:ℝ)+2*l = n := by exact_mod_cast show r+2*l=n by omega
  have hle : (r:ℝ) ≤ 2*l := by exact_mod_cast show r ≤ 2*l by omega
  have hp : 0 < 2*(N:ℝ)-n := by linarith
  have hx : 0 < (n:ℝ) := by linarith
  have hr' : 0 < (N:ℝ)-r := by linarith
  let x := 4*(l:ℝ)/n
  obtain ⟨ha,hb⟩ := ratio hn hN
  have h := power_bound ha hb (show 1 ≤ x from (le_div_iff₀ hx).mpr (by linarith))
    (show x ≤ 2 from (div_le_iff₀ hx).mpr (by linarith)) (by positivity : 0 ≤ (n:ℝ)/4)
  rw [show x*((n:ℝ)/4) = l by unfold x; field_simp, Real.rpow_natCast] at h
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) h
  rw [Nat.cast_sub (by omega : r ≤ N)]
  unfold x
  field_simp
  nlinarith

theorem Signing.half_cut (hw : Signing U w) (hn : 2 ≤ n) (hN : 49*n ≤ 2*U.card)
    (hr : r ≤ n-r) (he : Even (n-r)) :
    -(U.card.choose n : ℝ) * n.choose r * loss U.card n ≤
      ∑ S ∈ U.powersetCard n, rawProduct S (vertex w S) r := by
  obtain ⟨l,hl⟩ := he
  rw [← two_mul] at hl
  have hle := cut_loss hn hN hr hl
  have hc : (U.card.choose n:ℝ) * n.choose r =
      ∑ A ∈ U.powersetCard r, (((U \ A).card.choose (n-r)):ℝ) := by
    have hh := cut_sum U (show r ≤ n by omega) (fun _ _ => 1)
    simp only [sum_const,card_powersetCard,nsmul_eq_mul,mul_one] at hh
    rw [← hh,show (U.card.choose n:ℝ)*n.choose r = ∑ _S ∈ U.powersetCard n, (n.choose r:ℝ) by simp]
    exact sum_congr rfl fun S hs => by rw [(mem_powersetCard.mp hs).2]
  rw [neg_mul,hc,neg_mul,sum_mul,← sum_neg_distrib]
  unfold rawProduct
  rw [cut_sum U (by omega : r ≤ n) (fun S A => ∏ x ∈ A, vertex w S x)]
  refine sum_le_sum fun A hA => ?_
  obtain ⟨ha,hc⟩ := mem_powersetCard.mp hA
  have hs : 8*l ≤ (U \ A).card := by rw [card_sdiff_of_subset ha,hc]; omega
  have h := EvenSample.sample_lower (T := U \ A) (z := vertex w A)
    (fun y hy => hw.squares ha (mem_sdiff.mp hy).1) (by omega) hs
  unfold sample rawProduct at h
  have hp : 0 < (((U \ A).card.choose (2*l)):ℝ) :=
    by exact_mod_cast Nat.choose_pos (show 2*l ≤ (U \ A).card by omega)
  have ht := (le_div_iff₀ hp).mp h
  rw [hl,sum_congr rfl (show ∀ B ∈ (U \ A).powersetCard (2*l),
    (∏ x ∈ A, vertex w (A ∪ B) x) = ∏ y ∈ B, vertex w A y from
    fun B hb => hw.cut ha (mem_powersetCard.mp hb).1)]
  refine le_trans ?_ ht
  rw [neg_mul,neg_le_neg_iff,mul_comm]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rwa [card_sdiff_of_subset ha,hc]

theorem Signing.cut_bound (hw : Signing U w) (hn : 2 ≤ n) (hN : 49*n ≤ 2*U.card)
    (he : Even n) (hr : r ≤ n) (hr' : Even r) :
    -(U.card.choose n : ℝ) * n.choose r * loss U.card n ≤
      ∑ S ∈ U.powersetCard n, rawProduct S (vertex w S) r := by
  rcases le_total r (n-r) with h | h
  · exact hw.half_cut hn hN h (by simp only [Nat.even_iff] at *; omega)
  have hs := hw.half_cut hn hN (show n-r ≤ n-(n-r) by omega)
    (by rwa [Nat.sub_sub_self hr])
  rw [Nat.choose_symm hr] at hs
  refine hs.trans_eq (sum_congr rfl fun S hS => ?_)
  obtain ⟨hu,hc⟩ := mem_powersetCard.mp hS
  rw [← hc]
  exact (hw.reflect hu (by omega)).symm


def goodSets (U : Finset α) (w : α → α → ℝ) (n : ℕ) :=
  (U.powersetCard n).filter fun S => Constant S (vertex w S)

theorem Signing.sum_bound (hw : Signing U w) (hn : 2 ≤ n) (hN : 49*n ≤ 2*U.card)
    (he : Even n) :
    let C := (U.card.choose n:ℝ)
    let L := loss U.card n
    4*C - (2^n-4)*C*L ≤ (goodSets U w n).card * (2:ℝ)^n := by
  intro C L
  let F (r : ℕ) := if Even r then 2*(n.choose r:ℝ) else 0
  have hf : ∑ r ∈ range (n+1), F r = 2^n := by
    simpa [F] using even_count (S := range n) (by simp; omega)
  let G (r : ℕ) := (if r = 0 then 2*C*(1+L) else 0) +
    (if r = n then 2*C*(1+L) else 0) - F r*C*L
  have hg : ∑ r ∈ range (n+1), G r = 4*C-(2^n-4)*C*L := by
    unfold G
    rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← sum_mul,hf]
    simp
    ring
  have hsum : (goodSets U w n).card * (2:ℝ)^n =
      ∑ r ∈ range (n+1), ∑ S ∈ U.powersetCard n,
        if Even r then 2 * rawProduct S (vertex w S) r else 0 := by
    unfold goodSets
    rw [sum_comm,← nsmul_eq_mul,← sum_const,sum_filter]
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    have hh := expand (z := vertex w S) (card_pos.mp (by omega : 0 < S.card))
      (fun i hi => hw.squares hs (hs hi))
    rwa [hc] at hh
  rw [← hg,hsum]
  refine sum_le_sum fun r hr => ?_
  have hr' := mem_range.mp hr
  by_cases h0 : r = 0
  · subst r
    simp [G,F,rawProduct,C,show 0 ≠ n by omega]
    linarith
  by_cases h1 : r = n
  · subst r
    have hh (S) (hS : S ∈ U.powersetCard n) : rawProduct S (vertex w S) n = 1 := by
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
      rw [← hc]
      simpa [rawProduct] using hw.internal hs
    simp only [G,F,he,ite_true,ite_eq_right h0,zero_add,Nat.choose_self,Nat.cast_one]
    rw [sum_congr rfl (show ∀ S ∈ U.powersetCard n,
        2*rawProduct S (vertex w S) n = 2 from fun S hS => by rw [hh S hS,mul_one]),
      sum_const,nsmul_eq_mul,card_powersetCard]
    unfold C
    linarith
  by_cases hr'' : Even r
  · simp only [G,F,hr'',ite_true,ite_eq_right h0,ite_eq_right h1,zero_add,zero_sub,← mul_sum]
    unfold C L
    linarith [hw.cut_bound hn hN he (by omega : r ≤ n) hr'']
  simp [G,F,hr'',h0,h1]

/-- Lemma 4(ii), including the strict three-quarter comparison. -/
theorem Signing.count_bound (hw : Signing U w) (hn : 2 ≤ n) (hN : 49*n ≤ 2*U.card)
    (he : Even n) :
    let C := (U.card.choose n:ℝ)
    let L := loss U.card n
    (4/2^n)*C*(1-(2^(n-2)-1)*L) ≤ (goodSets U w n).card ∧
      (3/4)*(4/2^n)*C < (4/2^n)*C*(1-(2^(n-2)-1)*L) := by
  intro C L
  have hp : 0 < (2:ℝ)^n := by positivity
  have he' : (2:ℝ)^n = 4*2^(n-2) := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add,Nat.add_sub_of_le hn]
  have hc : 0 < C := by unfold C; exact_mod_cast Nat.choose_pos (show n ≤ U.card by omega)
  constructor
  · apply le_of_mul_le_mul_right _ hp
    refine le_trans (le_of_eq ?_) (hw.sum_bound hn hN he)
    change _ = 4*C-(2^n-4)*C*L
    field_simp
    rw [he']
    ring
  obtain ⟨hl,hu⟩ := loss_bound hn hN
  have hh : 3/4 < 1-(2^(n-2)-1)*L := by
    have ht := (le_div_iff₀ hp).mp hu
    rw [he'] at ht
    unfold L
    linarith
  rw [mul_assoc (3/4),mul_comm (3/4)]
  exact mul_lt_mul_of_pos_left hh (by positivity)


variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def paley (x y : K) : ℝ := if x = y then 1 else quadraticChar K (x-y)

theorem paley_signing (hq : Fintype.card K % 4 = 1) (U : Finset K) : Signing U paley := by
  constructor
  · intro i _ j _
    by_cases hij : i = j
    · rw [hij]
    have h : quadraticChar K (-1) = 1 :=
      (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
        (FiniteField.isSquare_neg_one_iff.mpr (by omega))
    unfold paley
    rw [ite_eq_right hij,ite_eq_right (Ne.symm hij),show j-i = -1*(i-j) by ring,map_mul,h,one_mul]
  · intro i _ j _
    by_cases hij : i = j
    · simp [paley,hij]
    unfold paley
    rw [ite_eq_right hij]
    exact_mod_cast quadraticChar_sq_one (sub_ne_zero.mpr hij)
  · simp [paley]

theorem paley_value {T : Finset K} {x : K} (hx : x ∈ T) :
    vertex paley T x = quadraticChar K (lagProd T x) := by
  unfold vertex lagProd
  rw [← mul_prod_erase _ _ hx,show paley x x = 1 by simp [paley],one_mul,map_prod]
  push_cast
  exact prod_congr rfl fun y hy => ite_eq_right (mem_erase.mp hy).1.symm

theorem paley_grs (hq : Fintype.card K % 4 = 1) (U : Finset K) (hn : 2 ≤ n)
    (hN : 49*n ≤ 2*U.card) (he : Even n) :
    ∃ T ∈ U.powersetCard n, ∃ v : K → K, (∀ x ∈ T, v x ≠ 0) ∧ SelfDualGRS T (n/2) v := by
  obtain ⟨h1,h2⟩ := (paley_signing hq U).count_bound hn hN he
  have hc : 0 < (U.card.choose n:ℝ) := by exact_mod_cast Nat.choose_pos (show n ≤ U.card by omega)
  have hp := lt_of_lt_of_le (lt_trans (by positivity) h2) h1
  obtain ⟨T,hT⟩ := card_pos.mp (show 0 < (goodSets U paley n).card by exact_mod_cast hp)
  obtain ⟨ht,hz⟩ := mem_filter.mp hT
  have hh : T.card = 2*(n/2) := ((mem_powersetCard.mp ht).2).trans (Nat.mul_div_cancel' he.two_dvd).symm
  refine ⟨T,ht,(grs_criterion hh).mpr ?_⟩
  intro x hx y hy
  have hu : vertex paley T x = vertex paley T y := by
    rcases hz with h | h <;> exact (h _ hx).trans (h _ hy).symm
  rw [paley_value hx,paley_value hy] at hu
  exact_mod_cast hu

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Signs
