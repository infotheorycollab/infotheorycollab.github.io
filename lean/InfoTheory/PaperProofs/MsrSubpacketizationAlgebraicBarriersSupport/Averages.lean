module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Shannon
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
noncomputable section

/-! Uniform ordered-tuple averages. The symmetrization is justified by extending
pairs of injections to permutations and interchanging two finite sums. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Shannon.Code
open Finset Equiv
open scoped BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k s t : ℕ}
    (C : Code ι k s) {T K : Finset ι} {i j : ι}

abbrev Tuple (ι : Type) (t : ℕ) := Option (Fin t) ↪ ι

def targets (x : Tuple ι t) := univ.image (fun i => x (some i))

def hbar (t : ℕ) := 𝔼 x : Tuple ι t, C.h (targets x) (x none)

def u (t : ℕ) := 1 - C.hbar t

def tuple (T : Finset ι) (j : ι) (hj : j ∉ T) : Tuple ι T.card :=
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  { toFun := fun i => i.elim j (fun l => (e l).val)
    inj' := by
      rintro (_|a) (_|b)
      · simp
      · exact fun h => (hj ((show j = (e b).val from h).symm ▸ (e b).property)).elim
      · exact fun h => (hj ((show (e a).val = j from h) ▸ (e a).property)).elim
      · exact fun h => congrArg some (e.injective (Subtype.ext h)) }

omit [Fintype ι] in
theorem tuple_targets (hj : j ∉ T) : targets (tuple T j hj) = T := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  ext a
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (e i).property
  · intro ha
    obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

def permTuple (σ : Perm ι) (t : ℕ) : Equiv.Perm (Tuple ι t) where
  toFun x := x.trans σ.toEmbedding
  invFun x := x.trans σ.symm.toEmbedding
  left_inv x := by ext; simp
  right_inv x := by ext; simp

theorem orbit (x : Tuple ι t) :
    (𝔼 σ : Perm ι, C.h ((targets x).image σ) (σ (x none))) = C.hbar t := by
  let _ : Nonempty (Tuple ι t) := ⟨x⟩
  let g := fun y : Tuple ι t => C.h (targets y) (y none)
  let f := fun (y : Tuple ι t) (σ : Perm ι) => g (permTuple σ t y)
  have he (y : Tuple ι t) : (𝔼 σ, f y σ) = 𝔼 σ, f x σ := by
    obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair x y x.injective y.injective
    apply Fintype.expect_equiv (Equiv.mulRight π)
    intro σ
    apply congrArg g
    ext a
    exact congrArg σ (hπ a).symm
  have hm (σ : Perm ι) : (𝔼 y, f y σ) = C.hbar t := by
    exact Fintype.expect_equiv (permTuple σ t) _ _ (fun _ => rfl)
  have h : (𝔼 σ, f x σ) = C.hbar t := by
    calc
      _ = 𝔼 y : Tuple ι t, 𝔼 σ, f y σ := by simp_rw [he];rw [Fintype.expect_const]
      _ = 𝔼 σ, 𝔼 y, f y σ := expect_comm _ _ _
      _ = _ := by simp_rw [hm]; rw [Fintype.expect_const]
  refine Eq.trans ?_ h
  apply expect_congr rfl
  intro σ _
  unfold targets
  rw [image_image]
  rfl

theorem avg (hj : j ∉ T) :
    (𝔼 σ : Perm ι, C.h (T.image σ) (σ j)) = C.hbar T.card := by
  have h := C.orbit (tuple T j hj)
  rw [tuple_targets] at h
  exact h

theorem avg_step (hk : K.card+1 = k) (hi : i ∉ K) (ht : T ⊆ K) :
    1 ≤ (s:ℝ)*C.hbar (T.card+1) - (s-1:ℝ)*C.hbar T.card := by
  have hit : i ∉ T := fun h => hi (ht h)
  have hl (σ : Perm ι) : 1 - C.h (T.image σ) (σ i) ≤
      ∑ j ∈ rest K i, (C.h ((insert i T).image σ) (σ j) - C.h (T.image σ) (σ j)) := by
    have he : rest (K.image σ) (σ i) = (rest K i).image σ := by
      ext x
      obtain ⟨j,rfl⟩ := σ.surjective x
      simp [rest]
    have hh := C.local_step (K := K.image σ) (T := T.image σ) (i := σ i)
      (by rw [card_image_of_injective _ σ.injective,hk]) (by simpa using hi) (image_mono _ ht)
    rw [he,sum_image (σ.injective.injOn)] at hh
    rw [image_insert]
    exact hh
  have hp := Finset.expect_le_expect (s := univ) (fun σ _ => hl σ)
  rw [expect_sub_distrib,Fintype.expect_const,C.avg hit,expect_sum_comm] at hp
  have he (j : ι) (hj : j ∈ rest K i) :
      (𝔼 σ : Perm ι, (C.h ((insert i T).image σ) (σ j) - C.h (T.image σ) (σ j))) =
        C.hbar (T.card+1) - C.hbar T.card := by
    have hn : j ∉ insert i T := fun h => mem_compl.mp hj (insert_subset_insert i ht h)
    rw [expect_sub_distrib,C.avg hn,C.avg (show j ∉ T by grind),card_insert_of_notMem hit]
  rw [sum_congr rfl he,sum_const,C.rest_size hk hi,nsmul_eq_mul] at hp
  linarith

include C in
theorem choose_nodes (ht : t ≤ k) : ∃ T : Finset ι, T.card = t ∧ ∃ j, j ∉ T := by
  have h := C.hs
  obtain ⟨T,_,he⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := t) (by rw [card_univ,C.size];omega)
  have hh : 0 < Tᶜ.card := by rw [card_compl,C.size];omega
  obtain ⟨j,hj⟩ := card_pos.mp hh
  exact ⟨T,he,j,mem_compl.mp hj⟩

theorem recurrence (ht : t < k) : 1 ≤ (s:ℝ)*C.hbar (t+1) - (s-1:ℝ)*C.hbar t := by
  obtain ⟨T,rfl,i,hi⟩ := C.choose_nodes ht.le
  obtain ⟨K,hk,hk',hi',_⟩ := C.pad ht hi hi
  exact C.avg_step hk hi' hk'

theorem zero_order : C.hbar 0 = 0 := by
  obtain ⟨T,h,j,hj⟩ := C.choose_nodes (Nat.zero_le k)
  have he := C.avg hj
  rw [h] at he
  rw [← he]
  simp [card_eq_zero.mp h,Code.h,out,C.zero]

theorem exponential (ht : t ≤ k) : 1 - ((s-1:ℝ)/s)^t ≤ C.hbar t := by
  induction t with
  | zero => simp [zero_order]
  | succ t ih => exact decay_step C.hs (C.recurrence ht) (ih (by omega))

theorem avg_upper (ht : t ≤ k) : C.hbar t ≤ t/(s:ℝ) := by
  obtain ⟨T,rfl,j,hj⟩ := C.choose_nodes ht
  rw [← C.avg hj]
  apply Finset.expect_le univ_nonempty
  intro σ _
  simpa [card_image_of_injective _ σ.injective] using
    C.h_upper (T := T.image σ) (j := σ j) (by simpa using hj)

theorem avg_mono {m : ℕ} (hm : m ≤ t) (ht : t ≤ k) : C.hbar m ≤ C.hbar t := by
  obtain ⟨T,rfl,j,hj⟩ := C.choose_nodes ht
  obtain ⟨U,hu,rfl⟩ := exists_subset_card_eq hm
  rw [← C.avg hj,← C.avg (show j ∉ U from fun h => hj (hu h))]
  exact expect_le_expect fun σ _ => C.h_mono (image_mono _ hu) _

theorem concave (ht : 4 ≤ k) : C.hbar 2 + C.hbar 4 ≤ 2*C.hbar 3 := by
  obtain ⟨T,he,j,hj⟩ := C.choose_nodes ht
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  have h1 := card_erase_of_mem hi
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (T.erase i).card by omega)
  let U := (T.erase i).erase l
  have h2 : U.card = 2 := by unfold U; rw [card_erase_of_mem hl];omega
  have hs : insert i (insert l U) = T := by unfold U;rw [insert_erase hl, insert_erase hi]
  have h3 : (insert i U).card = 3 := by
    rw [card_insert_of_notMem (by simp [U]),h2]
  have h4 : (insert l U).card = 3 := by
    rw [card_insert_of_notMem (by simp [U]),h2]
  have hn : j ∉ insert i (insert l U) := by rwa [hs]
  have h (σ : Perm ι) :
      C.h (T.image σ) (σ j) + C.h (U.image σ) (σ j) ≤
      C.h ((insert i U).image σ) (σ j) + C.h ((insert l U).image σ) (σ j) := by
    rw [← hs,image_insert,image_insert,image_insert]
    exact C.h_submod _ _ _ _
  have hp := expect_le_expect (s := univ) (fun σ _ => h σ)
  rw [expect_add_distrib,expect_add_distrib,C.avg hj,C.avg (show j ∉ U by grind),
    C.avg (show j ∉ insert i U by grind),C.avg (show j ∉ insert l U by grind),
    h2,h3,h4,he] at hp
  linarith

theorem h_one : C.hbar 1 = 1/(s:ℝ) := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast (by have := C.hs;omega : 0 < s)
  have he := C.recurrence (show 0 < k from C.hk)
  rw [zero_order,mul_zero,sub_zero] at he
  exact le_antisymm (by simpa using C.avg_upper C.hk)
    ((div_le_iff₀ hp).mpr (by rw [mul_comm];exact he))

theorem h_two (ht : 2 ≤ k) : (2*(s:ℝ)-1)/s^2 ≤ C.hbar 2 := by
  have hp : 0 < (s:ℝ) := by exact_mod_cast (by have := C.hs;omega : 0 < s)
  have he := C.exponential ht
  convert he using 1
  field_simp
  ring

theorem residual (ht : t ≤ k) : C.u t ≤ ((s-1:ℝ)/s)^t := by
  unfold u
  linarith [C.exponential ht]

theorem residual_step (ht : t < k) : (s:ℝ)*C.u (t+1) ≤ (s-1:ℝ)*C.u t := by
  unfold u
  linarith [C.recurrence ht]

theorem bootstrap (ht : t ≤ k) : (t:ℝ) ≤ (s:ℝ)*C.hbar t + ∑ r ∈ range t, C.hbar r := by
  induction t with
  | zero => simp [zero_order]
  | succ t ih =>
    rw [Nat.cast_succ,sum_range_succ]
    linarith only [ih (by omega),C.recurrence ht]

theorem bootstrap_u (ht : t ≤ k) (ht' : 1 ≤ t) :
    (s:ℝ)*C.u t + ∑ r ∈ Ico 1 t, C.u r ≤ (s:ℝ)-1 := by
  have he := C.bootstrap ht
  rw [← sum_range_add_sum_Ico C.hbar ht',sum_range_one,zero_order] at he
  unfold u
  rw [sum_sub_distrib,sum_const, Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub ht',Nat.cast_one]
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem initial_sum (s : ℝ) (m : ℕ) :
    ∑ r ∈ range (m+1), (r:ℝ)/s = m*(m+1:ℝ)/(2*s) := by
  rw [← sum_div,← Nat.cast_sum]
  have he := sum_range_id_mul_two (m+1)
  rw [Nat.add_sub_cancel] at he
  have h : (↑(∑ i ∈ range (m+1),i) : ℝ)*2 = (m+1:ℝ)*m := by exact_mod_cast he
  rw [show (↑(∑ i ∈ range (m+1),i) : ℝ) = (m+1:ℝ)*m/2 by linarith,div_div]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem weaker_from_bootstrap (H : ℕ → ℝ) {m : ℕ} (hm : m < t) (hs : 2 ≤ s)
    (hb : (t:ℝ) ≤ (s:ℝ)*H t + ∑ r ∈ range t, H r)
    (hu : ∀ r ≤ m, H r ≤ r/(s:ℝ)) (hmono : ∀ r ≤ t, H r ≤ H t) :
    ((t:ℝ)-m*(m+1:ℝ)/(2*s))/(s+t-1-m:ℝ) ≤ H t := by
  have h1 := sum_le_sum (s := range (m+1)) (fun r hr => hu r (Nat.le_of_lt_succ (mem_range.mp hr)))
  have h2 := sum_le_sum (s := Ico (m+1) t) (fun r hr => hmono r (mem_Ico.mp hr).2.le)
  rw [initial_sum] at h1
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hm,Nat.cast_succ] at h2
  rw [← sum_range_add_sum_Ico H hm] at hb
  have hp : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hq : (m:ℝ)+1 ≤ t := by exact_mod_cast hm
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem weaker {m : ℕ} (hm : m < t) (ht : t ≤ k) :
    ((t:ℝ)-m*(m+1:ℝ)/(2*s))/(s+t-1-m:ℝ) ≤ C.hbar t :=
  weaker_from_bootstrap C.hbar hm C.hs (C.bootstrap ht)
    (fun _ h => C.avg_upper (by omega)) (fun _ h => C.avg_mono h ht)

omit [Fintype ι] [DecidableEq ι] in
theorem concavity_from_bootstrap (s x y z : ℝ) (hs : 2 ≤ s)
    (h₃ : s*y+x ≤ (s-1)^2/s) (h₄ : s*z+y+x ≤ (s-1)^2/s) (h : 2*y ≤ x+z) :
    (s^2+s+1)*y ≤ (s-1)^2 := by
  have hp := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ s-1 by linarith)
  have hq := mul_le_mul_of_nonneg_left h (show 0 ≤ s by linarith)
  have he : s*((s-1)^2/s) = (s-1)^2 := by
    have : 0 < s := by linarith
    field_simp
  linarith

theorem concavity_three (ht : 4 ≤ k) :
    3*(s:ℝ)/((s:ℝ)^2+s+1) ≤ C.hbar 3 ∧
    3*(s:ℝ)/((s:ℝ)^2+s+1) < 1-((s-1:ℝ)/s)^3 := by
  have hs : (2:ℝ) ≤ s := by exact_mod_cast C.hs
  have hp : (0:ℝ) < s := by linarith
  have h₃ := C.bootstrap_u (show 3 ≤ k by omega) (by decide)
  have h₄ := C.bootstrap_u ht (by decide)
  rw [show Ico 1 3 = ({1,2} : Finset ℕ) by decide] at h₃
  rw [show Ico 1 4 = ({1,2,3} : Finset ℕ) by decide] at h₄
  norm_num [u,C.h_one] at h₃ h₄
  have hc := C.concave ht
  have he : ((s:ℝ)-1)^2/s = s-1-(1-1/s:ℝ) := by field_simp
  rw [one_div] at he
  have h := concavity_from_bootstrap s (1-C.hbar 2) (1-C.hbar 3) (1-C.hbar 4) hs
    (by rw [he];linarith) (by rw [he];linarith) (by linarith)
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · field_simp
    have h' : 0 < ((s:ℝ)-1)^2 := sq_pos_of_pos (by linarith)
    linarith

theorem h_singleton (hi : i ≠ j) : C.h {i} j = 1/(s:ℝ) := by
  obtain ⟨K,hk,_,hi',hj⟩ := C.pad (T := ∅) (by rw [card_empty]; exact C.hk) (by simp : i ∉ (∅:Finset ι))
    (by simp : j ∉ (∅:Finset ι))
  have he := C.local_step hk hi' (empty_subset _)
  have h0 (j : ι) : C.h ∅ j = 0 := by simp [h,out,C.zero]
  simp_rw [h0,sub_zero,insert_empty_eq] at he
  have hh (l : ι) (hl : l ∈ rest K i) : C.h {i} l ≤ 1/(s:ℝ) := by
    simpa using C.h_upper (T := {i}) (j := l) (by simp [rest] at hl; simp [hl.1])
  apply (sum_eq_sum_iff_of_le hh).mp _ j (by simp [rest,hj,Ne.symm hi])
  apply (sum_le_sum hh).antisymm
  have hp : 0 < (s:ℝ) := by exact_mod_cast (by have := C.hs;omega : 0 < s)
  rw [sum_const,C.rest_size hk hi',nsmul_eq_mul,mul_one_div,div_self hp.ne']
  exact he

def pairInfo (x : Tuple ι 2) := C.h {x (some 0)} (x none) + C.h {x (some 1)} (x none) -
    C.h (targets x) (x none)

theorem pair_bound (ht : 2 ≤ k) : (𝔼 x : Tuple ι 2, C.pairInfo x) ≤ 1/(s:ℝ)^2 := by
  obtain ⟨T,h,j,hj⟩ := C.choose_nodes ht
  have : Nonempty (Tuple ι 2) := h ▸ (show Nonempty (Tuple ι T.card) from ⟨tuple T j hj⟩)
  have he (x : Tuple ι 2) : C.pairInfo x = 1/(s:ℝ) + 1/(s:ℝ) - C.h (targets x) (x none) := by
    unfold pairInfo
    rw [C.h_singleton (show x (some 0) ≠ x none from x.injective.ne (by simp)),
      C.h_singleton (show x (some 1) ≠ x none from x.injective.ne (by simp))]
  simp_rw [he]
  rw [expect_sub_distrib,Fintype.expect_const]
  have hp : 0 < (s:ℝ) := by exact_mod_cast (by have := C.hs;omega : 0 < s)
  change 1/(s:ℝ)+1/(s:ℝ)-C.hbar 2 ≤ _
  have h2 := C.h_two ht
  field_simp at h2 ⊢
  linarith

end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Shannon.Code

