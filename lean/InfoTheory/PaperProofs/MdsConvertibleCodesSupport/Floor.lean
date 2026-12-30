module
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Cut
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Staggered
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Promotion

@[expose] public section
noncomputable section

/-! Integer consequences of equality in the basic row bound.
A subset containing every entry above the floor replaces sorting. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {N J : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
  {q a k r f d m : ℕ} {p u : J → ℕ}

omit [Fintype N] in
theorem subset_floor {S : Finset N} (w : N → ℕ) (t M : ℕ)
    (ht : 0 < t) (ht' : t ≤ S.card)
    (h : ∀ L ⊆ S, L.card = t → ∑ i ∈ L, w i ≤ M) :
    (∑ i ∈ S, w i) ≤ M + (S.card-t)*(M/t) := by
  let H := S.filter fun i => M/t < w i
  have hh : H.card ≤ t := by
    by_contra! hbad
    obtain ⟨L,hL,hc⟩ := exists_subset_card_eq hbad.le
    have hlu := h L (hL.trans (filter_subset _ _)) hc
    have hll : t*(M/t+1) ≤ ∑ i ∈ L, w i := by
      simpa [hc] using sum_le_sum (s := L) (fun i hi =>
        show M/t+1 ≤ w i from (mem_filter.mp (hL hi)).2)
    exact (Nat.lt_mul_div_succ M ht).not_ge (hll.trans hlu)
  obtain ⟨L,hH,hL,hc⟩ := exists_subsuperset_card_eq (filter_subset _ _) hh ht'
  have hr : (∑ i ∈ S \ L, w i) ≤ (S.card-t)*(M/t) := by
    have hu (i : N) (hi : i ∈ S \ L) : w i ≤ M/t := by
      obtain ⟨hi',hnot⟩ := mem_sdiff.mp hi
      exact le_of_not_gt fun he => hnot (hH (mem_filter.mpr ⟨hi',he⟩))
    simpa [card_sdiff_of_subset hL,hc] using sum_le_sum hu
  rw [← sum_sdiff hL]
  rw [add_comm]; exact Nat.add_le_add (h _ hL hc) hr

def charge (f : ℕ) (p : J → ℕ) := ∑ j, min (p j) f

namespace Row
variable (C : Row N q a k r f p u)

theorem charge_le : (charge f p : ℝ) ≤ ∑ i, C.rate i := by
  obtain ⟨h₁,h₂⟩ := basic_lp C.feasible
  exact h₂.trans (h₁.trans_eq C.cost)

theorem full_at_charge (hp : ∀ j, p j = 0 ∨ f < p j)
    (he : (∑ i, C.rate i) = (charge f p : ℝ)) : u = p := by
  obtain ⟨h₁,h₂⟩ := basic_lp C.feasible
  have h := h₂.antisymm (h₁.trans_eq (C.cost.trans he))
  rw [Nat.cast_sum] at h
  have hpt (j : J) (_ : j ∈ univ) :
      ((min (p j) f : ℕ) : ℝ) ≤ (p j : ℝ) - ↑(u j-f) := by
    apply le_sub_iff_add_le.mpr
    have := C.sub j
    exact_mod_cast (show min (p j) f + (u j-f) ≤ p j by omega)
  ext j
  have eqn := (sum_eq_sum_iff_of_le hpt).mp h j (mem_univ _)
  have he' : min (p j) f + (u j-f) = p j := by
    have ht := eq_sub_iff_add_eq.mp eqn
    exact_mod_cast ht
  have := hp j
  have := C.sub j
  omega

variable (B : Row N q a k r f p u) {D : ℕ}

theorem saturated (hD : retired p u = D) (hp : ∀ j, u j = 0 ∨ f < u j)
    (he : (∑ i, B.rate i) = ((charge f u + D : ℕ) : ℝ)) :
    (∀ j, B.deficit (B.g j) = 1) ∧
      (∑ i ∈ B.v, B.len i) = (charge f u+D)*a ∧ B.v.card = r+D := by
  have hv : B.v.card = r+D := by
    have h := B.vc
    rw [hD] at h
    exact_mod_cast h
  have hc := B.feasible.c0
  rw [hD] at hc
  have hh := B.cost.trans he
  unfold readCost charge at hh
  rw [hD,Nat.cast_add,Nat.cast_sum] at hh
  have hpt (j : J) (_ : j ∈ univ) : ((min (u j) f : ℕ) : ℝ) ≤
      ((min (u j) f : ℕ) : ℝ)*B.deficit (B.g j)+(u j : ℝ)*(1-B.deficit (B.g j)) := by
    have he' : ((min (u j) f : ℕ) : ℝ) ≤ u j := Nat.cast_le.mpr (min_le_left _ _)
    linarith only [mul_nonneg (sub_nonneg.mpr he')
      (sub_nonneg.mpr (B.deficit_box (B.g j)).2)]
  have hs := sum_le_sum hpt
  have hzero (j : J) : B.deficit (B.g j) = 1 := by
    have ht := (sum_eq_sum_iff_of_le hpt).mp (hs.antisymm (by
      rw [sum_add_distrib]; linarith only [hc,hh])) j (mem_univ _)
    rcases hp j with hj | hj
    · have hgj := card_eq_zero.mp ((B.gc j).trans hj)
      simp [deficit,mean,hgj]
    rw [min_eq_right hj.le] at ht
    apply le_antisymm (B.deficit_box _).2
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (Nat.cast_lt.mpr hj : (f : ℝ) < u j))
    linarith only [ht]
  refine ⟨hzero,?_,hv⟩
  have hh' := B.cost.trans he
  simp only [readCost,hD,hzero,sub_self,mul_zero,sum_const_zero] at hh'
  have hV := B.weight B.v
  rw [hv] at hV
  simp only [Storage.loss,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,hv] at hV
  rw [Nat.cast_add] at hV
  have hsV : (∑ i ∈ B.v, B.rate i) = ((charge f u + D : ℕ) : ℝ) := by linarith only [hV,hh']
  unfold Storage.rate at hsV
  rw [← sum_div,div_eq_iff (Nat.cast_pos.mpr B.packet : 0 < (a : ℝ)).ne'] at hsV
  exact_mod_cast hsV

theorem subset_cap (hD : retired p u = D) (hp : ∀ j, u j = 0 ∨ f < u j)
    (he : (∑ i, B.rate i) = ((charge f u + D : ℕ) : ℝ))
    (j : J) (hj : f < u j) (L : Finset N) (hl : L ⊆ B.v) (hc : L.card = u j+D) :
    ∑ i ∈ L, B.len i ≤ (f+D)*a := by
  obtain ⟨hz,ht,hv⟩ := B.saturated hD hp he
  let b := Function.update (fun t => min (u t) f) j (u j)
  have hb (t) : b t ≤ u t := by
    by_cases hh : t = j
    · simp [b,hh]
    simp [b,hh]
  choose U hU hcard hsum using fun i => B.take (B.g i) (b i) (by rw [B.gc]; exact hb i)
  have hg (i) (hi : i ∈ ({j} : Finset J)ᶜ) : (U i).card ≤ f := by
    have hh : i ≠ j := by simpa using hi
    simp [hcard,b,hh]
  have hsize : (B.v \ L).card + ∑ i ∈ ({j} : Finset J), (U i).card = r := by
    rw [sum_singleton,hcard,show b j = u j from Function.update_self ..]
    have := card_sdiff_add_card_eq_card hl
    omega
  have hsumAll := sum_le_sum (s := univ) fun i _ => hsum i
  simp only [hz,mul_one] at hsumAll
  have hbb : (∑ i, (b i : ℝ)) + f = (charge f u : ℝ) + u j := by
    unfold charge
    rw [Nat.cast_sum,← sum_erase_add _ (fun i => (b i : ℝ)) (mem_univ j),
      ← sum_erase_add _ (fun i => ((min (u i) f : ℕ) : ℝ)) (mem_univ j)]
    have hsame : (∑ i ∈ univ.erase j, (b i : ℝ)) =
        ∑ i ∈ univ.erase j, ((min (u i) f : ℕ) : ℝ) :=
      sum_congr rfl fun i hi => by simp [b,(mem_erase.mp hi).1]
    rw [hsame,show b j = u j from Function.update_self ..,min_eq_right hj.le]
    ring
  have hcard' : ((B.v \ L).card : ℝ)+u j = (r : ℝ) := by
    rw [sum_singleton,hcard,show b j = u j from Function.update_self ..] at hsize
    exact_mod_cast hsize
  have hV : (∑ i ∈ B.v, B.rate i) = ((charge f u + D : ℕ) : ℝ) := by
    unfold Storage.rate
    rw [← sum_div,div_eq_iff (Nat.cast_pos.mpr B.packet : 0 < (a : ℝ)).ne']
    exact_mod_cast ht
  rw [← sum_sdiff hl] at hV
  have hL : (∑ i ∈ L, B.rate i) ≤ ((f+D : ℕ) : ℝ) := by
    have hcut := B.node_cut (B.v \ L) sdiff_subset U hU {j} hg (Or.inr hsize)
    have hmain := (add_le_add le_rfl hsumAll).trans hcut
    simp only [Storage.loss,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hmain
    rw [Nat.cast_add] at hV ⊢
    linarith only [hmain,hV,hbb,hcard']
  unfold Storage.rate at hL
  rw [← sum_div,div_le_iff₀ (Nat.cast_pos.mpr B.packet : 0 < (a : ℝ))] at hL
  exact_mod_cast hL

theorem matched_floor (hD : retired p u = D) (hp : ∀ j, u j = 0 ∨ f < u j)
    (he : (∑ i, B.rate i) = ((charge f u+D : ℕ) : ℝ))
    (j : J) (hj : f < u j) (hr : u j ≤ r) :
    (charge f u+D)*a ≤ (f+D)*a + (r-u j)*((f+D)*a/(u j+D)) := by
  obtain ⟨_,ht,hv⟩ := B.saturated hD hp he
  have h := subset_floor B.len (u j+D) ((f+D)*a) (by omega)
    (by omega) (B.subset_cap hD hp he j hj)
  rw [ht,hv,Nat.add_sub_add_right] at h
  exact h

theorem floor_necessary (hp : ∀ j, p j = 0 ∨ f < p j)
    (he : (∑ i, C.rate i) = (charge f p : ℝ))
    (j : J) (hj : f < p j) (hr : p j ≤ r) :
    charge f p*a ≤ f*a + (r-p j)*(f*a/p j) := by
  have heq := C.full_at_charge hp he
  subst u
  exact C.matched_floor (D := 0) (by simp) hp he j hj hr

end Row
end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! All-partition necessity at high redundancy. A weighted count
locates a row with at most one group larger than d. This avoids
building and rooting the bipartite support graph. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {I J N : Type} [Fintype I] [Fintype J] [DecidableEq J]
  [Fintype N] [DecidableEq N] {m b d f r q a : ℕ}

theorem charge_column (hm : 2 ≤ m) (hf : 0 < f) (hfd : f < d)
    (x : I → ℕ) (hx : ∀ i, x i ≤ m*d) (he : ∑ i, x i = (b*m+1)*d) :
    (b+1)*f ≤ charge f x ∧ (charge f x = (b+1)*f →
      (∀ i, x i = 0 ∨ d ≤ x i) ∧ (univ.filter fun i => 0 < x i).card = b+1) := by
  have hd := hf.trans hfd
  have h := capped_column (by omega : 1 ≤ m) x hx he
  have hpt (i) (_ : i ∈ univ) : f*min (x i) d ≤ min (x i) f * d := by
    rcases le_total (x i) f with hl | hl
    · rw [min_eq_left hl,min_eq_left (hl.trans hfd.le),Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hfd.le
    rw [min_eq_right hl]
    exact Nat.mul_le_mul_left _ (min_le_right _ _)
  have hsum := sum_le_sum hpt
  have hgoal : (b+1)*f*d ≤ ∑ i, f*min (x i) d := by
    rw [← mul_sum,mul_assoc,mul_left_comm]
    simpa only [← mul_assoc] using Nat.mul_le_mul_left f h
  have hle := hgoal.trans hsum
  rw [← sum_mul] at hle
  refine ⟨Nat.le_of_mul_le_mul_right hle hd,?_⟩
  intro hh
  unfold charge at hh
  have hsame := hsum.antisymm (by rw [← sum_mul,hh]; exact hgoal)
  have hbig (i) : x i = 0 ∨ d ≤ x i := by
    have ht := (sum_eq_sum_iff_of_le hpt).mp hsame i (mem_univ _)
    rcases eq_zero_or_pos (x i) with h0 | h0
    · exact Or.inl h0
    right
    rcases le_total (x i) f with hl | hl
    · rw [min_eq_left hl,min_eq_left (hl.trans hfd.le),Nat.mul_comm] at ht
      exact False.elim ((Nat.mul_lt_mul_of_pos_left hfd h0).ne ht)
    rw [min_eq_right hl] at ht
    have heq := Nat.eq_of_mul_eq_mul_left hf ht
    exact heq ▸ min_le_left _ _
  refine ⟨hbig,?_⟩
  have hsum' : (∑ i, min (x i) f) = ∑ i, if 0 < x i then f else 0 := by
    refine sum_congr rfl fun i _ => ?_
    rcases hbig i with h0 | h0
    · simp [h0]
    simp [hd.trans_le h0,min_eq_right (hfd.le.trans h0)]
  rw [hsum',← sum_filter,sum_const,smul_eq_mul] at hh
  exact Nat.eq_of_mul_eq_mul_right hf hh

def weight (m d n : ℕ) := (if d < n then 1 else 0) + (if m*d = n then 1 else 0)

theorem weight_column (hm : 2 ≤ m) (hd : 0 < d) (x : I → ℕ)
    (he : ∑ i, x i = (b*m+1)*d) (hc : (univ.filter fun i => 0 < x i).card = b+1) :
    (∑ i, weight m d (x i)) ≤ 2*b := by
  classical
  let A := univ.filter fun i => m*d = x i
  let B := univ.filter fun i => d < x i
  have hmd : d < m*d := by simpa using Nat.mul_lt_mul_of_pos_right (show 1 < m from hm) hd
  have hA : A ⊆ B := fun i hi => mem_filter.mpr
    ⟨mem_univ _,hmd.trans_eq (mem_filter.mp hi).2⟩
  have hB : B.card ≤ b+1 := (card_le_card (show B ⊆ univ.filter (fun i => 0 < x i)
    from fun i hi => mem_filter.mpr ⟨mem_univ _,hd.trans (mem_filter.mp hi).2⟩)).trans_eq hc
  have hs : (∑ i ∈ A, x i) = A.card*(m*d) := by
    rw [sum_congr rfl (g := fun _ => m*d) (fun i hi => (mem_filter.mp hi).2.symm)]
    simp
  have hbound : A.card ≤ b := by
    by_contra! hbad
    have hle := (Nat.mul_le_mul_right (m*d) hbad).trans
      (hs.symm.trans_le ((sum_le_sum_of_subset (subset_univ _)).trans_eq he))
    rw [Nat.succ_mul,add_mul _ 1,one_mul,Nat.mul_assoc] at hle
    omega
  have hab : B.card + A.card ≤ 2*b := by
    by_cases h : B.card ≤ b
    · omega
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (B \ A).card by
      rw [card_sdiff_of_subset hA]; omega)
    have hj' := mem_sdiff.mp hj
    have ht : ∑ i ∈ insert j A, x i ≤ (b*m+1)*d :=
      (sum_le_sum_of_subset (subset_univ _)).trans_eq he
    rw [sum_insert hj'.2,hs,add_mul _ 1,one_mul,Nat.mul_assoc] at ht
    have hgt := (mem_filter.mp hj'.1).2
    have hlt : A.card < b := by
      by_contra! hbad
      have := Nat.mul_le_mul_right (m*d) hbad
      omega
    omega
  simp only [weight,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact hab

def degree (x : J → ℕ) := (univ.filter fun j => 0 < x j).card

theorem light_row (hm : 2 ≤ m) (hd : 0 < d) (x : J → ℕ)
    (he : ∑ j, x j = m*d) (hx : ∀ j, x j = 0 ∨ d ≤ x j)
    (hw : (∑ j, weight m d (x j)) < 2) :
    ∃ j, 2 ≤ degree x ∧ d ≤ x j ∧ x j + (degree x - 1)*d = m*d := by
  let A := univ.filter fun j => 0 < x j
  have hsum : ∑ j ∈ A, x j = m*d := by
    unfold A
    rw [sum_filter]
    refine Eq.trans (sum_congr rfl ?_) he
    intro j _
    split <;> omega
  have hA : A.Nonempty := by
    by_contra! hh
    rw [hh,sum_empty] at hsum
    exact (Nat.mul_pos (by omega : 0 < m) hd).ne hsum
  obtain ⟨j,hj,hmax⟩ := exists_max_image A x hA
  have hj' : d ≤ x j := (hx j).resolve_left (mem_filter.mp hj).2.ne'
  have hsmall (i) (hi : i ∈ A.erase j) : x i = d := by
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    have h₀ := (hx i).resolve_left (mem_filter.mp hi).2.ne'
    apply le_antisymm _ h₀
    by_contra! hbad
    have hu : (∑ z ∈ ({i,j} : Finset J), weight m d (x z)) < 2 :=
      (sum_le_sum_of_subset (subset_univ _)).trans_lt hw
    rw [sum_pair hne] at hu
    simp only [weight,ite_eq_left hbad,ite_eq_left (hbad.trans_le (hmax i hi))] at hu
    omega
  have heq : x j + (degree x-1)*d = m*d := by
    rw [← sum_erase_add _ _ hj,sum_congr rfl (g := fun _ => d) hsmall,
      sum_const,smul_eq_mul,card_erase_of_mem hj] at hsum
    unfold degree A at *
    omega
  have hdeg : 2 ≤ degree x := by
    by_contra! hh
    rw [show degree x - 1 = 0 by omega,zero_mul,add_zero] at heq
    have hu := (single_le_sum (fun i _ => Nat.zero_le (weight m d (x i))) (mem_univ j)).trans_lt hw
    have hmd : d < m*d := by simpa using Nat.mul_lt_mul_of_pos_right (show 1 < m from hm) hd
    simp [weight,heq,hmd] at hu
  exact ⟨j,hdeg,hj',heq⟩


omit [DecidableEq J] in
theorem charge_degree (x : J → ℕ) (hx : ∀ i, x i = 0 ∨ f < x i) :
    charge f x = degree x * f := by
  unfold charge degree
  rw [← smul_eq_mul,← sum_const, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases hx i with h | h
  · simp [h]
  simp [min_eq_right h.le,(Nat.zero_le f).trans_lt h]

theorem lift_floor {t n C : ℕ} (ht : 2 ≤ t) (hn : d ≤ n) (hd : 0 < d)
    (he : n+(t-1)*d = m*d) (h : t*C ≤ C+(r-n)*(C/n)) :
    (m-1)*C ≤ (r-d)*(C/d) := by
  let l := m-(t-1)
  have htd : (t-1)*d < m*d := by omega
  have ht' : t-1 < m := Nat.lt_of_mul_lt_mul_right htd
  have hl : 1 ≤ l := by unfold l; omega
  have hl' : l*d = n := by unfold l; rw [Nat.sub_mul]; omega
  have hlm : l*(t-1) ≥ m-1 := by
    have hs : l+(t-1) = m := Nat.sub_add_cancel ht'.le
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hl
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t-1 by omega)
    rw [hi,hj] at hs ⊢
    simp only [add_mul,mul_add,one_mul,mul_one]
    omega
  have hq : l*(C/n) ≤ C/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_right_comm,hl']
    exact Nat.mul_div_le _ _
  have h' : (t-1)*C ≤ (r-n)*(C/n) := by rw [Nat.sub_mul,one_mul]; omega
  refine (Nat.mul_le_mul_right C hlm).trans ?_
  rw [Nat.mul_assoc]
  refine (Nat.mul_le_mul_left l h').trans ?_
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul (Nat.sub_le_sub_left hn r) hq

variable {P U : I → J → ℕ} (R : ∀ i, Row N q a (m*d) r f (P i) (U i))

theorem high_bound (hm : 2 ≤ m) (hI : Fintype.card I = b*m+1) (hJ : Fintype.card J = m)
    (hf : 0 < f) (hfd : f < d)
    (hcols : ∀ j, ∑ i, P i j = (b*m+1)*d) :
    ((b*m+m : ℕ) : ℝ)*f ≤ readTotal R ∧
    (readTotal R = ((b*m+m : ℕ) : ℝ)*f →
      (∀ i j, P i j = 0 ∨ d ≤ P i j) ∧ U = P ∧
      (∀ i, (∑ n, (R i).rate n) = (charge f (P i) : ℝ)) ∧
      ∃ i j, 2 ≤ degree (P i) ∧ d ≤ P i j ∧ P i j + (degree (P i)-1)*d = m*d) := by
  have hhp (i : I) (j : J) : P i j ≤ m*d :=
    (single_le_sum (fun t _ => Nat.zero_le (P i t)) (mem_univ j)).trans_eq (R i).total
  have he (j) := charge_column hm hf hfd (fun i => P i j) (fun i => hhp i j) (hcols j)
  have hc : (∑ _j : J, (b+1)*f) = (b*m+m)*f := by
    rw [sum_const,card_univ,hJ,smul_eq_mul]; ring
  have hs := sum_le_sum (s := univ) fun j _ => (he j).1
  have htotal : (∑ i, charge f (P i)) = ∑ j, charge f (fun i => P i j) := by
    unfold charge; exact sum_comm
  have hnat : (b*m+m)*f ≤ ∑ i, charge f (P i) := by rw [htotal,← hc]; exact hs
  have hcast : ((b*m+m : ℕ) : ℝ)*f ≤ ∑ i, (charge f (P i) : ℝ) := by exact_mod_cast hnat
  have hlo : (∑ i, (charge f (P i) : ℝ)) ≤ readTotal R :=
    sum_le_sum fun i _ => (R i).charge_le
  refine ⟨hcast.trans hlo,?_⟩
  intro h
  have h₁ := hcast.antisymm (hlo.trans_eq h)
  have h₂ := hlo.antisymm (h.trans h₁).le
  have hrow (i) : (∑ n, (R i).rate n) = (charge f (P i) : ℝ) :=
    ((sum_eq_sum_iff_of_le (fun i (_ : i ∈ univ) => (R i).charge_le)).mp h₂ i (mem_univ _)).symm
  have hnat' : (b*m+m)*f = ∑ i, charge f (P i) := by exact_mod_cast h₁
  have hcol (j) := (he j).2 (((sum_eq_sum_iff_of_le
    (fun j (_ : j ∈ univ) => (he j).1)).mp (hc.trans (hnat'.trans htotal)) j (mem_univ _)).symm)
  have hbig (i j) := (hcol j).1 i
  have heq : U = P := funext fun i => (R i).full_at_charge
    (fun j => (hbig i j).imp_right (fun h => hfd.trans_le h)) (hrow i)
  refine ⟨hbig,heq,hrow,?_⟩
  have hw := sum_le_sum (s := univ) fun j _ =>
    weight_column hm (hf.trans hfd) (fun i => P i j) (hcols j) (hcol j).2
  rw [sum_comm,sum_const,card_univ,hJ,smul_eq_mul] at hw
  have hex : ∃ i, (∑ j, weight m d (P i j)) < 2 := by
    by_contra! hbad
    have h' := (sum_le_sum (s := univ) fun i _ => hbad i).trans hw
    rw [sum_const,card_univ,hI,smul_eq_mul] at h'
    rw [show (b*m+1)*2 = m*(2*b)+2 by ring] at h'
    omega
  obtain ⟨i,hi⟩ := hex
  exact ⟨i,light_row hm (hf.trans hfd) (P i) (R i).total (hbig i) hi⟩

theorem high_floor (hm : 2 ≤ m) (hI : Fintype.card I = b*m+1) (hJ : Fintype.card J = m)
    (hf : 0 < f) (hfd : f < d) (hr : m*d ≤ r)
    (hcols : ∀ j, ∑ i, P i j = (b*m+1)*d)
    (he : readTotal R = ((b*m+m : ℕ) : ℝ)*f) :
    (m-1)*(f*a) ≤ (r-d)*(f*a/d) := by
  obtain ⟨hbig,_,hrow,i,j,ht,hj,h⟩ := (high_bound R hm hI hJ hf hfd hcols).2 he
  have hp (v) := (hbig i v).imp_right (fun h => hfd.trans_le h)
  have hb := (R i).floor_necessary hp (hrow i) j (hfd.trans_le hj) (by omega)
  rw [charge_degree _ hp,Nat.mul_assoc] at hb
  exact lift_floor ht hj (hf.trans hfd) h hb

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! A uniform single-cut estimate for the low redundancy regime.
P is the capped potential, z its distance to the balanced row.
L and U are active-column shortfalls to r, measured in the profile
and in its matching. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

namespace Slope

variable {m f r d t P z G s L U O D b e Z W g : ℝ}

structure Data (m f r d t P z G : ℝ) : Prop where
  hm : 2 ≤ m
  hf : 0 < f
  hr : f < r
  hd : r ≤ d
  hP : 0 ≤ P
  hz : 0 ≤ z
  hze : z = (m-1)*d-P
  ht : t*d*(r+(m-1)*f) = f*(m*d+r-f)
  hG : G = m*d-f-t*P

theorem Data.rate (H : Data m f r d t P z G) : 0 < t ∧ t < 1 ∧ f < r*t := by
  have hm : 0 < m-1 := by linarith only [H.hm]
  have hf := H.hf
  have hr := H.hf.trans H.hr
  have hd := hr.trans_le H.hd
  have hp : 0 < d*(r+(m-1)*f) := by positivity
  have hdiff := sub_pos.mpr H.hr
  have hd' := sub_pos.mpr (H.hr.trans_le H.hd)
  have h₁ : f < r*t := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [congrArg (r*·) H.ht,mul_pos (mul_pos hf hdiff)
      (show 0 < (m-1)*d+r by positivity)]
  refine ⟨pos_of_mul_pos_right (hf.trans h₁) hr.le,?_,h₁⟩
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [H.ht,mul_pos hdiff hd']

theorem Data.gain (H : Data m f r d t P z G) :
    (r+(m-1)*f)*G = r*m*(d-f) + t*(r+(m-1)*f)*z ∧
    f*(G+r) = t*r*d+f*t*z ∧ 0 < G := by
  have he : (r+(m-1)*f)*G = r*m*(d-f)+t*(r+(m-1)*f)*z := by
    rw [H.hG,H.hze]
    linarith only [congrArg ((m-1)*·) H.ht]
  refine ⟨he,?_,?_⟩
  · rw [H.hG,H.hze]
    linarith only [H.ht]
  have hm : 0 < m-1 := by linarith only [H.hm]
  have hf := H.hf
  have hr := H.hf.trans H.hr
  have ht := H.rate.1
  have hz := H.hz
  have hm' : 0 < m := by linarith only [H.hm]
  have hd := sub_pos.mpr (H.hr.trans_le H.hd)
  have hp : 0 < (r+(m-1)*f)*G := by rw [he]; positivity
  exact pos_of_mul_pos_right hp (by positivity)

theorem Data.margin (H : Data m f r d t P z G) (hs : 1 ≤ s)
    (hO : 0 ≤ O) (hL : 0 ≤ L) (hc : L ≤ z+O-(m-s)*d)
    (hgt : 0 < P) :
    r*(m*d-O-s*f)-G*f*s+f*L ≤ (r-f)*G ∧
    (r*(m*d-O-s*f)-G*f*s+f*L = (r-f)*G → z = 0 ∧ L = 0 ∧ O = 0) := by
  have h₀ := H.gain.1
  have h₁ := H.gain.2.1
  have hf := H.hf
  have ht := H.rate.1
  have hr := hf.trans H.hr
  have hp := sub_pos.mpr H.rate.2.2
  have ht' := sub_pos.mpr H.rate.2.1
  have hs' := sub_nonneg.mpr hs
  have hz := H.hz
  let b := z+O-(m-s)*d
  have hb : 0 ≤ b := hL.trans hc
  have he :
      (r-f)*G-(r*(m*d-O-s*f)-G*f*s+f*L) =
        t*(s-1)*f*z+r*(1-t)*O+(r*t-f)*b+f*(b-L) := by
    unfold b
    linarith only [h₀,congrArg ((m-s)*·) h₁]
  have hl : 0 ≤ b-L := sub_nonneg.mpr hc
  have h1 : 0 ≤ t*(s-1)*f*z := by positivity
  have h2 : 0 ≤ r*(1-t)*O := by positivity
  have h3 : 0 ≤ (r*t-f)*b := by positivity
  have h4 : 0 ≤ f*(b-L) := by positivity
  refine ⟨by linarith only [he,h1,h2,h3,h4],?_⟩
  intro hh
  have hzero : O = 0 := le_antisymm (le_of_mul_le_mul_left (by
    rw [mul_zero]; linarith only [he,h1,h3,h4,hh]) (mul_pos hr ht')) hO
  have hzero' : b = 0 := le_antisymm (le_of_mul_le_mul_left (by
    rw [mul_zero]; linarith only [he,h1,h2,h4,hh]) hp) hb
  have hs1 : 1 < s := by
    by_contra! hh
    have hx := hs.antisymm hh
    subst s
    unfold b at hzero'
    linarith only [hzero,hzero',hgt,H.hze]
  refine ⟨le_antisymm ?_ hz,le_antisymm (hc.trans_eq hzero') hL,hzero⟩
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos ht (sub_pos.mpr hs1)) hf)
  rw [mul_zero]
  linarith only [he,h2,h3,h4,hh]

/-- The short-group correction costs at most r times its shortfall.
No assumption on which cuts are tight is needed. -/
theorem singleton {u h : ℝ} (hf : 0 < f) (hr : f < r) (hu : f < u)
    (hG : 0 ≤ G) (hb : 0 ≤ b) (hZ : r*b ≤ Z)
    (hc : (min u r-f)*h ≤ Z-(r-min u r)*b)
    (hw : 0 ≤ r*(u-f)-G*f) :
    (r-f)*((r*(u-f)-G*f)*h) ≤ (r*(u-f)-G*f)*Z+
      r*(r-min u r)*(Z-(r-f)*b) := by
  rcases le_total r u with hi | hi
  · rw [min_eq_right hi] at hc ⊢
    linarith only [mul_le_mul_of_nonneg_left hc hw]
  rw [min_eq_left hi] at hc ⊢
  have ht : (u-f)*Z ≤ (r-f)*(Z-(r-u)*b) := by
    linarith only [mul_le_mul_of_nonneg_left hZ (sub_nonneg.mpr hi),
      mul_nonneg (mul_nonneg hf.le (sub_nonneg.mpr hi)) hb]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
  linarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg (sub_nonneg.mpr hr.le) hw),
    mul_le_mul_of_nonneg_left ht (mul_nonneg hG hf.le)]

theorem combine (H : Data m f r d t P z G) (hs : 1 ≤ s) (hP : 0 < P)
    (hO : 0 ≤ O) (hL : 0 ≤ L) (hc : L ≤ z+O-(m-s)*d) (hl : L ≤ r)
    (hu : U ≤ D+L) (hD : 0 ≤ D) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hZ : Z = (r+D)*b+e ∨ (L = 0 ∧ 0 < O)) (hrb : r*b ≤ Z) (hp : 0 < Z)
    (hW : (r-f)*W ≤ (r*(m*d-O-D-s*f)-G*f*s)*Z + r*U*(Z-(r-f)*b))
    (hg : r*(g-G) ≤ W-G*Z-r*e) :
    g ≤ G ∧ (g = G → z = 0 ∧ D = 0) := by
  obtain ⟨h₀,h₁⟩ := H.margin hs hO hL hc hP
  have hrf := sub_pos.mpr H.hr
  have hr := H.hf.trans H.hr
  have hl' := sub_nonneg.mpr hl
  have hc' : 0 ≤ Z-(r-f)*b := by
    linarith only [hrb,mul_nonneg H.hf.le hb]
  let M := (r-f)*G-(r*(m*d-O-s*f)-G*f*s+f*L)
  have hm : 0 ≤ M := sub_nonneg.mpr h₀
  have hw : (r-f)*r*(g-G) ≤ -M*Z-(r-f)*(r-L)*(D*b+e) := by
    have hu' := mul_le_mul_of_nonneg_right hu (mul_nonneg hr.le hc')
    unfold M
    rcases hZ with hZ | ⟨hZ,_⟩
    · linarith only [hW,hu',mul_le_mul_of_nonneg_left hg hrf.le,
        congrArg ((r-f)*L*·) hZ]
    rw [hZ] at hu' ⊢
    linarith only [hW,hu',mul_le_mul_of_nonneg_left hg hrf.le]
  have hmz := mul_nonneg hm hp.le
  have hde := add_nonneg (mul_nonneg hD hb) he
  have h₃ := mul_nonneg (mul_nonneg hrf.le hl') hde
  refine ⟨?_,?_⟩
  · apply le_of_mul_le_mul_left _ (mul_pos hrf hr)
    linarith only [hw,hmz,h₃]
  intro heq
  have hm0 : M = 0 := le_antisymm (le_of_mul_le_mul_right (by
    rw [zero_mul]; rw [heq] at hw; linarith only [hw,h₃]) hp) hm
  obtain ⟨hz,hl0,hO0⟩ := h₁ (sub_eq_zero.mp hm0).symm
  have hZ := hZ.resolve_right (fun h => h.2.ne' hO0)
  rw [heq,hm0,hl0] at hw
  have hzero : D*b+e ≤ 0 := by
    apply le_of_mul_le_mul_left _ (mul_pos hrf hr)
    linarith only [hw]
  have hbp : 0 < b := pos_of_mul_pos_right (show 0 < r*b by linarith only [hZ,hp,hzero]) hr.le
  exact ⟨hz,le_antisymm (le_of_mul_le_mul_right (by
    rw [zero_mul]; linarith only [hzero,he]) hbp) hD⟩


theorem general (H : Data m f r d t P z G) (hs : 1 ≤ s) (hP : 0 < P)
    (hO : 0 ≤ O) (hu : U ≤ D+(z+O-(m-s)*d)) (hur : U ≤ D+r) (hu' : 0 ≤ U)
    (hD : 0 ≤ D) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hZ : Z = (r+D)*b+e) (hp : 0 < Z)
    (hW : (r-f)*W ≤ (r*(m*d-O-D-s*f)-G*f*s)*Z + r*U*(Z-(r-f)*b))
    (hg : r*(g-G) ≤ W-G*Z-r*e) :
    g ≤ G ∧ (g = G → z = 0 ∧ D = 0) := by
  have hr := H.hf.trans H.hr
  have hrb : r*b ≤ Z := by linarith only [hZ,mul_nonneg hD hb,he]
  let l := z+O-(m-s)*d
  rcases le_or_gt 0 l with hl | hl
  · exact combine H hs hP hO (le_min hl hr.le) (min_le_left _ _) (min_le_right _ _)
      (by rw [← min_add_add_left]; exact le_min hu hur) hD hb he (Or.inl hZ) hrb hp hW hg
  have hO' : 0 < O-l := sub_pos.mpr (hl.trans_le hO)
  have hD' : 0 ≤ D+l := hu'.trans hu
  have hW' : (r-f)*W ≤ (r*(m*d-(O-l)-(D+l)-s*f)-G*f*s)*Z + r*U*(Z-(r-f)*b) := by
    linarith only [hW]
  obtain ⟨hg',he'⟩ := combine H hs hP hO'.le (L := 0) le_rfl (by unfold l; linarith)
    hr.le (by rw [add_zero]; exact hu) hD' hb he (Or.inr ⟨rfl,hO'⟩) hrb hp hW' hg
  refine ⟨hg',fun hh => ?_⟩
  obtain ⟨hz,hd⟩ := he' hh
  -- At equality a positive outside mass was impossible in the scalar margin.
  have hm := (H.margin hs hO'.le (L := 0) le_rfl (by unfold l; linarith) hP)
  have hstrict := lt_of_le_of_ne hm.1 (fun he => hO'.ne' (hm.2 he).2.2)
  have hrf := sub_pos.mpr H.hr
  have hZb : 0 ≤ Z-(r-f)*b := by linarith only [hrb,mul_nonneg H.hf.le hb]
  have hu0 : U ≤ 0 := hu.trans_eq hd
  exfalso
  rw [hh] at hg
  rw [hd] at hW'
  linarith only [mul_lt_mul_of_pos_right hstrict hp,hW',mul_le_mul_of_nonneg_left hg hrf.le,
    mul_nonneg (mul_nonneg hrf.le hr.le) he,
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.le hu0) hZb]

theorem short_only (H : Data m f r d t P z G) (hz : 0 < z)
    (hs : s ≤ m) (hp : 0 < Z) (he : 0 ≤ e) (hmax : 0 ≤ r*(r-f)-G*f)
    (hW : (r-f)*W ≤ s*((r*(r-f)-G*f)*Z)) (hg : r*(g-G) ≤ W-G*Z-r*e) :
    g < G := by
  have ht := H.rate.1
  have hf := H.hf
  have hrf := sub_pos.mpr H.hr
  have hr := hf.trans H.hr
  have hm : 0 < m-1 := by linarith only [H.hm]
  have hm' : 0 < m := by linarith only [H.hm]
  have h₀ : m*(r*(r-f)-G*f) < (r-f)*G := by
    linarith only [H.gain.1,mul_le_mul_of_nonneg_left H.hd (mul_nonneg hr.le hm'.le),
      mul_pos (mul_pos ht (show 0 < r+(m-1)*f by positivity)) hz]
  apply lt_of_mul_lt_mul_left _ (mul_nonneg hr.le hrf.le)
  linarith only [mul_lt_mul_of_pos_right h₀ hp,hW,
    mul_le_mul_of_nonneg_right hs (mul_nonneg hmax hp.le),
    mul_le_mul_of_nonneg_left hg hrf.le,mul_nonneg (mul_nonneg hrf.le hr.le) he]

theorem long_last {u : ℝ} (H : Data m f r d t P z G) (hm : m = 3)
    (hP : P < r) (hD : 0 ≤ D) (hu : m*d-P ≤ u+D) (hur : r ≤ u)
    (hg : r*g ≤ r*(m*d-D-m*f)-2*f*(u-f)) : g < G := by
  have hf := H.hf
  have hr := hf.trans H.hr
  have hd := hr.trans_le H.hd
  have hrf := sub_pos.mpr H.hr
  have ht := H.rate
  subst m
  have ht' : t*P < r := (mul_le_of_le_one_left H.hP ht.2.1.le).trans_lt hP
  apply lt_of_mul_lt_mul_left _ hr.le
  rw [H.hG]
  rcases le_total r (2*f) with h | h
  · linarith only [hg,mul_lt_mul_of_pos_left (ht'.trans_le h) hr,
      mul_nonneg hr.le hD,mul_nonneg hf.le (sub_nonneg.mpr (H.hr.le.trans hur))]
  have hbound : t*r ≤ 4*f := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [H.ht,mul_le_mul_of_nonneg_left H.hd hf.le,
      mul_nonneg (mul_nonneg ht.1.le hd.le) hf.le,sq_nonneg f]
  have hu' : 2*d ≤ u+D := by linarith only [hu,hP,H.hd]
  linarith only [hg,mul_le_mul_of_nonneg_left hu' hf.le,
    mul_le_mul_of_nonneg_right h hD,mul_le_mul_of_nonneg_right hbound H.hP,
    mul_le_mul_of_nonneg_left (hP.le.trans H.hd) hf.le,mul_pos hf hrf]

end Slope
end InfoTheory.PaperProofs.MdsConvertibleCodes
