module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Rigidity
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Active

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Polynomial Module
variable {F : Type*} [Field F] [Fintype F] {q t m i : ℕ}
namespace Data
variable (D : Data F q t) {c : F} (hc : c ≠ 0) (hw : ∀ x, D.w x = c)

include hw in
theorem const_coeff (f : F[X]) (hf : f.natDegree < q*q) (hi : i < q*q) :
    (D.phi f).coeff (swap q i) = c * f.coeff i ^ q := by
  have he : D.phi f = c • twisted q f := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := id) Function.injective_id
    · intro x
      rw [phi_eval,hw,eval_smul,twisted_eval D.card D.frob D.power (by omega),smul_eq_mul]
    · rw [D.card]
      exact max_lt (D.phi_lt _) ((natDegree_smul_le _ _).trans_lt (twisted_degree D.pos _))
  rw [he,AddMonoidAlgebra.coeff_smul_apply, coeff_swap D.pos hi,smul_eq_mul]

include hc hw in
theorem large_swap {f : F[X]} (hf : D.InHull f) (hi : i ≤ t)
    (hs : q*q-1-t < swap q i) : f.coeff i = 0 := by
  have ht := D.bound
  have hf' := hf.1
  have hp := Nat.mul_pos D.pos D.pos
  have he := coeff_eq_zero_of_natDegree_lt (((D.hull_iff hf.1).mp hf).1.trans_lt hs)
  rw [D.const_coeff hw f (by omega) (by omega)] at he
  exact (pow_eq_zero_iff D.pos.ne').mp ((mul_eq_zero.mp he).resolve_left hc)

theorem forbid (A : Finset ℕ) (ha : ∀ i ∈ A, i ≤ t)
    (hz : ∀ f, D.InHull f → ∀ i ∈ A, f.coeff i = 0) :
    finrank F D.hull + A.card ≤ t+1 := by
  classical
  obtain ⟨B,hB,hf,hd,_⟩ := D.representatives
  have he : Disjoint (B.image natDegree) A := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨f,h,rfl⟩ := mem_image.mp hi
    exact leadingCoeff_ne_zero.mpr (hf f h).2.1 (hz f (hf f h).1 _ hi')
  have hs : B.image natDegree ∪ A ⊆ range (t+1) := by
    intro i hi
    apply mem_range.mpr
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨f,h,rfl⟩ := mem_image.mp hi
      exact Nat.lt_succ_of_le (hf f h).1.1
    · exact Nat.lt_succ_of_le (ha _ hi)
  have := card_le_card hs
  rwa [card_union_of_disjoint he,card_image_of_injOn hd,hB,card_range] at this

end Data

theorem active_count (hm : m < q) : (active q m).card = m*m := by
  have hi : Set.InjOn (fun p : ℕ × ℕ => p.1*q+(q-m+p.2)) ↑((range m) ×ˢ (range m)) := by
    intro p hp r hr he
    have hp' := mem_range.mp (mem_product.mp hp).2
    have hr' := mem_range.mp (mem_product.mp hr).2
    have hh := congrArg (· % q) he
    dsimp only at hh he
    rw [Nat.add_comm (p.1*q), Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega),
      Nat.add_comm (r.1*q), Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)] at hh
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (by omega)) (by omega)
  rw [active,card_image_of_injOn hi,card_product,card_range]

theorem active_high (hm : 2*m < q) (ht : t+m+2 = m*q+q) (hi : i ∈ active q m) :
    i < t ∧ q*q-1-t < swap q i := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  have hp' := mem_range.mp (mem_product.mp hp).2
  have hr' := mem_range.mp (mem_product.mp hp).1
  have hh := Nat.mul_le_mul_right q hr'
  rw [Nat.succ_mul] at hh
  rw [swap,Nat.add_comm (p.1*q), Nat.add_mul_div_right _ _ (by omega : 0 < q),
    Nat.div_eq_of_lt (by omega),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega),
    Nat.mul_add,Nat.mul_sub,Nat.mul_comm q m]
  have hq := Nat.mul_le_mul_right q (show m+1 ≤ q by omega)
  rw [Nat.succ_mul] at hq
  omega

theorem swap_other (hq : 4 ≤ q) (hm : 2*m < q) (ht : t+m+2 = m*q+q) :
    t < swap q (q*q-1-t) := by
  have hm' := Nat.mul_le_mul_right q (show m+1 ≤ q by omega)
  rw [Nat.succ_mul] at hm'
  have he : t = q-m-2+q*m := by rw [Nat.mul_comm q]; omega
  rw [swap_complement (by omega) (by omega),swap,he,Nat.add_mul_div_left _ _ (by omega : 0 < q),
    Nat.div_eq_of_lt (by omega),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),
    Nat.mul_sub,Nat.mul_sub,Nat.mul_comm q m]
  have := Nat.mul_le_mul_left q (show m+2 ≤ q by omega)
  rw [Nat.mul_add,Nat.mul_comm q m] at this
  omega

theorem Data.constant_upper (D : Data F q t) (hq : 4 ≤ q) (hm : 2*m < q)
    (ht : t+m+2 = m*q+q) (hn : D.length = q*q+1)
    {c : F} (hc : c ≠ 0) (hw : ∀ x, D.w x = c) :
    finrank F D.hull + m*m ≤ t := by
  have htop : ∀ f, D.InHull f → f.coeff t = 0 := by
    intro f hf
    have ht' := D.bound
    have hf' := hf.1
    have hq' := Nat.mul_pos D.pos D.pos
    have he := ((D.hull_iff hf.1).mp hf).2
    have hs := swap_other hq hm ht
    have hi : q*q-1-t < q*q := by omega
    have hh := D.const_coeff hw f (by omega) (swap_lt D.pos hi)
    rw [swap_swap D.pos hi,coeff_eq_zero_of_natDegree_lt (hf.1.trans_lt hs),
      zero_pow D.pos.ne',mul_zero,he] at hh
    exact (pow_eq_zero_iff D.pos.ne').mp ((mul_eq_zero.mp hh).resolve_left (D.full_support hn).1)
  have ha : ∀ i ∈ insert t (active q m), i ≤ t := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact le_rfl
    exact (active_high hm ht hi).1.le
  have hz : ∀ f, D.InHull f → ∀ i ∈ insert t (active q m), f.coeff i = 0 := by
    intro f hf i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact htop f hf
    have hh := active_high hm ht hi
    exact D.large_swap hc hw hf hh.1.le hh.2
  have := D.forbid _ ha hz
  rw [card_insert_of_notMem (fun h => (active_high hm ht h).1.false),active_count (by omega)] at this
  omega

end InfoTheory.PaperProofs.MaximalHermitianHullMds
