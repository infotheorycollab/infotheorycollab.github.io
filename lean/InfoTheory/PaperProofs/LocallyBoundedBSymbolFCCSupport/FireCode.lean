module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Exact
public import Mathlib.RingTheory.AdjoinRoot

/-! Cyclic generators, systematic information sets and two-burst correction. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section FireCode

section Generator

variable {k r t b m l : ℕ} {A Y : Type}

namespace Fire
open Polynomial

variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {α : E} {n c : ℕ} {x : Fin n → F} {g : F[X]}

def word (x : Fin n → F) := ((degreeLTEquiv F n).symm x).val

theorem word_zero : word x = 0 → x = 0 := fun h =>
  (degreeLTEquiv F n).symm.injective (by rw [map_zero];exact Subtype.ext h)

theorem word_sub (x y : Fin n → F) : word (x-y) = word x - word y := by
  unfold word;rw [map_sub];rfl

theorem word_coeff (x : Fin n → F) (i : Fin n) : (word x).coeff i.val = x i :=
  congrFun ((degreeLTEquiv F n).apply_symm_apply x) i

theorem word_deg (h : x ≠ 0) : (word x).natDegree < n :=
  (natDegree_lt_iff_degree_lt (mt word_zero h)).mpr (mem_degreeLT.mp ((degreeLTEquiv F n).symm x).property)

theorem word_eval {B : Type} [CommRing B] [Algebra F B] (x : Fin n → F) (z : B) :
    aeval z (word x) = ∑ i, x i • z^i.val := by
  change aeval z (∑ i, monomial i.val (x i)) = _
  simp only [map_sum,aeval_monomial,Algebra.smul_def]

theorem systematic [Fintype F] (hg : g.Monic) (hd : g.natDegree = r)
    (hn : 0 < k+r) (hdiv : g ∣ Polynomial.X^(k+r)-1) :
    ∃ p : (Fin k → F) → Fin r → F, ∀ u, g ∣ word (cat u (p u)) := by
  have hc : IsCoprime (Polynomial.X : F[X]) g := by
    apply IsCoprime.of_isCoprime_of_dvd_right _ hdiv
    refine ⟨Polynomial.X^(k+r-1),-1,?_⟩
    rw [← pow_succ,Nat.sub_add_cancel hn];ring
  let f (u : Fin k → F) (p : Fin r → F) := AdjoinRoot.mk g (word (cat u p))
  have hin (u) : Function.Injective (f u) := by
    intro p q eq
    let x := cat u p - cat u q
    have h1 : g ∣ word x := by
      rw [AdjoinRoot.mk_eq_zero.symm]
      unfold x
      rw [word_sub,map_sub];exact sub_eq_zero.mpr eq
    have h2 : Polynomial.X^k ∣ word x := by
      apply X_pow_dvd_iff.mpr
      intro j hj
      have h := word_coeff x ⟨j,by omega⟩
      simpa [x,cat,hj] using h
    have h3 := (hc.pow_left (m := k)).mul_dvd h2 h1
    have hx : x = 0 := by
      by_contra hh
      have h4 := natDegree_le_of_dvd h3 (mt word_zero hh)
      rw [natDegree_X_pow_mul k hg.ne_zero,hd] at h4
      have := word_deg hh;omega
    simpa [suffix_cat] using congrArg (suffixVec k r) (sub_eq_zero.mp hx)
  let e : AdjoinRoot g ≃ (Fin g.natDegree → F) := (AdjoinRoot.powerBasis' hg).basis.equivFun.toEquiv
  let _ := Fintype.ofEquiv _ e.symm
  have hu (u) : ∃ p, f u p = 0 :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hin u,by rw [Fintype.card_congr e,hd]⟩).2 0
  choose p hp using hu
  exact ⟨p,fun u => AdjoinRoot.mk_eq_zero.mp (hp u)⟩

def factor (F : Type) [Field F] (c : ℕ) : F[X] := Polynomial.X^c - 1

theorem factor_deg (F : Type) [Field F] (c : ℕ) : (factor F c).natDegree = c := by
  simpa [factor] using natDegree_X_pow_sub_C (n := c) (1:F)

theorem factor_dvd {F : Type} [Field F] (h : c ∣ n) : factor F c ∣ factor F n := by
  obtain ⟨d,rfl⟩ := h
  unfold factor
  rw [pow_mul]
  exact sub_one_dvd_pow_sub_one _ _

variable [Fintype F]

def generator (F : Type) [Field F] [Algebra F E] (c : ℕ) (α : E) :=
  factor F c * minpoly F α

theorem generator_spec [Fintype E] (h : FullPeriod F m α) (hc : 0 < c) (hm : c < m)
    (hd : (minpoly F α).natDegree = m) :
    (generator F c α).Monic ∧ (generator F c α).natDegree = m+c ∧
      generator F c α ∣ factor F (c*(Fintype.card F^m-1)) := by
  have hp := minpoly.monic (IsIntegral.of_finite F α)
  have hf : (factor F c).Monic := monic_X_pow_sub_one hc.ne'
  refine ⟨hf.mul hp,?_,?_⟩
  · rw [generator,natDegree_mul hf.ne_zero hp.ne_zero,factor_deg,hd,add_comm]
  have hcop := (minpoly.irreducible (IsIntegral.of_finite F α)).isCoprime_or_dvd (factor F c)
  have h1 : IsCoprime (minpoly F α) (factor F c) := hcop.resolve_right (by
    intro he
    have h2 := natDegree_le_of_dvd he hf.ne_zero
    rw [factor_deg,hd] at h2;omega)
  apply h1.symm.mul_dvd (factor_dvd (dvd_mul_right _ _))
  apply minpoly.dvd F α
  unfold factor
  rw [map_sub,map_pow,aeval_X,map_one,mul_comm c,pow_mul,← h.order,pow_orderOf_eq_one,one_pow,sub_self]

end Fire

end Generator

section Clusters

variable {k r t b m l : ℕ} {A Y : Type}

namespace Fire
open Polynomial

variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {α : E} {n c : ℕ} {x : Fin n → F} {g : F[X]}

open Singer

def One (x : Fin n → F) (m : ℕ) := ∃ a : Fin n,
  ∀ i ∈ support x, offset n a.val i.val < m

def Two (x : Fin n → F) (c : ℕ) := ∃ a ∈ support x, ∃ b ∈ support x,
  ∃ L K : ℕ, a ≠ b ∧ L+K < c ∧ L < offset n a.val b.val ∧ K < offset n b.val a.val ∧
    ∀ i ∈ support x, offset n a.val i.val ≤ L ∨ offset n b.val i.val ≤ K

theorem from_cut {a j i : ℕ} {D S : Finset ℕ} (_hj : j < n) (ha : a < n)
    (_hne : a ≠ j) (h : step n a j = gap n S j) (hi : i ∈ piece n D S j) :
    offset n a i ≤ gap n S j - gap n D j := by
  obtain ⟨hi,h1⟩ := mem_filter.mp hi
  have hi' := mem_range.mp hi
  obtain ⟨h2,h3⟩ := mem_Icc.mp h1
  unfold offset
  unfold step at *
  split_ifs at * <;> omega

theorem cluster_cases (ht : 1 ≤ b) (hn : 2*t < n) (hc : 2*t < 3*b)
    (hm : 2*t-b+1 ≤ m) (h : x ≠ 0) (hd : dist b 0 x ≤ 2*t) :
    One x m ∨ Two x (2*t-2*b+1) := by
  let D := supp n (neqAt 0 x)
  let S := cuts n b D
  have hD : D ⊆ range n := filter_subset _ _
  have hS : S ⊆ D := filter_subset _ _
  have he (i : Fin n) : i.val ∈ D ↔ i ∈ support x := by
    unfold D;rw [supp_eq];simp [Fin.val_inj]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hn' : D.Nonempty := ⟨i.val,(he i).mpr (mem_support.mpr hi)⟩
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := burst_decomposition n b (2*t) (neqAt 0 x) ht hn' hn hd
  change S.card*b + ∑ j ∈ S, ((piece n D S j).card-1) = dist b 0 x at h6
  change 1 ≤ S.card at h1
  change S.card ≤ 2*t/b at h2
  have h7 : S.card < 3 := h2.trans_lt ((Nat.div_lt_iff_lt_mul ht).mpr hc)
  by_cases hs : S.card = 1
  · obtain ⟨a,ha⟩ := card_eq_one.mp hs
    have ha' : a ∈ S := by simp [ha]
    have han := mem_range.mp (hD (hS ha'))
    have hg := gap_sum (hS.trans hD) ⟨a,ha'⟩
    have hp := piece_card hD hS ha'
    rw [hs,one_mul,ha,sum_singleton] at h6
    rw [ha,sum_singleton] at hg
    rw [ha] at hp
    left
    refine ⟨⟨a,han⟩,fun j hj => ?_⟩
    have h9 := gap_le n a ((he j).mpr hj)
    dsimp only
    unfold step at h9
    unfold offset
    split_ifs at * <;> omega
  have hs' : S.card = 2 := by omega
  obtain ⟨a,z,haz,hs⟩ := card_eq_two.mp hs'
  have ha : a ∈ S := by simp [hs]
  have hz : z ∈ S := by simp [hs]
  have han := mem_range.mp (hD (hS ha))
  have hzn := mem_range.mp (hD (hS hz))
  have h8 := gap_sum (hS.trans hD) ⟨a,ha⟩
  have h9 := gap_le n a hz
  have h10 := gap_le n z ha
  rw [hs,sum_pair haz] at h8
  rw [hs] at h9 h10
  have h11 : step n a z + step n z a = n := by unfold step;split_ifs <;> omega
  have ea : step n a z = gap n S z := by rw [hs];omega
  have ez : step n z a = gap n S a := by rw [hs];omega
  have h12 := (gap_bounds hD (hS ha)).1
  have h13 := (gap_bounds hD (hS hz)).1
  have h14 := piece_card hD hS ha
  have h15 := piece_card hD hS hz
  rw [hs',hs,sum_pair haz] at h6
  have h16 : gap n S z - gap n D z + (gap n S a - gap n D a) < 2*t-2*b+1 := by
    rw [hs] at h14 h15 ⊢
    omega
  right
  refine ⟨⟨a,han⟩,(he _).mp (hS ha),⟨z,hzn⟩,(he _).mp (hS hz),_,_,
    fun h => haz (congrArg Fin.val h),h16,?_,?_,?_⟩
  · dsimp only;rw [← ea];unfold step offset;split_ifs <;> omega
  · dsimp only;rw [← ez];unfold step offset;split_ifs <;> omega
  intro j hj
  obtain ⟨p,hp,hj'⟩ := mem_biUnion.mp (h4 ((he j).mpr hj))
  change j.val ∈ piece n D S p at hj'
  change p ∈ S at hp
  rw [hs] at hp
  rcases mem_insert.mp hp with rfl|hp
  · exact Or.inr (from_cut han hzn haz.symm ez hj')
  obtain rfl := mem_singleton.mp hp
  exact Or.inl (from_cut hzn han haz ea hj')

end Fire

end Clusters

section Residues

variable {k r t b m l : ℕ} {A Y : Type}

namespace Fire
open Polynomial

variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {α : E} {n c : ℕ} {x : Fin n → F} {g : F[X]}

open Singer

variable {B : Type} [CommRing B] [Algebra F B]

theorem move {a i : Fin n} {z : B} (h : z^n = 1) :
    z^a.val*z^offset n a.val i.val = z^i.val := by
  rw [← pow_add]
  unfold offset
  split
  · rw [Nat.add_sub_of_le (by assumption)]
  rw [show a.val+(n-a.val+i.val) = n+i.val by omega,pow_add,h,one_mul]

theorem rotate (a : Fin n) {z : B} (h : z^n = 1) (hz : aeval z (word x) = 0) :
    ∑ i ∈ support x, x i • z^offset n a.val i.val = 0 := by
  rw [word_eval,← sum_subset (subset_univ (support x)) (by
    intro i _ hi
    have hh : x i = 0 := by simpa [mem_support] using hi
    rw [hh,zero_smul])] at hz
  have he : z^a.val * (∑ i ∈ support x, x i • z^offset n a.val i.val) = 0 := by
    rw [mul_sum,← hz]
    exact sum_congr rfl fun i _ => by rw [mul_smul_comm,move h]
  have h1 := congrArg (z^(n-a.val) * ·) he
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel a.isLt.le,h,one_mul,mul_zero] at h1
  exact h1

theorem residue_zero (hc : 0 < c) (hd : c ∣ n) (h : factor F c ∣ word x)
    (a : Fin n) (r : Fin c) :
    ∑ i ∈ (support x).filter (fun i => offset n a.val i.val % c = r.val), x i = 0 := by
  let g := factor F c
  let z := AdjoinRoot.root g
  have hm : g.Monic := monic_X_pow_sub_one hc.ne'
  have hz : z^c = 1 := by
    have h0 : aeval z g = 0 := by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
    change aeval z (Polynomial.X^c-1 : F[X]) = 0 at h0
    rwa [map_sub,map_pow,aeval_X,map_one,sub_eq_zero] at h0
  have hn : z^n = 1 := by
    obtain ⟨d,h'⟩ := hd
    rw [h',pow_mul,hz,one_pow]
  have he : aeval z (word x) = 0 := by
    rw [AdjoinRoot.aeval_eq];exact AdjoinRoot.mk_eq_zero.mpr h
  have hlin : LinearIndependent F (fun j : Fin c => z^j.val) := by
    have h1 := (AdjoinRoot.powerBasis' hm).basis.linearIndependent
    have hh : g.natDegree = c := factor_deg _ _
    have h2 : LinearIndependent F (fun j : Fin g.natDegree => z^j.val) := by
      have eq : (fun j : Fin g.natDegree => z^j.val) = (AdjoinRoot.powerBasis' hm).basis := by
        funext j
        exact ((AdjoinRoot.powerBasis' hm).basis_eq_pow j).symm
      rw [eq];exact h1
    rwa [hh] at h2
  let f (i : Fin n) : Fin c := ⟨offset n a.val i.val % c,Nat.mod_lt _ hc⟩
  let W (j : Fin c) := ∑ i ∈ (support x).filter (fun i => f i = j), x i
  have h1 : ∑ j, W j • z^j.val = 0 := by
    rw [← rotate a hn he,← sum_fiberwise (support x) f]
    refine sum_congr rfl fun j _ => ?_
    unfold W
    rw [sum_smul]
    refine sum_congr rfl fun i hi => ?_
    rw [← (mem_filter.mp hi).2]
    exact congrArg (x i • ·) (pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hz)
  have h2 := Fintype.linearIndependent_iff.mp hlin W h1 r
  simpa only [W,Fin.ext_iff,f] using h2

theorem transfer (hc : 0 < c) (hd : c ∣ n) (h : factor F c ∣ word x)
    (a : Fin n) (z : E) :
    ∑ i ∈ support x, x i • z^(offset n a.val i.val % c) = 0 := by
  let f (i : Fin n) : Fin c := ⟨offset n a.val i.val % c,Nat.mod_lt _ hc⟩
  rw [← sum_fiberwise (support x) f]
  apply sum_eq_zero
  intro j _
  have he : ∑ i ∈ (support x).filter (fun i => f i = j), x i = 0 := by
    simpa only [Fin.ext_iff,f] using residue_zero hc hd h a j
  rw [← zero_smul F (z^j.val),← he,sum_smul]
  exact sum_congr rfl fun i hi => congrArg (x i • ·)
    (congrArg (fun u : Fin c => z^u.val) (mem_filter.mp hi).2)

theorem partner (hc : 0 < c) (hd : c ∣ n) (h : factor F c ∣ word x)
    (a : Fin n) (ha : a ∈ support x) :
    ∃ i ∈ support x, i ≠ a ∧ offset n a.val i.val % c = 0 := by
  have hz := residue_zero hc hd h a ⟨0,hc⟩
  by_contra! hn
  rw [sum_eq_single_of_mem a (by simp [ha,offset])] at hz
  · exact mem_support.mp ha hz
  intro i hi hne
  obtain ⟨hi,h0⟩ := mem_filter.mp hi
  exact (hn _ hi hne h0).elim

end Fire

end Residues

section TwoBurst

variable {k r t b m l : ℕ} {A Y : Type}

namespace Fire
open Polynomial

variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {α : E} {n c : ℕ} {x : Fin n → F} {g : F[X]}

open Singer

variable {a z : Fin n} {L K : ℕ}

theorem complementary (h : a ≠ z) :
    offset n a.val z.val + offset n z.val a.val = n := by
  unfold offset
  split_ifs <;> omega

theorem positive (h : a ≠ z) : 0 < offset n a.val z.val := by
  unfold offset;split <;> omega

theorem directed {i : Fin n} (h : offset n z.val i.val < offset n z.val a.val) :
    offset n a.val i.val = offset n a.val z.val + offset n z.val i.val := by
  unfold offset at *
  split_ifs at * <;> omega

theorem between (hc : 0 < c) (hd : c ∣ n) (h : factor F c ∣ word x)
    (ha : a ∈ support x) (hL : L < c) (hK : K < offset n z.val a.val)
    (hw : ∀ i ∈ support x, offset n a.val i.val ≤ L ∨ offset n z.val i.val ≤ K) :
    ∃ e ≤ K, c ∣ offset n a.val z.val + e := by
  obtain ⟨i,hi,hne,h0⟩ := partner hc hd h a ha
  rcases hw i hi with h1|h1
  · rw [Nat.mod_eq_of_lt (h1.trans_lt hL)] at h0
    exact ((positive hne.symm).ne' h0).elim
  rw [directed (h1.trans_lt hK)] at h0
  exact ⟨_,h1,Nat.dvd_of_mod_eq_zero h0⟩

theorem aligned (hc : 0 < c) (hd : c ∣ n) (h : factor F c ∣ word x)
    (ha : a ∈ support x) (hz : z ∈ support x) (hne : a ≠ z) (hLK : L+K < c)
    (hL : L < offset n a.val z.val) (hK : K < offset n z.val a.val)
    (hw : ∀ i ∈ support x, offset n a.val i.val ≤ L ∨ offset n z.val i.val ≤ K) :
    c ∣ offset n a.val z.val := by
  obtain ⟨e,he,he'⟩ := between hc hd h ha (by omega : L < c) hK hw
  obtain ⟨d,hd',hd''⟩ := between hc hd h hz (by omega : K < c) hL (fun i hi => (hw i hi).symm)
  have h1 := dvd_add he' hd''
  have := complementary hne
  rw [show offset n a.val z.val + e + (offset n z.val a.val + d) = n + (e+d) by omega] at h1
  have h2 := (Nat.dvd_add_right hd).mp h1
  have h3 : e = 0 := by
    by_contra! h3
    have := Nat.le_of_dvd (show 0 < e+d by omega) h2
    omega
  simpa [h3] using he'

variable [Fintype F]

theorem nonzero (hp : FullPeriod F m α) (S : Finset (Fin n)) (ha : a ∈ S)
    (hx : x a ≠ 0) (h : ∀ i ∈ S, offset n a.val i.val < m) :
    ∑ i ∈ S, x i • α^offset n a.val i.val ≠ 0 := by
  let f (i : ↥S) : Fin m := ⟨offset n a.val i.val.val,h i.val i.property⟩
  have hf : Function.Injective f := by
    intro i j he
    have h' := congrArg Fin.val he
    dsimp only [f,offset] at h'
    apply Subtype.ext;apply Fin.ext
    split_ifs at h' <;> omega
  intro he
  rw [S.sum_subtype (p := (· ∈ S)) (by simp)] at he
  exact hx (Fintype.linearIndependent_iff.mp (hp.basis.comp f hf) (fun i => x i.val) he ⟨a,ha⟩)

theorem no_two (hp : FullPeriod F m α) (hc : 0 < c) (hm : c < m)
    (hcop : c.Coprime (Fintype.card F^m-1)) (hn : n = c*(Fintype.card F^m-1))
    (hz : aeval α (word x) = 0) (hd : factor F c ∣ word x)
    (hw : Two x c) : False := by
  obtain ⟨a,ha,z,hz',L,K,hne,hLK,hL,hK,hs⟩ := hw
  have hcn : c ∣ n := hn ▸ dvd_mul_right _ _
  have he := aligned hc hcn hd ha hz' hne hLK hL hK hs
  let A := (support x).filter (fun i => offset n a.val i.val ≤ L)
  let B := support x \ A
  have ha' : a ∈ A := mem_filter.mpr ⟨ha,by simp [offset]⟩
  have hA (i) (hi : i ∈ A) : offset n a.val i.val ≤ L := (mem_filter.mp hi).2
  have hB (i) (hi : i ∈ B) : offset n z.val i.val ≤ K := by
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    exact (hs i hi).resolve_left fun h => hni (mem_filter.mpr ⟨hi,h⟩)
  let U := ∑ i ∈ A, x i • α^offset n a.val i.val
  let V := ∑ i ∈ B, x i • α^offset n z.val i.val
  have hu : U ≠ 0 := nonzero hp A ha' (mem_support.mp ha) (fun i hi => (hA i hi).trans_lt (by omega))
  have hs' : A ⊆ support x := filter_subset _ _
  have h1 : U + V = 0 := by
    have h0 := transfer hc hcn hd a α
    rw [← sum_sdiff hs',add_comm] at h0
    apply Eq.trans _ h0
    apply congrArg₂ (·+·)
    · exact sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt ((hA i hi).trans_lt (by omega : L < c))]
    exact sum_congr rfl fun i hi => by
      rw [directed ((hB i hi).trans_lt hK),Nat.add_mod,Nat.mod_eq_zero_of_dvd he,zero_add,
        Nat.mod_mod,Nat.mod_eq_of_lt ((hB i hi).trans_lt (by omega : K < c))]
  have hn' : α^n = 1 := by
    rw [hn,mul_comm,← hp.order,pow_mul,pow_orderOf_eq_one,one_pow]
  have h2 : U + α^offset n a.val z.val * V = 0 := by
    have h0 := rotate a hn' hz
    rw [← sum_sdiff hs',add_comm] at h0
    apply Eq.trans _ h0
    apply congrArg (U+·)
    unfold V;rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [directed ((hB i hi).trans_lt hK),pow_add,mul_smul_comm]
  have hv : V ≠ 0 := by intro e;apply hu; simpa [e] using h1
  have h3 : α^offset n a.val z.val = 1 := by
    apply mul_right_cancel₀ hv
    rw [one_mul,eq_neg_of_add_eq_zero_right h2,← eq_neg_of_add_eq_zero_right h1]
  have h4 := orderOf_dvd_of_pow_eq_one h3
  rw [hp.order] at h4
  have h5 := hcop.mul_dvd_of_dvd_of_dvd he h4
  rw [← hn] at h5
  have := Nat.le_of_dvd (positive hne) h5
  have := complementary hne
  have := positive hne.symm
  omega

end Fire

end TwoBurst

section FireCode

variable {k r t b m l : ℕ} {A Y : Type}

namespace Fire
open Polynomial

variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {α : E} {n c : ℕ} {x : Fin n → F} {g : F[X]}

open Singer

variable [Fintype F]

theorem primitive (hn : α ≠ 0) (ho : orderOf α = Fintype.card F^m-1)
    (hd : (minpoly F α).natDegree = m) : FullPeriod F m α :=
  ⟨hn,ho,by rw [← hd];exact linearIndependent_pow α,hd⟩

theorem fire_distance (hp : FullPeriod F m α) (hb : 1 ≤ b) (ht : b ≤ t) (hb' : 2*t < 3*b)
    (hc : c = 2*t-2*b+1) (hm : 2*t-b+1 ≤ m) (hn : n = c*(Fintype.card F^m-1))
    (hn' : 2*t < n) (hcop : c.Coprime (Fintype.card F^m-1)) (u v : Fin n → F)
    (hu : generator F c α ∣ word u) (hv : generator F c α ∣ word v) (hne : u ≠ v) :
    2*t+1 ≤ dist b u v := by
  let x := u-v
  have h0 : generator F c α ∣ word x := by unfold x;rw [word_sub];exact dvd_sub hu hv
  have h1 := (dvd_mul_left (minpoly F α) (factor F c)).trans h0
  have h2 := (dvd_mul_right (factor F c) (minpoly F α)).trans h0
  have h3 : aeval α (word x) = 0 := by
    obtain ⟨g,hg⟩ := h1
    rw [hg,map_mul,minpoly.aeval,zero_mul]
  by_contra! h
  have hd : dist b 0 x ≤ 2*t := by unfold x;rw [dist_sub];omega
  rcases cluster_cases hb hn' hb' hm (sub_ne_zero.mpr hne) hd with ⟨a,ha⟩|h4
  · have hp' : α^n = 1 := by
      rw [hn,mul_comm,← hp.order,pow_mul,pow_orderOf_eq_one,one_pow]
    apply hne
    apply sub_eq_zero.mp
    let f (i : ↥(support x)) : Fin m := ⟨offset n a.val i.val.val,ha _ i.property⟩
    have hf : Function.Injective f := by
      intro i j e
      have h' := congrArg Fin.val e
      dsimp only [f,offset] at h'
      apply Subtype.ext;apply Fin.ext
      split_ifs at h' <;> omega
    have hsy : syndrome (fun i : Fin n => α^i.val) x = 0 := by rwa [word_eval] at h3
    exact no_short hp f hf (α^a.val) (pow_ne_zero _ hp.nz)
      (fun i => ⟨1,one_ne_zero,by rw [one_smul]; exact (move hp').symm⟩) hsy
  rw [← hc] at h4
  exact no_two hp (by omega) (by omega) hcop hn h3 h2 h4

theorem fire_room {q : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (ht : b ≤ t)
    (hc : c = 2*t-2*b+1) (hm : 2*t-b+1 ≤ m) (hex : q ≠ 2 ∨ m ≠ 2) :
    b+(m+c) ≤ c*(q^m-1) := by
  have h1 : b+m ≤ q^m-2 := by
    by_cases he : m = 2
    · subst m
      have hq' : 9 ≤ q^2 := by nlinarith [show 3 ≤ q by omega]
      omega
    have h2 : 2*m+1 ≤ 2^m := by
      have h3 : 3 ≤ m := by omega
      clear hm hex he
      induction m,h3 using Nat.le_induction with
      | base => decide
      | succ m _ ih => rw [pow_succ];omega
    have h3 := Nat.pow_le_pow_left hq m
    omega
  have h2 : 0 < c := by omega
  have h3 : q^m-2 ≤ c*(q^m-2) := Nat.le_mul_of_pos_left _ h2
  rw [show q^m-1 = q^m-2+1 by omega,Nat.mul_succ]
  omega

theorem generated [Fintype E] (hp : FullPeriod F m α)
    (hb : 1 ≤ b) (ht : b ≤ t) (hb' : 2*t < 3*b)
    (hc : c = 2*t-2*b+1) (hm : 2*t-b+1 ≤ m) (hex : Fintype.card F ≠ 2 ∨ m ≠ 2)
    (hcop : c.Coprime (Fintype.card F^m-1)) (hk : k = c*(Fintype.card F^m-1)-(m+c)) :
    b ≤ k ∧ (generator F c α).natDegree = m+c ∧
      generator F c α ∣ factor F (k+(m+c)) ∧
      (∃ p : (Fin k → F) → Fin (m+c) → F, ∀ u, generator F c α ∣ word (cat u (p u))) ∧
      (∀ u v : Fin (k+(m+c)) → F, generator F c α ∣ word u → generator F c α ∣ word v →
         u ≠ v → 2*t+1 ≤ dist b u v) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hr := fire_room hq hb ht hc hm hex
  have hn : k+(m+c) = c*(Fintype.card F^m-1) := by omega
  obtain ⟨h1,h2,h3⟩ := generator_spec hp (by omega : 0 < c) (by omega) hp.degree
  rw [← hn] at h3
  exact ⟨by omega,h2,h3,systematic h1 h2 (by omega) h3,
    fire_distance hp hb ht hb' hc hm hn (by omega) hcop⟩

theorem fire_upper (hb : 1 ≤ b) (ht : b ≤ t) (hb' : 2*t < 3*b)
    (hc : c = 2*t-2*b+1) (hm : 2*t-b+1 ≤ m) (hex : Fintype.card F ≠ 2 ∨ m ≠ 2)
    (hcop : c.Coprime (Fintype.card F^m-1)) (hk : k = c*(Fintype.card F^m-1)-(m+c))
    (l : ℕ) : R F k b t l ≤ m+c := by
  obtain ⟨E,i1,i2,i3,_,α,hα⟩ := extension_data F (show 0 < m by omega)
  obtain ⟨_,_,_,⟨p,hp⟩,hd⟩ := generated hα hb ht hb' hc hm hex hcop hk
  refine R_le fun _ f _ => red_le (p := p) (fun u v h => hd _ _ (hp u) (hp v) ?_)
  intro e
  have huv := congrArg (prefixVec k (m+c)) e
  rw [prefix_cat,prefix_cat] at huv
  exact h (congrArg f huv)

theorem fire_drop (ht : 4 ≤ t) (hm : t+2 ≤ m) (hcop : Nat.Coprime 3 (Fintype.card F^m-1))
    (hl : 1+(Fintype.card F-1)*Fintype.card F^2*(fireLength (Fintype.card F) m-2) ≤ l) :
    R F (fireLength (Fintype.card F) m) (t-1) t l < R F (fireLength (Fintype.card F) m) (t-2) t l :=
  (fire_upper (by omega : 1 ≤ t-1) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by omega)) hcop rfl l).trans_lt (fire_drop_lower ht hm hl)

theorem coprime_three {q : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (h : 3 ∣ q ∨ (q%3 = 2 ∧ Odd m)) : Nat.Coprime 3 (q^m-1) := by
  rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
  intro he
  have h1 := Nat.mod_eq_zero_of_dvd he
  have h2 : 0 < q^m := by positivity
  rcases h with h|⟨h,⟨r,hr⟩⟩
  · have := Nat.mod_eq_zero_of_dvd (dvd_pow h hm.ne')
    omega
  have h3 : q^m % 3 = 2 := by
    rw [hr,pow_succ,pow_mul]
    have h4 : (q^2)^r % 3 = 1 := by
      rw [Nat.pow_mod,show q^2 % 3 = 1 by rw [Nat.pow_mod,h],one_pow]; rfl
    rw [Nat.mul_mod,h4,h]
  omega

theorem unbounded_parameters {q : ℕ} (hq : 2 ≤ q) (h : q%3 ≠ 1) (N : ℕ) :
    ∃ m ≥ N, Nat.Coprime 3 (q^m-1) := by
  refine ⟨2*N+1,by omega,coprime_three hq (by omega) ?_⟩
  by_cases h' : q%3 = 0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h')
  exact Or.inr ⟨by omega,⟨N,rfl⟩⟩

end Fire

end FireCode

end FireCode

section CodeSize

variable {k r t b m l : ℕ} {A Y : Type}

namespace Fire
open Polynomial

variable {F : Type} [Field F] [Fintype F] {g : F[X]}

/-- The first k coordinates are an information set on the entire polynomial code. -/
theorem systematic_size (hg : g.Monic) (hd : g.natDegree = r)
    (hn : 0 < k+r) (hdiv : g ∣ Polynomial.X^(k+r)-1) :
    Function.Bijective (fun x : {x : Fin (k+r) → F // g ∣ word x} => prefixVec k r x.val) ∧
      Fintype.card {x : Fin (k+r) → F // g ∣ word x} = Fintype.card F ^ k := by
  suffices h : Function.Bijective
      (fun x : {x : Fin (k+r) → F // g ∣ word x} => prefixVec k r x.val) from
    ⟨h,by rw [Fintype.card_congr (Equiv.ofBijective _ h),Fintype.card_fun,Fintype.card_fin]⟩
  constructor
  · intro x y he
    have hc : IsCoprime (Polynomial.X : F[X]) g := by
      apply IsCoprime.of_isCoprime_of_dvd_right _ hdiv
      refine ⟨Polynomial.X^(k+r-1),-1,?_⟩
      rw [← pow_succ,Nat.sub_add_cancel hn];ring
    let z := x.val - y.val
    have h1 : g ∣ word z := by
      unfold z;rw [word_sub];exact dvd_sub x.property y.property
    have h2 : Polynomial.X^k ∣ word z := by
      apply X_pow_dvd_iff.mpr
      intro j hj
      have hz := word_coeff z ⟨j,by omega⟩
      exact hz.trans (sub_eq_zero.mpr (congrFun he ⟨j,hj⟩))
    have h3 := (hc.pow_left (m := k)).mul_dvd h2 h1
    have hz : z = 0 := by
      by_contra hh
      have h4 := natDegree_le_of_dvd h3 (mt word_zero hh)
      rw [natDegree_X_pow_mul k hg.ne_zero,hd] at h4
      have := word_deg hh;omega
    exact Subtype.ext (sub_eq_zero.mp hz)
  intro u
  obtain ⟨p,hp⟩ := systematic hg hd hn hdiv
  exact ⟨⟨cat u (p u),hp u⟩,prefix_cat _ _⟩

end Fire

end CodeSize

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
