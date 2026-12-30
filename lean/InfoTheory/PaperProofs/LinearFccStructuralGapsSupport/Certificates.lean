module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Delsarte

/-! Bounded rational LP certificates for even binary codes. All coefficients
are scaled to integers. A second functional recovers the number of words
of weight six when the first inequality holds with equality. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {n d k t m M : ℕ}

theorem even_weight (hq : Fintype.card K = 2) (x : V K n) (hs : ∑ i, x i = 0) :
    hammingNorm x % 2 = 0 := by
  by_contra! h
  let S := univ.filter fun i => x i ≠ 0
  have he : ∑ i, x i = ∑ _ ∈ S, (1:K) := by
    rw [←sum_filter_ne_zero]
    exact sum_congr rfl fun i hi => (binary_values hq _).resolve_left (mem_filter.mp hi).2
  change S.card % 2 ≠ 0 at h
  have hh : S.card = 2*(S.card/2)+1 := by omega
  rw [he,sum_const,hh,add_smul,one_smul,mul_comm 2,mul_smul,two_smul,binary_add hq,
    smul_zero,zero_add] at hs
  exact one_ne_zero hs

theorem extend_even (hq : Fintype.card K = 2) (x y : V K n) :
    hammingDist (extendBit K n x) (extendBit K n y) % 2 = 0 := by
  rw [←wt_sub,←map_sub]
  apply even_weight hq
  rw [Fin.sum_univ_add]
  simp [extendBit,join,LinearMap.sum_apply,binary_add hq]

def EvenCode (C : Finset (V K n)) (d : ℕ) :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y ∧ hammingDist x y % 2 = 0

def BoundTable (n d : ℕ) (cs : PolynomialPair) (b : ℤ) :=
  ∀ w ∈ range (n+1), d ≤ w → w%2 = 0 → pairValue false n w cs ≤ -b

def RowTable (n : ℕ) (cs : PolynomialPair) (b a : ℤ) :=
  ∀ w ∈ range (n+1), 6 ≤ w → w%2 = 0 →
    pairValue true n w cs ≤ -b + (if w = 6 then a else 0)

variable {C : Finset (V K n)} {cs : PolynomialPair} {a b : ℤ}

omit [Field K] [Fintype K] in
theorem row_bound (hc : EvenCode C d) (hf : BoundTable n d cs b)
    (x : V K n) (hx : x ∈ C) :
    ∑ y ∈ C, pairValue false n (hammingDist x y) cs ≤
      pairValue false n 0 cs - ((C.card : ℤ)-1)*b := by
  classical
  rw [← sum_erase_add _ _ hx,hammingDist_self]
  have hh := sum_le_sum (s := C.erase x) (fun y hy => by
    have hd := hc x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
    exact hf _ (mem_range.mpr (Nat.lt_succ_of_le (by
      simpa using hammingDist_le_card_fintype (x := x) (y := y)))) hd.1 hd.2)
  have hpos := card_pos.mpr ⟨_,hx⟩
  rw [sum_const,card_erase_of_mem hx,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one] at hh
  linarith

theorem lp_bound (hq : Fintype.card K = 2) (hc : EvenCode C d) (hn : 0 < C.card)
    (hf : BoundTable n d cs b) :
    0 ≤ pairValue false n 0 cs - ((C.card : ℤ)-1)*b := by
  by_contra! h
  have hh := sum_le_sum (s := C) (row_bound hc hf)
  rw [sum_const,nsmul_eq_mul,pair_sum] at hh
  exact (not_lt.mpr ((pair_nonnegative hq C cs).trans hh))
    (mul_neg_of_pos_of_neg (by exact_mod_cast hn) h)

theorem equality_row (hq : Fintype.card K = 2) (hc : EvenCode C d) (hp : PositivePair cs)
    (hf : BoundTable n d cs b)
    (he : pairValue false n 0 cs = ((C.card : ℤ)-1)*b) (x : V K n) :
    ∑ y ∈ C, pairValue true n (hammingDist x y) cs = 0 := by
  have hh := sum_le_sum (s := C) (row_bound hc hf)
  rw [sum_const,nsmul_eq_mul,pair_sum,he,sub_self,mul_zero] at hh
  exact pair_vanish hq C cs hp (le_antisymm hh (pair_nonnegative hq C cs)) x

theorem six_count (hq : Fintype.card K = 2) (hc : EvenCode C 6) (hz : 0 ∈ C)
    (hp : PositivePair cs) (hf : BoundTable n 6 cs b)
    (he : pairValue false n 0 cs = ((C.card : ℤ)-1)*b)
    {c : ℤ} (hr : RowTable n cs c a) :
    ((C.card : ℤ)-1)*c - pairValue true n 0 cs ≤
      (((C.erase 0).filter fun y => hammingNorm y = 6).card : ℤ)*a := by
  have hs := equality_row hq hc hp hf he 0
  rw [←sum_erase_add _ _ hz,hammingDist_self] at hs
  simp only [hammingDist_zero_left] at hs
  have hh := sum_le_sum (s := C.erase 0) (fun y hy => by
    have hd := hc 0 hz y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
    rw [hammingDist_zero_left] at hd
    exact hr _ (mem_range.mpr (Nat.lt_succ_of_le (by
      simpa using hammingNorm_le_card_fintype (x := y)))) hd.1 hd.2)
  have hpos := card_pos.mpr ⟨_,hz⟩
  rw [sum_add_distrib,sum_const,card_erase_of_mem hz,nsmul_eq_mul,Nat.cast_sub (by omega),
    Nat.cast_one,←sum_filter,sum_const,nsmul_eq_mul] at hh
  linarith

def cert14 : PolynomialPair := [(1,6,10),(2,2,3),(3,1,1)]

def cert15 : PolynomialPair := [(1,5,8),(2,1,2),(3,1,1)]
def cert16 : PolynomialPair := [(1,315,595),(2,120,218),(3,62,86),(4,20,23),(7,1,1)]

omit [Fintype K] in
theorem classical_pad (h : classicalLength K k d ≤ n) :
    ∃ f : V K k → V K n, ∀ x y, x ≠ y → d ≤ hammingDist (f x) (f y) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨g,hg⟩ := classical_attained K k d
  refine ⟨fun x => Fin.addCases (motive := fun _ => K) (g x) (fun _ : Fin r => 0),?_⟩
  intro x y hxy
  apply (hg x y hxy).trans
  rw [dist_sum,dist_sum,Fin.sum_univ_add];simp

theorem lp_lower (hq : Fintype.card K = 2) (hf : BoundTable (n+1) (2*t+2) cs b)
    (h : pairValue false (n+1) 0 cs < ((2:ℤ)^k-1)*b) :
    n+1 ≤ classicalLength K k (2*t+1) := by
  by_contra! hn
  obtain ⟨f,hd⟩ := classical_pad (Nat.le_of_lt_succ hn)
  let g := extendBit K n ∘ f
  have hsep (x y) (hxy : x ≠ y) : 2*t+2 ≤ hammingDist (g x) (g y) :=
    bit_distance hq (hd _ _ hxy)
  have hi : Function.Injective g := by
    intro x y he
    by_contra hne
    have hh := hsep _ _ hne
    rw [he,hammingDist_self] at hh
    omega
  let C := univ.image g
  have hc : EvenCode C (2*t+2) := by
    intro x hx y hy hxy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact ⟨hsep _ _ (fun he => hxy (congrArg g he)),extend_even hq _ _⟩
  have he : C.card = 2^k := by simp [C,card_image_of_injective _ hi,V,hq]
  have hh := lp_bound hq hc (by rw [he];positivity) hf
  rw [he,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact h.not_ge (sub_nonneg.mp hh)

theorem plotkin_lower (hq : Fintype.card K = 2)
    (h : (n+1)*(2^k)^2 < 2*(2^k*(2^k-1)*(2*t+2))) :
    n+1 ≤ classicalLength K k (2*t+1) := by
  by_contra! hn
  obtain ⟨f,hd⟩ := classical_pad (Nat.le_of_lt_succ hn)
  have hh := plotkin (fun x => extendBit K n (f x))
    (fun x y hxy => bit_distance hq (hd x y hxy))
  rw [show Fintype.card (V K k) = 2^k by simp [V,hq],hq,show 2-1 = 1 from rfl,one_mul] at hh
  exact h.not_ge hh

theorem dist_seven_lp (hq : Fintype.card K = 2) :
    17 ≤ classicalLength K 6 7 ∧ 18 ≤ classicalLength K 7 7 ∧ 19 ≤ classicalLength K 8 7 := by
  refine ⟨lp_lower (n := 16) (k := 6) (t := 3) (b := 106)
    (cs := [(1,54,0),(2,17,0),(3,3,0)]) hq (by unfold BoundTable;decide) (by decide),?_,?_⟩
  · exact lp_lower (n := 17) (k := 7) (t := 3) (b := 66)
      (cs := [(1,40,0),(2,14,0),(3,3,0)]) hq (by unfold BoundTable;decide) (by decide)
  exact lp_lower (n := 18) (k := 8) (t := 3) (b := 37)
    (cs := [(1,29,0),(2,11,0),(3,3,0)]) hq (by unfold BoundTable;decide) (by decide)

theorem dist_five_lp (hq : Fintype.card K = 2) :
    22 ≤ classicalLength K 13 5 ∧ 23 ≤ classicalLength K 14 5 := by
  constructor
  · exact lp_lower (n := 21) (k := 13) (t := 2) (b := 1120)
      (cs := [(1,752,0),(2,480,0),(3,290,0),(4,160,0),(5,80,0),(6,32,0),(7,10,0),(11,1,0)])
      hq (by unfold BoundTable;decide) (by decide)
  exact lp_lower (n := 22) (k := 14) (t := 2) (b := 490)
    (cs := [(1,336,0),(2,216,0),(3,135,0),(4,75,0),(5,40,0),(6,16,0),(7,6,0),(11,1,0)])
    hq (by unfold BoundTable;decide) (by decide)

end InfoTheory.PaperProofs.LinearFccStructuralGaps
