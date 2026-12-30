module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Nr
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! The norm-one binary Zetterberg family and matching unrestricted lower bound. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L] {m : ℕ}

omit [Fintype L] in
theorem zetterberg_triple (he : Even m) (hh : ∀ x : L, x + x = 0)
    {x y z : L} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h₁ : x^(2^m+1) = 1) (h₂ : y^(2^m+1) = 1)
    (hs : x+y+z = 0) (hi : x⁻¹+y⁻¹+z⁻¹ = 0) : x = y := by
  have hs' : x+y = z := add_right_cancel (hs.trans (hh z).symm)
  have hi' : x⁻¹+y⁻¹ = z⁻¹ := add_right_cancel (hi.trans (hh _).symm)
  field_simp at hi'
  rw [← hs'] at hi'
  have hc : (x/y)^3 = 1 := by
    field_simp
    linear_combination (x-y)*hi'
  have hd : (x/y)^(2^m+1) = 1 := by rw [div_pow,h₁,h₂,div_one]
  have hc' := orderOf_dvd_of_pow_eq_one hc
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hc' with h|h
  · exact (div_eq_one_iff_eq hy).mp (orderOf_eq_one_iff.mp h)
  have hn := orderOf_dvd_of_pow_eq_one hd
  rw [h] at hn
  obtain ⟨j,rfl⟩ := he
  have hmod : 2^(j+j) ≡ 1 [MOD 3] := by
    rw [← two_mul,pow_mul]
    simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow j
  rw [Nat.dvd_iff_mod_eq_zero] at hn
  unfold Nat.ModEq at hmod
  omega

omit [Fintype L] in
theorem zetterberg_four (hh : ∀ x : L, x+x = 0)
    {x y z w : L} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (hxy : x ≠ y) (hs : x+y+z+w = 0) (hi : x⁻¹+y⁻¹+z⁻¹+w⁻¹ = 0) :
    x = z ∨ x = w := by
  rw [add_assoc (x+y)] at hs
  rw [add_assoc (x⁻¹+y⁻¹)] at hi
  have hs' : x+y = z+w := add_right_cancel (hs.trans (hh _).symm)
  have hi' : x⁻¹+y⁻¹ = z⁻¹+w⁻¹ := add_right_cancel (hi.trans (hh _).symm)
  have hne : x+y ≠ 0 := fun h => hxy (add_right_cancel (h.trans (hh y).symm))
  field_simp at hi'
  have hp : z*w = x*y := by
    apply mul_left_cancel₀ hne
    linear_combination hi' - x*y*hs'
  have h : (x-z)*(x-w) = 0 := by linear_combination x*hs'+hp
  simpa [sub_eq_zero] using h

theorem zetterberg_code [DecidableEq K] [Algebra K L]
    (hq : Fintype.card K = 2) (he : Even m) (hL : finrank K L = 2*m)
    {z : Fin (2^m+1) → L} (hz : ∀ i, z i ≠ 0) (hin : Function.Injective z)
    (hp : ∀ i, z i ^ (2^m+1) = 1) : CodeParams K z (2^m+1) (2*m) 5 := by
  apply check_bound (Fintype.card_fin _) hL.le
  intro c h hc
  let S := univ.filter fun i => c i ≠ 0
  have hs : ∑ i ∈ S, z i = 0 := by
    rw [← h]
    change _ = ∑ i, c i • z i
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    rcases binary_values hq (c i) with hi|hi <;> simp [hi]
  have hi : ∑ i ∈ S, (z i)⁻¹ = 0 := by
    have ha (j : ℕ) : ∑ i ∈ S, z i ^ (2^j) = 0 := by
      induction j with
      | zero => simpa using hs
      | succ j ih =>
        have hw := congrArg (FiniteField.frobeniusAlgHom K L) ih
        rw [map_sum,map_zero] at hw
        simpa [FiniteField.coe_frobeniusAlgHom,hq,pow_succ,pow_mul] using hw
    have hb (i) : z i ^ (2^m) = (z i)⁻¹ := by
      apply mul_right_cancel₀ (hz i)
      rw [← pow_succ,hp,inv_mul_cancel₀ (hz i)]
    simpa only [hb] using ha m
  have hh (x : L) : x+x = 0 := by
    have hw := congrArg (algebraMap K L) (binary_add hq 1)
    rw [map_add,map_one,map_zero] at hw
    simpa only [mul_add,mul_one,mul_zero] using congrArg (x * ·) hw
  have hn : 0 < S.card := by
    apply card_pos.mpr
    by_contra hne
    exact hc (funext fun i => by
      by_contra hh'
      exact hne ⟨i,mem_filter.mpr ⟨mem_univ _,hh'⟩⟩)
  change 5 ≤ S.card
  by_contra! hlt
  have hw : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
  rcases hw with h1|h2|h3|h4
  · obtain ⟨i,heq⟩ := card_eq_one.mp h1
    exact hz i (by simpa [heq] using hs)
  · obtain ⟨i,j,hij,heq⟩ := card_eq_two.mp h2
    simp [heq,hij] at hs
    exact hij (hin (add_right_cancel (hs.trans (hh _).symm)))
  · obtain ⟨i,j,k,hij,hik,hjk,heq⟩ := card_eq_three.mp h3
    simp [heq,hij,hik,hjk,← add_assoc] at hs hi
    exact hij (hin (zetterberg_triple he hh (hz i) (hz j) (hz k) (hp i) (hp j) hs hi))
  obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,heq⟩ := card_eq_four.mp h4
  simp [heq,hij,hik,hil,hjk,hjl,hkl,← add_assoc] at hs hi
  exact (zetterberg_four hh (hz i) (hz j) (hz k) (hz l) (hin.ne hij) hs hi).elim
    (hin.ne hik) (hin.ne hil)

theorem zetterberg_size (hm : 4 ≤ m) : 8+2*m ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m _ ih => rw [pow_succ]; omega

theorem zetterberg_upper [DecidableEq K] (hq : Fintype.card K = 2)
    (he : Even m) (hm : 4 ≤ m) :
    LinearAt K (2^m+1) (2^m+1-2*m) 5 := by
  apply with_extension K (n := 2*m) (by omega)
  intro L _ _ _ hL
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Lˣ)
  rw [Nat.card_units,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := K),hq,hL,
    two_mul,pow_add] at hx
  have hs := zetterberg_size hm
  have hd : (2^m+1) ∣ orderOf x := by
    rw [hx]
    refine ⟨2^m-1,?_⟩
    rw [Nat.mul_sub,mul_one,add_mul,one_mul];omega
  let y := x^(orderOf x/(2^m+1))
  have hy : orderOf y = 2^m+1 := orderOf_pow_orderOf_div (orderOf_pos x).ne' hd
  let z (i : Fin (2^m+1)) := (↑(y^i.val) : L)
  have hi : Function.Injective z := by
    intro i j h
    exact Fin.ext (pow_injOn_Iio_orderOf (x := y) (by rw [Set.mem_Iio,hy];exact i.isLt)
      (by rw [Set.mem_Iio,hy];exact j.isLt) (Units.ext h))
  have hp (i) : z i ^ (2^m+1) = 1 := by
    unfold z
    rw [← Units.val_pow_eq_pow_val,← pow_mul,mul_comm,pow_mul,(show y^(2^m+1) = 1 by rw [← hy,pow_orderOf_eq_one]),one_pow,Units.val_one]
  have hc := zetterberg_code hq he hL (z := z) (fun i => Units.ne_zero _) hi hp
  exact linear_pad ((code_length hc (by omega)).trans (by omega))

theorem zetterberg_optimal [DecidableEq K] (hq : Fintype.card K = 2)
    (he : Even m) (hm : 4 ≤ m) :
    EndpointOptimal K (2^m+1-2*m) 2 (2*m) := by
  have hs := zetterberg_size hm
  apply endpoint_optimal
  · by_contra! hh
    obtain ⟨f,hf⟩ := classical_pad
      (show classicalLength K (2^m+1-2*m) (2*2+1) ≤ 2^m by omega)
    have h := hamming_count (t := 2) f hf
    rw [hq] at h
    have hv : 2^(2*m) < volume 2 (2^m) 2 * 2 := by
      rw [two_mul,pow_add]
      simp [volume,sum_range_succ,Nat.choose_two_right]
      have hmul : (2:ℕ)^m*(2^m-1) = 2^m*2^m-2^m := by rw [Nat.mul_sub,mul_one]
      omega
    have h' := Nat.mul_lt_mul_of_pos_left hv (show 0 < 2^(2^m+1-2*m) by positivity)
    rw [← pow_add, Nat.sub_add_cancel (by omega),pow_succ,← mul_assoc] at h'
    exact (not_lt_of_ge (Nat.mul_le_mul_right 2 h)) h'
  · rw [Nat.sub_add_cancel (by omega)]
    exact zetterberg_upper hq he hm

end InfoTheory.PaperProofs.LinearFccStructuralGaps
