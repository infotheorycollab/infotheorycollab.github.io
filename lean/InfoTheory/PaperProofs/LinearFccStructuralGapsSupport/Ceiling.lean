module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Projection
public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Blocks

/-! Uniform asymptotic ceiling for linear coset parity. A nonzero multiplier
in an extension field suffices in place of a random linear automorphism. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {k l r R t : ℕ}
variable {F : V K k →ₗ[K] V K l}

theorem multiplier (hR : 0 < R) (G : V K l →ₗ[K] V K R)
    (hG : ∀ y ∈ syndromeBall F (2*t), y ≠ 0 → G y ≠ 0)
    (h : (outcomes F (2*t-1)).card * volume (Fintype.card K) R (2*t-1) < Fintype.card K^R) :
    Feasible F t R .cosetLinear := by
  classical
  apply with_extension K hR
  intro L _ _ _ hL
  let e := LinearEquiv.ofFinrankEq (R := K) (V K R) L (by simp [V,hL])
  let A := outcomes F (2*t-1)
  let B := ball (0 : V K R) (2*t-1)
  let S := (A ×ˢ B).image fun p => e p.2 / e (G p.1)
  have hs : S.card < Fintype.card L := by
    apply card_image_le.trans_lt
    rw [card_product,show B.card = volume (Fintype.card K) R (2*t-1) from card_ball _ _,
      Module.card_eq_pow_finrank (K := K) (V := L),hL]
    exact h
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card (hs.trans_eq (card_univ (α := L)).symm)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha (mem_image.mpr ⟨(0,0),mem_product.mpr ⟨mem_outcomes.mpr (ball_zero _ _),
      ball_iff.mpr (by simp)⟩,by simp⟩)
  let p := (e.symm.toLinearMap.comp (a • e.toLinearMap)).comp G
  have he (y) : e (p y) = a * e (G y) := by simp [p]
  refine ⟨p,linear_valid_iff.mpr fun x hx => ?_⟩
  change 2*t+1 ≤ hammingNorm x + hammingNorm (p (F x))
  by_cases hw : hammingNorm x ≤ 2*t
  · have hn : e (G (F x)) ≠ 0 := fun he => hG _ ⟨x,rfl,hw⟩ hx (e.injective (he.trans (map_zero e).symm))
    have hp : p (F x) ≠ 0 := fun hh => mul_ne_zero ha0 hn ((he _).symm.trans
      ((congrArg e hh).trans (map_zero e)))
    have := hammingNorm_pos_iff.mpr hp
    have hx' := hammingNorm_pos_iff.mpr (show x ≠ 0 from fun h => hx (by rw [h,map_zero]))
    by_contra! hh
    exact ha (mem_image.mpr ⟨(F x,p (F x)),mem_product.mpr
      ⟨mem_outcomes.mpr ⟨x,rfl,by omega⟩,ball_iff.mpr (by rw [hammingDist_zero_left];change hammingNorm (p (F x)) ≤ _;omega)⟩,
      (div_eq_iff hn).mpr (he _)⟩)
  omega

theorem volume_upper {q d : ℕ} (hq : 0 < q) (hR : 0 < R) :
    volume q R d ≤ (d+1)*(R*q)^d := by
  unfold volume
  calc
    _ ≤ ∑ _ ∈ range (d+1), (R*q)^d := by
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      apply le_trans (Nat.mul_le_mul (Nat.choose_le_pow R i)
        (Nat.pow_le_pow_left (Nat.sub_le q 1) i))
      rw [←mul_pow]
      exact Nat.pow_le_pow_right (by positivity) (by omega)
    _ = _ := by simp

theorem poly_offset (d a : ℕ) : ∃ N : ℕ, ∀ n ≥ N, a*n^d < 2^n := by
  let b := (d+1).factorial
  refine ⟨a*b*2^d + 2*d+1,fun n hn => ?_⟩
  have hb : 0 < b := Nat.factorial_pos _
  have hh : a*b*2^d < n-d := by omega
  have hn' : n ≤ 2*(n-d) := by omega
  apply Nat.lt_of_mul_lt_mul_left (a := b)
  calc
    _ ≤ b*(a*(2*(n-d))^d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hn' d))
    _ = a*b*2^d*(n-d)^d := by rw [mul_pow]; ring
    _ < (n-d)^(d+1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right hh (Nat.pow_pos (by omega))
    _ ≤ n.descFactorial (d+1) := by simpa using Nat.pow_sub_le_descFactorial n (d+1)
    _ ≤ _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]
                exact Nat.mul_le_mul_left b (Nat.choose_le_two_pow _ _)


theorem enough_room {n q : ℕ} (ht : 0 < t) (hn : 2 ≤ n) (hl : 16*t*n ≤ l)
    (hR : R = r + slack q l) : l+n ≤ R ∨ 2*r+n ≤ R+r/t := by
  have hs : l ≤ 2*slack q l+4 := by unfold slack;split <;> omega
  have h1 : n ≤ t*n := Nat.le_mul_of_pos_left n ht
  have h2 : 2*t ≤ t*n := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hn
  rw [mul_assoc] at hl
  by_cases h : l+n ≤ R
  · exact Or.inl h
  right
  by_cases hh : 2*r+n ≤ R
  · exact hh.trans (Nat.le_add_right _ _)
  have hv : (2*n+4)*t ≤ r := by
    rw [add_mul,mul_assoc,mul_comm n]
    omega
  have := (Nat.le_div_iff_mul_le ht).mpr hv
  omega

theorem volume_eventual {q : ℕ} (hq : 1 < q) (t : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ R : ℕ, 0 < R → R ≤ 16*t*(n+1)*(2*t+2) →
      volume q R (2*t-1) < q^n := by
  let d := 2*t-1
  let C := 16*t*2*(2*t+2)*q
  obtain ⟨N,hN⟩ := poly_offset d ((d+1)*C^d)
  refine ⟨N+2,by omega,fun n hn R hR hr => ?_⟩
  have hh : R*q ≤ C*n := by
    calc
      _ ≤ (16*t*(2*n)*(2*t+2))*q :=
        Nat.mul_le_mul_right _ (hr.trans (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (by omega))))
      _ = _ := by unfold C; ring
  apply lt_of_le_of_lt (volume_upper (d := d) (by omega : 0 < q) hR)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh d))
  rw [mul_pow,←mul_assoc]
  exact (hN n (by omega)).trans_le (Nat.pow_le_pow_left hq _)

theorem inner_small {n : ℕ} (ht : 0 < t) (hn : 2 ≤ n) (hl : 16*t*n ≤ l)
    (hR : R = r + slack (Fintype.card K) l)
    (hb : (outcomes F t).card ≤ Fintype.card K^r) :
    (outcomes F (2*t-1)).card * Fintype.card K^n ≤ Fintype.card K^R := by
  rcases enough_room ht hn hl hR with h|h
  · have hh : (outcomes F (2*t-1)).card ≤ Fintype.card K^l := by
      simpa [V] using card_le_univ (outcomes F (2*t-1))
    apply (Nat.mul_le_mul_right _ hh).trans
    rw [←pow_add];exact Nat.pow_le_pow_right Fintype.card_pos h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card K^(r/t) from Nat.pow_pos Fintype.card_pos)
  rw [mul_right_comm]
  apply (Nat.mul_le_mul_right _ (inner_growth ht hb)).trans
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right Fintype.card_pos h

theorem higher_ceiling (K : Type) [Field K] [DecidableEq K] [Fintype K] (ht : 0 < t) :
    ∃ L : ℕ, ∀ l ≥ L, ∀ k, ∀ F : V K k →ₗ[K] V K l, Function.Surjective F →
      Feasible F t (red F t .unrestricted + slack (Fintype.card K) l) .cosetLinear ∧
      (gaps F t).1 ≤ slack (Fintype.card K) l := by
  obtain ⟨N,hN,hv⟩ := volume_eventual (q := Fintype.card K) Fintype.one_lt_card t
  refine ⟨N*(16*t),fun l hl k F hf => ?_⟩
  let n := l/(16*t)
  have hn : N ≤ n := (Nat.le_div_iff_mul_le (by omega)).mpr hl
  let r := red F t .unrestricted
  let R := r + slack (Fintype.card K) l
  have hr : 2*t ≤ r := redundancy_lower ht ((show 0 < N*(16*t) by positivity).trans_le hl) hf
  have hR : 0 < R := by unfold R;omega
  have hl' : l ≤ 16*t*(n+1) := by
    have := Nat.div_add_mod l (16*t)
    have := Nat.mod_lt l (by omega : 0 < 16*t)
    unfold n
    rw [mul_add,mul_one]
    omega
  have hle : R ≤ 16*t*(n+1)*(2*t+2) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hl')
    have h : r ≤ l*(2*t+1) := red_le (feasible_some F t .unrestricted)
    have hs : slack (Fintype.card K) l ≤ l := by unfold slack;split <;> omega
    unfold R
    rw [show l*(2*t+2) = l*(2*t+1)+l by ring]
    omega
  obtain ⟨G,hG⟩ := projection ht ((show 0 < N*(16*t) by positivity).trans_le hl) hf (R := R) rfl
  obtain ⟨p,hp⟩ := attained F t .unrestricted
  have hb := inner_small ht (hN.trans hn) (Nat.mul_div_le l (16*t)) (R := R) rfl
    (unrestricted_count hp)
  have hpos := card_pos.mpr (show (outcomes F (2*t-1)).Nonempty from
    ⟨0,mem_outcomes.mpr (ball_zero _ _)⟩)
  have h := multiplier hR G hG ((Nat.mul_lt_mul_of_pos_left (hv n hn R hR hle) hpos).trans_le hb)
  refine ⟨h,?_⟩
  exact Nat.sub_le_iff_le_add.mpr (by
    rw [add_comm]
    exact ((max_le_iff.mp (basic_order F t).2.2).2).trans (red_le h))

theorem unbounded_coset (K : Type) [Field K] [DecidableEq K] [Fintype K] (ht : 0 < t)
    (B : ℕ) : ∃ L, ∀ l ≥ L, ∃ k > l, ∃ F : V K k →ₗ[K] V K l, Function.Surjective F ∧
      B < (gaps F t).1 := by
  obtain ⟨C,hC⟩ := bch_slope K ht
  refine ⟨2*t*B+C+1, fun l hl => ?_⟩
  obtain ⟨k,hk,F,hf,h⟩ := hC l
  refine ⟨k,hk,F,hf,?_⟩
  rw [add_mul,one_mul] at h
  by_contra! hh
  have := Nat.mul_le_mul_left (2*t) hh
  omega

theorem sharp_half (K : Type) [Field K] [DecidableEq K] [Fintype K] (ht : 0 < t)
    (hq : Fintype.card K = 2 ∨ (Fintype.card K = 3 ∧ t = 2)) :
    CosetSlope K t 1 2 ∧ ∃ L, ∀ l ≥ L, ∀ k, ∀ F : V K k →ₗ[K] V K l,
      Function.Surjective F → 2*(gaps F t).1 ≤ l := by
  constructor
  · have h := bch_slope K ht
    have he : 1 + (2*t-1)/Fintype.card K = 1*t := by
      rcases hq with hq | ⟨hq,rfl⟩ <;> rw [hq]; omega
    rw [he] at h
    exact slope_cancel ht h
  obtain ⟨L,hL⟩ := higher_ceiling K ht
  refine ⟨L, fun l hl k F hf => ?_⟩
  have h := (hL l hl k F hf).2
  unfold slack at h
  split at h <;> omega

end InfoTheory.PaperProofs.LinearFccStructuralGaps
