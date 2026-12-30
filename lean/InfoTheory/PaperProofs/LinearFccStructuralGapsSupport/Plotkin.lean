module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Simplex
public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Binary
public import Mathlib.Algebra.Order.Chebyshev

/-! Plotkin averaging for the unrestricted rank-two and binary rank-three endpoints. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {ι : Type} [Fintype ι]
    {l k n t a d : ℕ}

omit [Field K] in
theorem column_cost (g : ι → K) :
    Fintype.card K*(∑ x, ∑ y, if g x ≠ g y then (1:ℕ) else 0) ≤
      (Fintype.card K-1)*Fintype.card ι^2 := by
  let c (b : K) := (univ.filter fun i => g i = b).card
  have ha : ∑ b, c b = Fintype.card ι :=
    (card_eq_sum_card_fiberwise (f := g) (s := univ) (t := univ)
      (fun _ _ => mem_univ _)).symm.trans card_univ
  have hh : ∑ x, c (g x) = ∑ b, c b ^ 2 := by
    rw [← sum_fiberwise_of_maps_to (g := g) (s := univ) (t := univ)
      (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro b _
    have h : ∑ i ∈ univ.filter (fun i => g i = b), c (g i) =
        ∑ _ ∈ univ.filter (fun i => g i = b), c b :=
      sum_congr rfl fun i hi => congrArg c (mem_filter.mp hi).2
    rw [h,sum_const,smul_eq_mul,sq]
  have hC := sq_sum_le_card_mul_sum_sq (s := univ) (f := c)
  rw [ha,card_univ,Nat.cast_id] at hC
  have he : (∑ x, ∑ y, if g x ≠ g y then (1:ℕ) else 0) + ∑ x, c (g x) =
      Fintype.card ι^2 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ : ι, Fintype.card ι := by
        apply sum_congr rfl
        intro x _
        rw [← card_filter,add_comm]
        simpa [c,eq_comm] using card_filter_add_card_filter_not (s := univ) (fun y => g y = g x)
      _ = _ := by simp [sq]
  rw [hh] at he
  rw [Nat.sub_mul,one_mul]
  apply Nat.le_sub_of_add_le
  exact (Nat.add_le_add_left hC _).trans (by rw [← mul_add,he])

omit [Field K] in
theorem plotkin (f : ι → V K n) (hd : ∀ x y, x ≠ y → d ≤ hammingDist (f x) (f y)) :
    Fintype.card K * (Fintype.card ι * (Fintype.card ι - 1) * d) ≤
      n * ((Fintype.card K - 1)*Fintype.card ι^2) := by
  classical
  have hl (x) : (Fintype.card ι-1)*d ≤ ∑ y, hammingDist (f x) (f y) := by
    have h := sum_le_sum (s := univ.erase x) (fun y hy => hd x y (mem_erase.mp hy).1.symm)
    rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ] at h
    exact h.trans (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
  have hh := sum_le_sum (s := univ) (fun x _ => hl x)
  rw [sum_const,card_univ,smul_eq_mul,←mul_assoc] at hh
  apply (Nat.mul_le_mul_left _ hh).trans
  simp_rw [dist_sum]
  conv_lhs =>
    rhs
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm,mul_sum]
  have hu := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
    column_cost (fun x => f x i))
  simpa using hu

omit [Fintype K] in
theorem classical_attained (K : Type) [Field K] [DecidableEq K] (l d : ℕ) :
    ∃ f : V K l → V K (classicalLength K l d),
      ∀ x y, x ≠ y → d ≤ hammingDist (f x) (f y) := by
  apply Nat.sInf_mem (s := {n | ∃ f : V K l → V K n, ∀ x y, x ≠ y → d ≤ hammingDist (f x) (f y)})
  exact ⟨_,copies K l d,fun _ _ h => copies_dist h _⟩

def extendBit (K : Type) [Field K] (n : ℕ) : V K n →ₗ[K] V K (n+1) :=
  join LinearMap.id (LinearMap.pi fun _ => ∑ i, LinearMap.proj i)

theorem bit_distance (hq : Fintype.card K = 2) {x y : V K n}
    (hd : 2*a+1 ≤ hammingDist x y) :
    2*a+2 ≤ hammingDist (extendBit K n x) (extendBit K n y) := by
  unfold extendBit
  rw [join_dist]
  simp only [LinearMap.id_apply]
  rcases hd.eq_or_lt with h|h
  · have hp : ∑ i, (x-y) i = 1 := by
      let S := univ.filter fun i => (x-y) i ≠ 0
      have hs : S.card = 2*a+1 := (wt_sub _ _).trans h.symm
      have he : ∑ i, (x-y) i = ∑ _ ∈ S, (1 : K) := by
        rw [← sum_filter_ne_zero]
        exact sum_congr rfl fun i hi => (binary_values hq _).resolve_left (mem_filter.mp hi).2
      rw [he,sum_const,hs,add_smul,one_smul,mul_comm 2,mul_smul,two_smul,binary_add hq,smul_zero,zero_add]
    have hn : (LinearMap.pi (fun _ : Fin 1 => ∑ i, LinearMap.proj i) : V K n →ₗ[K] V K 1) x ≠
        (LinearMap.pi (fun _ : Fin 1 => ∑ i, LinearMap.proj i) : V K n →ₗ[K] V K 1) y := by
      intro he
      have hh := congrFun he 0
      simp only [LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.proj_apply] at hh
      simp [sum_sub_distrib,hh] at hp
    have h' := hammingDist_pos.mpr hn
    change 2*a+1+1 ≤ _
    exact Nat.add_le_add hd h'
  omega


theorem plotkin_two (K : Type) [Field K] [DecidableEq K] [Fintype K] (a : ℕ) :
    a*projectiveSize (Fintype.card K) 2 + 2 ≤ classicalLength K 2 (a*Fintype.card K+1) := by
  let q := Fintype.card K
  let n := classicalLength K 2 (a*q+1)
  have hq : 1 < q := Fintype.one_lt_card
  obtain ⟨g,hg⟩ := classical_attained K 2 (a*q+1)
  have h := plotkin g hg
  rw [show Fintype.card (V K 2) = q^2 by simp [V,q]] at h
  change q*(q^2*(q^2-1)*(a*q+1)) ≤ n*((q-1)*(q^2)^2) at h
  have he : q^2-1 = (q-1)*(q+1) := by
    have he' : q-1+1 = q := by omega
    have hh : q^2 = (q-1)*(q+1)+1 := by nlinarith [congrArg (· ^ 2) he']
    omega
  rw [he] at h
  have h' : (q+1)*(a*q+1) ≤ n*q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q^3*(q-1) from Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
    convert h using 1 <;> ring
  have hp : projectiveSize q 2 = q+1 := by simp [projectiveSize,sum_range_succ,add_comm]
  change a*projectiveSize q 2+2 ≤ n
  rw [hp]
  by_contra! hn
  nlinarith [Nat.mul_le_mul_right q (show n ≤ a*(q+1)+1 by omega)]

theorem plotkin_three (hq : Fintype.card K = 2) (a : ℕ) :
    a*7+3 ≤ classicalLength K 3 (4*a+1) := by
  obtain ⟨g,hg⟩ := classical_attained K 3 (4*a+1)
  have hh := plotkin (fun x => extendBit K _ (g x))
    (d := 2*(2*a)+2) (fun x y h => bit_distance hq (by rw [←mul_assoc];exact hg x y h))
  rw [show Fintype.card (V K 3) = 8 by simp [V,hq],hq] at hh
  omega

theorem plotkin_collapse {F : V K k →ₗ[K] V K (l+1)} (hf : Function.Surjective F)
    (hd : 2*t = a*Fintype.card K^l)
    (hc : a*projectiveSize (Fintype.card K) (l+1)+(l+1) ≤ classicalLength K (l+1) (2*t+1)) :
    let b := a*projectiveSize (Fintype.card K) (l+1)
    red F t .unrestricted = b ∧ red F t .coset = b ∧ red F t .free = b ∧
      red F t .linear = b ∧ red F t .cosetLinear = b ∧ gaps F t = (0,0) := by
  have h₁ := hc.trans (unrestricted_class_lower hf)
  have h₂ := griesmer_collapse hf hd
  have h₃ := (le_min_iff.mp (basic_order F t).1).2
  have h₄ := (max_le_iff.mp (basic_order F t).2.2).2
  simp only [gaps,Prod.mk.injEq] at *
  omega

def CompleteCollapse (F : V K k →ₗ[K] V K l) (t b : ℕ) :=
  red F t .unrestricted = b ∧ red F t .coset = b ∧ red F t .free = b ∧
    red F t .linear = b ∧ red F t .cosetLinear = b ∧ gaps F t = (0,0)

theorem collapse_two {F : V K k →ₗ[K] V K 2} (hf : Function.Surjective F)
    (hd : Fintype.card K ∣ 2*t) :
    CompleteCollapse F t (2*t/Fintype.card K*projectiveSize (Fintype.card K) 2) := by
  have he := (Nat.div_mul_cancel hd).symm
  apply plotkin_collapse (l := 1) hf (by simpa using he)
  conv_rhs => rw [he]
  exact plotkin_two K _

theorem collapse_three {F : V K k →ₗ[K] V K 3} (hf : Function.Surjective F)
    (hq : Fintype.card K = 2) (hd : 2 ∣ t) : CompleteCollapse F t (t/2*7) := by
  obtain ⟨a,rfl⟩ := hd
  have hp : projectiveSize (Fintype.card K) 3 = 7 := by rw [hq];decide
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2),←hp]
  apply plotkin_collapse (l := 2) hf (by rw [hq];omega)
  rw [hp,←mul_assoc]
  exact plotkin_three hq _

end InfoTheory.PaperProofs.LinearFccStructuralGaps
