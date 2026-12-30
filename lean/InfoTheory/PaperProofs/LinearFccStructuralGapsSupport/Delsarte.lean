module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.LogBounds

/-! Exact binary Krawtchouk sums. The squared character sums also give the
row-wise vanishing needed in the equality cases. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset

variable {n j w : ℕ} {K : Type} [Field K] [DecidableEq K] [Fintype K]

def comb (n k : ℕ) := n.descFactorial k / k.factorial

def kraw (n j w : ℕ) : ℤ := ∑ a ∈ range (j+1),
  (-1:ℤ)^a * comb w a * comb (n-w) (j-a)

theorem inter_slice (D : Finset (Fin n)) (a j : ℕ) (ha : a ≤ j) :
    ((univ.powersetCard j).filter fun S => (S ∩ D).card = a).card =
      D.card.choose a * (n-D.card).choose (j-a) := by
  have h : D.card.choose a * (n-D.card).choose (j-a) =
      (D.powersetCard a ×ˢ Dᶜ.powersetCard (j-a)).card := by
    rw [card_product,card_powersetCard,card_powersetCard,card_compl,Fintype.card_fin]
  rw [h]
  symm
  apply card_bij' (fun p _ => p.1 ∪ p.2) (fun S _ => (S ∩ D,S \ D))
  · rintro ⟨A,B⟩ h
    obtain ⟨hA,hB⟩ := mem_product.mp h
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hA
    obtain ⟨h₃,h₄⟩ := mem_powersetCard.mp hB
    have hd : Disjoint A B := disjoint_left.mpr fun i hi hj => (mem_compl.mp (h₃ hj)) (h₁ hi)
    have he : (A ∪ B) ∩ D = A := by
      ext i
      have ha := @h₁ i
      have hb : i ∈ B → i ∉ D := fun hi => mem_compl.mp (h₃ hi)
      simp only [mem_inter,mem_union]
      tauto
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_union_of_disjoint hd,h₂,h₄];omega⟩,he.symm ▸ h₂⟩
  · intro S h
    obtain ⟨hs,he⟩ := mem_filter.mp h
    have hc := (mem_powersetCard.mp hs).2
    have hh := card_inter_add_card_sdiff S D
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,he⟩,
      mem_powersetCard.mpr ⟨fun _ h => mem_compl.mpr (mem_sdiff.mp h).2,by change (S \ D).card = j-a;omega⟩⟩
  · rintro ⟨A,B⟩ h
    have hA := (mem_powersetCard.mp (mem_product.mp h).1).1
    have hB := (mem_powersetCard.mp (mem_product.mp h).2).1
    apply Prod.ext <;> ext i <;>
      have ha : i ∈ A → i ∈ D := fun h => hA h
    all_goals
      have hb : i ∈ B → i ∉ D := fun hi => mem_compl.mp (hB hi)
      simp only [mem_inter,mem_sdiff,mem_union]
      tauto
  · intro S _
    ext i;simp

theorem kraw_sum (D : Finset (Fin n)) (j : ℕ) :
    kraw n j D.card =
      ∑ S ∈ univ.powersetCard j, (-1:ℤ)^(S ∩ D).card := by
  have hh (S : Finset (Fin n)) (h : S ∈ univ.powersetCard j) :
      (S ∩ D).card ∈ range (j+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans
      (mem_powersetCard.mp h).2.le))
  rw [←sum_fiberwise_of_maps_to (g := fun S => (S ∩ D).card) hh]
  apply sum_congr rfl
  intro a ha
  have he : ∑ S ∈ (univ.powersetCard j).filter (fun S => (S ∩ D).card = a),
      (-1:ℤ)^(S ∩ D).card =
      ∑ _ ∈ (univ.powersetCard j).filter (fun S => (S ∩ D).card = a), (-1:ℤ)^a :=
    sum_congr rfl fun S h => by rw [(mem_filter.mp h).2]
  rw [he,sum_const,inter_slice D a j (Nat.le_of_lt_succ (mem_range.mp ha)),nsmul_eq_mul]
  simp only [comb,←Nat.choose_eq_descFactorial_div_factorial,Nat.cast_mul]
  ring

def character (S : Finset (Fin n)) (x : V K n) : ℤ :=
  ∏ i ∈ S, if x i = 0 then (1 : ℤ) else -1

theorem character_product (hq : Fintype.card K = 2) (S : Finset (Fin n)) (x y : V K n) :
    character S x * character S y =
      (-1:ℤ)^(S ∩ (univ.filter fun i => x i ≠ y i)).card := by
  have he : S ∩ (univ.filter fun i => x i ≠ y i) = S.filter (fun i => x i ≠ y i) := by
    ext;simp
  rw [he,←prod_const,prod_filter,character,character,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rcases binary_values hq (x i) with hx|hx <;>
    rcases binary_values hq (y i) with hy|hy <;> simp [hx,hy]

theorem kraw_character (hq : Fintype.card K = 2) (x y : V K n) (j : ℕ) :
    kraw n j (hammingDist x y) =
      ∑ S ∈ univ.powersetCard j, character S x * character S y := by
  simp_rw [character_product hq]
  exact kraw_sum _ _

def energy (C : Finset (V K n)) (j : ℕ) : ℤ :=
  ∑ x ∈ C, ∑ y ∈ C, kraw n j (hammingDist x y)

theorem energy_eq (hq : Fintype.card K = 2) (C : Finset (V K n)) (j : ℕ) :
    energy C j = ∑ S ∈ univ.powersetCard j, (∑ x ∈ C, character S x)^2 := by
  unfold energy
  simp_rw [kraw_character hq]
  conv_lhs => arg 2;ext x;rw [sum_comm]
  rw [sum_comm]
  simp [sq,sum_mul_sum]

theorem energy_nonneg (hq : Fintype.card K = 2) (C : Finset (V K n)) (j : ℕ) :
    0 ≤ energy C j := by
  rw [energy_eq hq]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem vanishing_row (hq : Fintype.card K = 2) (C : Finset (V K n))
    (he : energy C j = 0) (z : V K n) :
    ∑ x ∈ C, kraw n j (hammingDist z x) = 0 := by
  rw [energy_eq hq] at he
  simp_rw [kraw_character hq]
  rw [sum_comm]
  apply sum_eq_zero
  intro S hs
  have h := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp he _ hs
  rw [← mul_sum,sq_eq_zero_iff.mp h,mul_zero]

abbrev PolynomialPair := List (ℕ × ℕ × ℕ)

def evalPair (row : Bool) (f : ℕ → ℤ) : PolynomialPair → ℤ
  | [] => 0
  | (j,u,v)::cs => ((if row then v else u : ℕ) : ℤ) * f j + evalPair row f cs

def pairValue (row : Bool) (n w : ℕ) (cs : PolynomialPair) :=
  evalPair row (fun j => kraw n j w) cs

def PositivePair (cs : PolynomialPair) := ∀ c ∈ cs, 0 < c.2.1

omit [Field K] [Fintype K] in
theorem pair_sum (C : Finset (V K n)) (cs : PolynomialPair) (row : Bool) :
    ∑ x ∈ C, ∑ y ∈ C, pairValue row n (hammingDist x y) cs =
      evalPair row (energy C) cs := by
  induction cs with
  | nil => simp [pairValue,evalPair]
  | cons head cs ih =>
    obtain ⟨j,u,v⟩ := head
    simp only [pairValue,evalPair,sum_add_distrib,← mul_sum,energy] at ih ⊢
    rw [ih]

theorem pair_nonnegative (hq : Fintype.card K = 2) (C : Finset (V K n))
    (cs : PolynomialPair) : 0 ≤ evalPair false (energy C) cs := by
  induction cs with
  | nil => exact le_rfl
  | cons head cs ih =>
    obtain ⟨j,u,v⟩ := head
    exact add_nonneg (mul_nonneg (by simp) (energy_nonneg hq C j)) ih

theorem pair_vanish (hq : Fintype.card K = 2) (C : Finset (V K n))
    (cs : PolynomialPair) (hc : PositivePair cs) (h : evalPair false (energy C) cs = 0)
    (x : V K n) : ∑ y ∈ C, pairValue true n (hammingDist x y) cs = 0 := by
  induction cs with
  | nil => simp [pairValue,evalPair]
  | cons head cs ih =>
    obtain ⟨j,u,v⟩ := head
    have hp : 0 < (u : ℤ) := by exact_mod_cast (show 0 < u from hc _ (List.mem_cons_self ..))
    have hh := pair_nonnegative hq C cs
    have h₁ := energy_nonneg hq C j
    simp only [evalPair,Bool.false_eq_true,ite_false] at h
    have he : energy C j = 0 := by nlinarith
    rw [he,mul_zero,zero_add] at h
    have hh' := ih (fun _ hm => hc _ (List.mem_cons_of_mem _ hm)) h
    simp only [pairValue,evalPair,ite_true,sum_add_distrib,← mul_sum] at hh' ⊢
    rw [vanishing_row hq C he,hh',mul_zero,zero_add]

end InfoTheory.PaperProofs.LinearFccStructuralGaps
