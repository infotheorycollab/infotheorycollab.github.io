module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Families
public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.OneError

/-! Full block maps. We retain all columns in each block (including zero)
since this changes the length by at most a fixed factor for fixed q. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K : Type} [Field K] [DecidableEq K] {k l b m t : ℕ}

theorem axis_sum_weight (s : Finset (Fin m)) (f : Fin m → Fin k) :
    hammingNorm (∑ i ∈ s, (axis (f i) : V K k)) ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,card_insert_of_notMem ha]
    apply (wt_triangle _ _).trans
    have hw : hammingNorm (axis (f a) : V K k) = 1 := by
      simpa using axis_weight (f a) (1:K) one_ne_zero
    omega

variable [Fintype K]

theorem block_map (K : Type) [Field K] [DecidableEq K] [Fintype K] (hl : l ≤ m*b) :
    ∃ F : V K (m*Fintype.card K^b) →ₗ[K] V K l, syndromeBall F m = Set.univ := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin l) (β := Fin m × Fin b) (by simpa using hl)
  let a := (Fintype.equivFinOfCardEq (show Fintype.card (Fin m × V K b) =
    m*Fintype.card K^b by simp [V])).symm
  let z : Fin (m*Fintype.card K^b) → V K l :=
    fun i j => if (a i).1 = (e j).1 then (a i).2 (e j).2 else 0
  refine ⟨fromCols z,Set.eq_univ_iff_forall.mpr fun y => ?_⟩
  let u := Function.extend e y (fun _ => 0)
  let f (i : Fin m) := a.symm (i, fun j => u (i,j))
  refine ⟨∑ i, axis (f i),?_,by simpa using axis_sum_weight (K := K) univ f⟩
  rw [map_sum]
  funext j
  simp [fromCols_axis,z,f,u,e.injective.extend_apply]

theorem full_coset_lower {F : V K k →ₗ[K] V K l}
    (h : syndromeBall F (2*t) = Set.univ) :
    Function.Surjective F ∧ l ≤ red F t .coset := by
  have hf : Function.Surjective F := by
    intro y
    obtain ⟨x,hx,_⟩ := Set.eq_univ_iff_forall.mp h y
    exact ⟨x,hx⟩
  obtain ⟨p,hp⟩ := attained F t .coset
  exact ⟨hf,length_injective (full_injective hf hp h)⟩

theorem rate_offset {q u : ℕ} (hq : 1 < q) (hu : 0 < u) (a m : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ x : ℕ, m*q^(u*(x+1)) + (a*(x+M)+1) ≤ q^(u*(x+M)) := by
  let N := m*q^u + 3*a + 1
  have hN : 0 < N := Nat.succ_pos _
  have he (y : ℕ) : y+1 ≤ q^(u*y) :=
    le_trans (Nat.lt_pow_self hq) (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ hu))
  refine ⟨N*2, by omega, fun x => ?_⟩
  have h : m*q^u + a*(1+N*2)+1 ≤ q^(u*(N*2)) := by
    rw [← mul_assoc,pow_mul,sq]
    apply le_trans _ (Nat.mul_le_mul (he N) (he N))
    have hh : 2*a ≤ N := by unfold N; omega
    nlinarith [Nat.mul_le_mul_right N hh, show m*q^u ≤ N from by unfold N;omega]
  rw [mul_add,mul_one,pow_add,mul_add u x,pow_add]
  apply le_trans _ (Nat.mul_le_mul_left _ h)
  have h1 : x+N*2 ≤ q^(u*x)*(1+N*2) := by
    have hx := he x
    nlinarith [Nat.mul_le_mul_right (N*2) hx]
  nlinarith [Nat.mul_le_mul_left a h1,he x]

def CosetSlope (K : Type) [Field K] [DecidableEq K] (t a b : ℕ) : Prop :=
  ∃ C : ℕ, ∀ l : ℕ, ∃ k : ℕ, l < k ∧ ∃ F : V K k →ₗ[K] V K l,
    Function.Surjective F ∧ a*l ≤ b*(gaps F t).1 + C

theorem family_slope {a u : ℕ} (hu : 0 < u) (ht : 0 < t)
    (h : Family K (2*t+1) u a) : CosetSlope K t (2*t*u-a) (2*t*u) := by
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  obtain ⟨M,hM,hM'⟩ := rate_offset hq hu a (2*t)
  let B := 2*t*u
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B*(a*M+1),fun l => ?_⟩
  let x := l/B
  let b := u*(x+1)
  let k := 2*t*q^b
  have hl : l < 2*t*b := by
    rw [show 2*t*b = B*(x+1) by unfold b B;ring,mul_add,mul_one]
    have := Nat.div_add_mod l B
    have := Nat.mod_lt l hB
    unfold x
    omega
  have hk : l < k := hl.trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_self hq) (by omega))
  obtain ⟨F,hF⟩ := block_map K hl.le
  obtain ⟨hf,hr⟩ := full_coset_lower hF
  refine ⟨k,hk,F,hf,?_⟩
  have hlen := h (x+M) (Nat.add_pos_right x hM) k (hM' x)
  have hb := linear_class_bound (t := t) F
  have hr' : red F t .linear ≤ a*(x+M)+1 := Nat.le_of_add_le_add_left (hb.trans hlen)
  have hsys := (le_min_iff.mp (basic_order F t).1).1
  have hg : l ≤ (gaps F t).1 + (a*(x+M)+1) := by simp only [gaps]; omega
  change (B-a)*l ≤ B*(gaps F t).1 + _
  by_cases ha : a ≤ B
  · rw [Nat.sub_mul]
    have hx : B*x ≤ l := Nat.mul_div_le _ _
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith [Nat.mul_le_mul_left B hg,Nat.mul_le_mul_left a hx]
  rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]
  exact Nat.zero_le _

theorem bch_slope (K : Type) [Field K] [Fintype K] [DecidableEq K] (ht : 0 < t) :
    CosetSlope K t (1+(2*t-1)/Fintype.card K) (2*t) := by
  have h := bch_family K (2*t-1)
  rw [show 2*t-1+2 = 2*t+1 by omega] at h
  have hs := family_slope (by decide) ht h
  rw [mul_one,show 2*t - (2*t-1 - (2*t-1)/Fintype.card K) = 1+(2*t-1)/Fintype.card K by
    have hd := Nat.div_le_self (2*t-1) (Fintype.card K)
    apply Nat.sub_eq_of_eq_add
    rw [add_assoc,Nat.add_sub_of_le hd]; omega] at hs
  exact hs

theorem cubic_slope (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    CosetSlope K 2 5 12 :=
  family_slope (t := 2) (u := 3) (a := 7) (by decide) (by decide) (cubic_family K)

theorem projected_slope (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    CosetSlope K 3 7 30 :=
  family_slope (t := 3) (u := 5) (a := 23) (by decide) (by decide) (projected_family K)

omit [Fintype K] in
theorem slope_cancel {a b c : ℕ} (hc : 0 < c) (h : CosetSlope K t (a*c) (b*c)) :
    CosetSlope K t a b := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C, fun l => ?_⟩
  obtain ⟨k,hk,F,hf,hh⟩ := hC l
  refine ⟨k,hk,F,hf,Nat.le_of_mul_le_mul_right ?_ hc⟩
  nlinarith [Nat.le_mul_of_pos_right C hc]

theorem jbn_slope (K : Type) [Field K] [Fintype K] [DecidableEq K] (hB : FieldBezout)
    (ht : 2 ≤ t) (hc : 2*t-2 < ringChar K) : CosetSlope K t (4*t-3) (2*t*(2*t-1)) := by
  have h := jbn_family K hB hc
  rw [show 2*t-2+3 = 2*t+1 by omega,show 2*t-2+1 = 2*t-1 by omega] at h
  have hs := family_slope (Nat.mul_pos (by omega) (step_pos _)) (t := t) (by omega) h
  rw [←mul_assoc,←Nat.sub_mul,show 2*t*(2*t-1) - ((2*t-2)*(2*t-1)+1) = 4*t-3 by
    apply Nat.sub_eq_of_eq_add
    have he : 2*t = 2*t-2+2 := by omega
    conv => lhs; lhs; rw [he]
    rw [add_mul]; omega] at hs
  exact slope_cancel (step_pos _) hs

end InfoTheory.PaperProofs.LinearFccStructuralGaps
