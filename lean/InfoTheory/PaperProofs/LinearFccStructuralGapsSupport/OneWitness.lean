module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Lift
public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Binary

/-! Hyperplane complements and the two-block constructions. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {k l n d m : ℕ}

def MaximumOne (K : Type) [Field K] [DecidableEq K] (l b : ℕ) :=
  Attains K l b ∧ ∀ k, ∀ F : V K k →ₗ[K] V K l, Function.Surjective F → (gaps F 1).1 ≤ b

theorem maximum_of_slack (hl : 0 < l) (hex : Fintype.card K = 2 → l ≠ 3)
    (h : Attains K l (slack (Fintype.card K) l)) :
    MaximumOne K l (slack (Fintype.card K) l) :=
  ⟨h,fun _ _ hf => one_ceiling hl hf hex⟩

theorem tiny_dimensions (K : Type) [Field K] [DecidableEq K] [Fintype K]
    (hl : 0 < l) (hl' : l ≤ 2) : MaximumOne K l 0 := by
  have he : slack (Fintype.card K) l = 0 := by unfold slack;split <;> omega
  rw [← he]
  apply maximum_of_slack hl (by omega)
  let F : V K (l+1) →ₗ[K] V K l := LinearMap.pi fun i => LinearMap.proj i.castSucc
  have hf : Function.Surjective F := by
    intro y
    exact ⟨Fin.snoc y 0,by funext i;simp [F]⟩
  exact ⟨_,by omega,F,hf,le_antisymm (one_ceiling hl hf (by omega)) (by omega)⟩

theorem hyperplane_arith {q : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) :
    (q-1)*q^d+1+(d+1)*(q-1) ≤ q^(d+1) := by
  have h : 1+(d+1)*(q-1) ≤ q^d := by
    induction d, hd using Nat.le_induction with
    | base =>
      rw [Nat.mul_sub]
      nlinarith [Nat.sub_add_cancel (show 3*1 ≤ 3*q by omega)]
    | succ d hd ih =>
      have hp : 0 < q^d := by positivity
      rw [pow_succ]
      have he : (d+1+1)*(q-1) = (d+1)*(q-1)+(q-1) := by rw [add_mul (d+1),one_mul]
      rw [he]
      nlinarith
  rw [pow_succ',Nat.sub_mul,one_mul]
  have := Nat.le_mul_of_pos_left (q^d) (by omega : 0 < q)
  omega

theorem hyperplane_one (K : Type) [Field K] [DecidableEq K] [Fintype K]
    (hd : 2 ≤ d)
    (hu : ∀ k, ∀ F : V K k →ₗ[K] V K (d+1), Function.Surjective F → (gaps F 1).1 ≤ 1) :
    MaximumOne K (d+1) 1 := by
  let W := K × V K d
  let S : Finset W := insert 0 ((univ.erase (0:K)) ×ˢ univ)
  have h₁ (a : K) (ha : a ≠ 0) (x : V K d) : (a,x) ∈ S := by simp [S,ha]
  have h₂ : ClosedDirections K S := by
    refine ⟨mem_insert_self _ _,fun c x hx => ?_⟩
    rcases mem_insert.mp hx with rfl|hx
    · simp [S]
    by_cases hc : c = 0
    · simp [S,hc]
    exact h₁ _ (mul_ne_zero hc (mem_erase.mp (mem_product.mp hx).1).1) _
  have hc : Covers S := by
    rintro ⟨a,x⟩
    by_cases ha : a = 0
    · exact ⟨_,h₁ 1 one_ne_zero x,_,h₁ (-1) (neg_ne_zero.mpr one_ne_zero) 0,Prod.ext ((add_neg_cancel (1:K)).trans ha.symm) (add_zero x)⟩
    exact ⟨_,h₁ a ha x,_,h₂.1,add_zero _⟩
  let e := LinearEquiv.ofFinrankEq (R := K) W (V K (d+1)) (by simp [W,V,finrank_prod,add_comm])
  obtain ⟨k,hk,F,hF⟩ := realize_directions S h₂ e
  have hf := (full_coset_lower (F := F) (t := 1) (two_full hc e
    (fun _ hx => mem_outcomes.mp (hF.symm ▸ mem_image_of_mem e hx)))).1
  have hr : red F 1 .unrestricted ≤ d+1 := by
    apply unrestricted_upper (by omega) hf
    rw [hF]
    apply le_trans _ (hyperplane_arith (q := Fintype.card K) Fintype.one_lt_card hd)
    apply Nat.add_le_add_right
    apply card_image_le.trans
    apply (card_insert_le _ _).trans
    rw [card_product,card_erase_of_mem (mem_univ _),card_univ,card_univ]
    simp [V]
  let H := LinearMap.ker ((LinearMap.fst K K (V K d)).comp e.symm.toLinearMap)
  have hh : H ≠ ⊤ := by
    intro he
    have h : e (1,0) ∈ H := by rw [he];trivial
    simp [H] at h
  have hcos := (hyperplane_bound hf (t := 1) le_rfl H hh (by
    intro v hv
    obtain ⟨⟨a,x⟩,rfl⟩ := e.surjective v
    have ha : a ≠ 0 := by simpa [H] using hv
    exact mem_outcomes.mp (hF.symm ▸ mem_image_of_mem e (h₁ a ha x)))).2
  exact ⟨⟨_,hk,F,hf,le_antisymm (hu _ F hf) (by simp only [gaps];omega)⟩,hu⟩

theorem binary_odd (hq : Fintype.card K = 2) (hm : 2 ≤ m) :
    MaximumOne K (2*m+1) (m-1) := by
  have h := blocks_cover K m (m+1)
  rw [show m+(m+1) = 2*m+1 by omega] at h
  have he : slack (Fintype.card K) (2*m+1) = 2*m+1-(m+2) := by
    unfold slack;rw [hq];simp;omega
  have hh := cover_attains (by omega) h (r := m+2) (by
    rw [hq,pow_succ,pow_succ _ (m+1),pow_succ]
    have := Nat.lt_pow_self (n := m) (show 1 < 2 by decide)
    omega) (by omega) he
  rw [show m-1 = slack (Fintype.card K) (2*m+1) by omega]
  exact maximum_of_slack (by omega) (by omega) (he.symm ▸ hh)

theorem nonbinary_even (hq : 3 ≤ Fintype.card K) (hm : 2 ≤ m) :
    MaximumOne K (2*m) (m-1) := by
  let q := Fintype.card K
  have hq' : 3 ≤ q := hq
  have hp : 2*(m+1) ≤ q^m := by
    induction m, hm using Nat.le_induction with
    | base => nlinarith
    | succ m hm ih => rw [pow_succ];nlinarith
  have hb : q^m+q^m-1+(m+1)*(q-1) ≤ q^(m+1) := by
    rw [pow_succ]
    have h := Nat.mul_le_mul_right (m+1) (show q-1 ≤ 2*(q-2) by omega)
    have hh := Nat.mul_le_mul_left (q-2) hp
    have h₁ := Nat.sub_add_cancel (by omega : 2 ≤ q)
    nlinarith [congrArg (fun a => q^m*a) h₁,Nat.sub_le (q^m+q^m) 1]
  have hs := blocks_cover K m m
  rw [←two_mul] at hs
  have he : slack (Fintype.card K) (2*m) = 2*m-(m+1) := by
    unfold slack;split <;> omega
  have hh := cover_attains (by omega) hs hb (by omega) he
  rw [show m-1 = slack (Fintype.card K) (2*m) by omega]
  exact maximum_of_slack (by omega) (by omega) (he.symm ▸ hh)

theorem five_sat (hq : Fintype.card K = 2) :
    ∃ z : Fin 5 → V K 4, Saturating K z := by
  let z : Fin 5 → V K 4 := Fin.snoc axis 1
  refine ⟨z,fun x => ?_⟩
  have he (i : Fin 4) : z i.castSucc = axis i := by simp [z]
  have ht : z (Fin.last 4) = 1 := by simp only [z,Fin.snoc_last]
  have one (v : V K 4) (hv : hammingNorm v ≤ 1) : ∃ i, ∃ a : K, a • z i = v := by
    rcases hv.eq_or_lt with h|h
    · obtain ⟨i,a,_,rfl⟩ := one_axis h
      exact ⟨_,a,by rw [he i]⟩
    exact ⟨0,0,by rw [zero_smul];exact (hammingNorm_eq_zero.mp (by omega)).symm⟩
  by_cases hw : hammingNorm x ≤ 1
  · obtain ⟨i,a,ha⟩ := one x hw
    exact ⟨i,i,a,0,by simp [ha]⟩
  by_cases hw2 : hammingNorm x = 2
  · obtain ⟨i,j,_,_,_,h⟩ := two_axis hw2
    exact ⟨i.castSucc,j.castSucc,x i,x j,by rw [he,he,h.symm]⟩
  have h : hammingNorm x + hammingNorm (x-1) = 4 := by
    rw [← hammingDist_zero_right,← hammingDist_zero_right (x := x-1),dist_sum,dist_sum,←sum_add_distrib]
    have hp (i : Fin 4) : (if x i ≠ (0 : V K 4) i then 1 else 0) +
         (if (x-1) i ≠ (0 : V K 4) i then 1 else 0) = (1:ℕ) := by
      rcases binary_values hq (x i) with h|h <;> simp [h]
    simp_rw [hp]
    simp
  obtain ⟨i,a,ha⟩ := one (x-1) (by omega)
  exact ⟨i,Fin.last 4,a,1,by rw [ha,ht,one_smul,sub_add_cancel]⟩

theorem binary_even (hq : Fintype.card K = 2) (hm : 5 ≤ m) :
    MaximumOne K (2*m) (m-1) := by
  have hp : m+3 ≤ 2^(m-2) := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [show m+1-2 = m-2+1 by omega,pow_succ];omega
  apply with_extension K (by omega : 0 < m-2)
  intro L _ _ _ hd
  have he : Fintype.card L = 2^(m-2) := by
    rw [Module.card_eq_pow_finrank (K := K) (V := L),hq,hd]
  obtain ⟨z,hz⟩ := five_sat hq
  have hs := graph_lift hz (show 5 ≤ Fintype.card L by omega)
    (show finrank K (V K 4) = 4 by simp [V]) hd
  rw [he,hq,show 4+2*(m-2) = 2*m by omega] at hs
  have he' : slack (Fintype.card K) (2*m) = 2*m-(m+1) := by
    unfold slack;split <;> omega
  have hh := cover_attains (by omega) hs (r := m+1) (by
    rw [hq,show m+1 = m-2+3 by omega,pow_add];omega) (by omega) he'
  rw [show m-1 = slack (Fintype.card K) (2*m) by omega]
  exact maximum_of_slack (by omega) (by omega) (he'.symm ▸ hh)

end InfoTheory.PaperProofs.LinearFccStructuralGaps
