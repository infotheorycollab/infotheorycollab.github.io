module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Jbn
public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Systematic
public import Mathlib.FieldTheory.Finite.Extension

/-! Extended BCH checks over an arbitrary finite field. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

def exponents (q n : ℕ) := (Icc 1 n).filter fun j => ¬q ∣ j

theorem exponent_card {n q : ℕ} (hq : 0 < q) :
    (exponents q n).card = n - n/q := by
  have he : ((Icc 1 n).filter fun j => q ∣ j) = (Icc 1 (n/q)).image (q * ·) := by
    ext j
    simp only [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨hj,hn⟩,i,rfl⟩
      refine ⟨i,⟨Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hj),?_⟩,rfl⟩
      exact (Nat.le_div_iff_mul_le hq).mpr (by rwa [mul_comm])
    · rintro ⟨i,⟨hi,h⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hq hi,by rw [mul_comm];exact (Nat.le_div_iff_mul_le hq).mp h⟩,
        dvd_mul_right _ _⟩
  have h := card_filter_add_card_filter_not (s := Icc 1 n) (fun j => q ∣ j)
  rw [he,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hq h)] at h
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at h
  unfold exponents
  omega

variable {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L] [Algebra K L]

theorem bch_moments {n : ℕ} (v : L → K)
    (hv : checks K (fun _ : L => (1:K)) v = 0)
    (hm : checks K (fun x => fun j : ↥(exponents (Fintype.card K) n) => x^j.val) v = 0)
    (j : ℕ) (hj : j ≤ n) : vanishes v (fun x => x^j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj0 : j = 0
    · have h' : ∑ i, v i = 0 := by simpa [checks] using hv
      simp [vanishes,hj0,←map_sum,h']
    by_cases hd : Fintype.card K ∣ j
    · obtain ⟨i,rfl⟩ := hd
      have hq : 1 < Fintype.card K := Fintype.one_lt_card
      have hi : i < Fintype.card K * i := by
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (by rintro rfl;simp at hj0)) hq
      let σ := FiniteField.frobeniusAlgHom K L
      have h := congrArg σ (ih i hi (hi.le.trans hj))
      unfold vanishes at *
      simp only [map_sum,map_mul,map_pow,AlgHom.commutes,map_zero] at h
      simpa [σ,FiniteField.coe_frobeniusAlgHom,pow_mul] using h
    let i : ↥(exponents (Fintype.card K) n) := ⟨j,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0,hj⟩,hd⟩⟩
    simpa [vanishes,checks,Finset.sum_apply,Algebra.smul_def,i] using congrFun hm i

theorem bch_code [DecidableEq K] (n : ℕ) :
    CodeParams K (fun x : L => ((1 : K), (fun j : ↥(exponents (Fintype.card K) n) => x^j.val)))
      (Fintype.card K ^ finrank K L) ((n - n/Fintype.card K)*finrank K L+1) (n+2) := by
  apply check_bound (Module.card_eq_pow_finrank (K := K))
  · simp [Module.finrank_prod,Module.finrank_pi_fintype,exponent_card Fintype.card_pos,add_comm]
  intro v hv hn
  simp only [checks_pair,Prod.mk.injEq,Prod.zero_eq_mk] at hv
  obtain ⟨x,hi,hx,hc⟩ := support_index v rfl
  refine powers_distance (c := fun i => algebraMap K L (v (x i))) ?_ hi ?_
  · exact fun he => (map_ne_zero (algebraMap K L)).mpr
      (hx ⟨0,hammingNorm_pos_iff.mpr hn⟩) (congrFun he _)
  exact fun j hj => hc _ (bch_moments v hv.1 hv.2 j hj)


theorem with_extension (K : Type) [Field K] [Fintype K] {n : ℕ} (hn : 0 < n) {P : Prop}
    (h : ∀ (Q : Type) [Field Q] [Fintype Q] [Algebra K Q], finrank K Q = n → P) : P := by
  let : NeZero n := ⟨hn.ne'⟩
  let : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  let := Fintype.ofFinite (FiniteField.Extension K (ringChar K) n)
  exact h (FiniteField.Extension K (ringChar K) n)
    (FiniteField.finrank_extension K (ringChar K) n)

theorem with_tower (K : Type) [Field K] [Fintype K] {s m : ℕ} (hs : 0 < s) (hm : 0 < m)
    {P : Prop} (h : ∀ (Q L : Type) [Field Q] [Field L] [Fintype Q] [Fintype L]
      [Algebra K Q] [Algebra Q L] [Algebra K L] [IsScalarTower K Q L],
      finrank K Q = s → finrank Q L = m → P) : P := by
  apply with_extension K hs
  intro Q _ _ _ hQ
  apply with_extension Q hm
  intro L _ _ _ hL
  let := Algebra.compHom L (algebraMap K Q)
  let : IsScalarTower K Q L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h Q L hQ hL

end InfoTheory.PaperProofs.LinearFccStructuralGaps
