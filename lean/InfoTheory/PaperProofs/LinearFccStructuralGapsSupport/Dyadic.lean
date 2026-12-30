module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.SmallOne

/-! Short additive complements to intervals in the prime field. The signed
doublings of any nonzero step reach the middle half of the circle. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {p : ℕ} [Fact p.Prime]

theorem dyadic_step {a p : ℕ} (ha : 0 < a) (h : 2*a ≤ p) :
    ∃ i : Fin (Nat.log 2 p), p ≤ 4*(2^i.val*a) ∧ 2*(2^i.val*a) ≤ p := by
  have hL : 1 ≤ Nat.log 2 p := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have ht : p ≤ 4*(2^(Nat.log 2 p-1)*a) := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    rw [show (Nat.log 2 p).succ = Nat.log 2 p-1+2 by omega,pow_add] at hh
    have := Nat.le_mul_of_pos_right (2^(Nat.log 2 p-1)) ha
    omega
  have h₀ : ∃ k : ℕ, p ≤ 4*(2^k*a) := ⟨_,ht⟩
  let i := Nat.find h₀
  have hi : i < Nat.log 2 p := by
    have hle : i ≤ Nat.log 2 p-1 := Nat.find_min' h₀ ht
    omega
  refine ⟨⟨i,hi⟩,Nat.find_spec h₀,?_⟩
  change 2*(2^i*a) ≤ p
  by_cases he : i = 0
  · simpa [he]
  have hh := Nat.find_min h₀ (show i-1 < i by omega)
  rw [show i = i-1+1 by omega,pow_succ]
  nlinarith

def signedStep (p : ℕ) (i : Fin (Nat.log 2 p)) (s : Bool) : ZMod p :=
  if s then -((2 : ZMod p)^i.val) else (2 : ZMod p)^i.val

theorem dyadic_hit (x : ZMod p) (hx : x ≠ 0) :
    ∃ i : Fin (Nat.log 2 p), ∃ s : Bool, ∃ d : ℕ, p ≤ 4*d ∧ 2*d ≤ p ∧
      (d : ZMod p) = signedStep p i s * x := by
  have hp := x.val_lt
  have hn : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx (by
    rw [← ZMod.natCast_zmod_val x,h,Nat.cast_zero]))
  by_cases h : 2*x.val ≤ p
  · obtain ⟨i,hi,hi'⟩ := dyadic_step hn h
    exact ⟨i,false,_,hi,hi',by simp [signedStep]⟩
  obtain ⟨i,hi,hi'⟩ := dyadic_step (show 0 < p-x.val by omega) (show 2*(p-x.val) ≤ p by omega)
  exact ⟨i,true,_,hi,hi',by simp [signedStep,Nat.cast_sub hp.le]⟩

theorem dyadic_interval (z x : ZMod p) (hx : x ≠ 0) :
    z.val < (p+1)/2 ∨ ∃ i : Fin (Nat.log 2 p), ∃ s,
      (z - signedStep p i s*x).val < (p+1)/2 := by
  by_cases hz : z.val < (p+1)/2
  · exact Or.inl hz
  right
  obtain ⟨i,s,d,h₁,h₂,hd⟩ := dyadic_hit x hx
  have hp := z.val_lt
  by_cases h : z.val < (p+1)/2+d
  · refine ⟨i,s,?_⟩
    rw [← hd,← ZMod.natCast_zmod_val z,← Nat.cast_sub (by omega),
      ZMod.val_natCast_of_lt (by omega)]
    omega
  refine ⟨i,!s,?_⟩
  have he : signedStep p i (!s)*x = -(d : ZMod p) := by
    rw [hd];cases s <;> simp [signedStep]
  rw [he,sub_neg_eq_add,← ZMod.natCast_zmod_val z,← Nat.cast_add]
  have he' : ((z.val+d : ℕ) : ZMod p) = ((z.val+d-p : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,sub_zero]
  rw [he',ZMod.val_natCast_of_lt (by omega)]
  omega

theorem log_budget {q : ℕ} (hq : 41 ≤ q) : 6*Nat.log 2 q + 9 ≤ q := by
  by_cases h : Nat.log 2 q ≤ 5
  · omega
  suffices ∀ n ≥ 6, 6*n+9 ≤ 2^n from
    (this _ (by omega : 6 ≤ Nat.log 2 q)).trans (Nat.pow_log_le_self 2 (by omega))
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ];omega

theorem plane_budget {q p f : ℕ} (hp : 2 ≤ p) (hq : 41 ≤ q) (he : q = p^(f+1)) :
    (p+1)/2*p^f + 2*((f+1)*Nat.log 2 p) + 2 ≤ q-1 := by
  have h : (f+1)*Nat.log 2 p ≤ Nat.log 2 q := by
    apply (Nat.le_log_iff_pow_le (by decide) (by omega : q ≠ 0)).mpr
    rw [mul_comm,pow_mul,he]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _
  have h₁ := Nat.mul_le_mul_right (p^f) (show 3*((p+1)/2) ≤ 2*p by omega)
  rw [mul_assoc,mul_assoc,←pow_succ',←he] at h₁
  have := log_budget hq
  omega

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K]

omit [Fintype K] in
theorem nonzero_step {f : ℕ} (B : Basis (Fin f) (ZMod p) K)
    (φ : K →ₗ[ZMod p] ZMod p) (hφ : ∃ y, φ y ≠ 0) {c : K} (hc : c ≠ 0) :
    ∃ i, φ (c*B i) ≠ 0 := by
  obtain ⟨y,hy⟩ := hφ
  by_contra! h
  have hh := congrArg (fun a => φ (c*a)) (B.sum_repr (y/c))
  simp only [mul_sum,mul_smul_comm,map_sum,map_smul,h,smul_zero,sum_const_zero,mul_div_cancel₀ _ hc] at hh
  exact hy hh.symm

theorem thin_complement {f : ℕ} (hd : finrank (ZMod p) K = f+1) :
    ∃ A B : Finset K, 0 ∈ A ∧ 0 ∈ B ∧
      A.card + B.card + 1 ≤ (p+1)/2*p^f + 2*((f+1)*Nat.log 2 p) + 2 ∧
      ∀ c : K, c ≠ 0 → ∀ y : K, ∃ a ∈ A, ∃ b ∈ B, a+c*b = y := by
  classical
  let e := LinearEquiv.ofFinrankEq (R := ZMod p) K (ZMod p × V (ZMod p) f)
    (by simp [hd,finrank_prod,V,add_comm])
  let φ := (LinearMap.fst (ZMod p) (ZMod p) (V (ZMod p) f)).comp e.toLinearMap
  let A := (univ : Finset (Fin ((p+1)/2) × V (ZMod p) f)).image fun t => e.symm (t.1.val,t.2)
  let b := finBasis (ZMod p) K
  let B := insert (0:K) ((univ : Finset (Fin (finrank (ZMod p) K) × Fin (Nat.log 2 p) × Bool)).image
    fun t => signedStep p t.2.1 t.2.2 • b t.1)
  have ha (x : K) (h : (φ x).val < (p+1)/2) : x ∈ A := by
    refine mem_image.mpr ⟨(⟨_,h⟩,(e x).2),mem_univ _,?_⟩
    simp [φ]
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h₁ : 0 ∈ A := ha _ (by simp;omega)
  have h₂ : 0 ∈ B := mem_insert_self _ _
  refine ⟨A,B,h₁,h₂,?_,fun c hc y => ?_⟩
  · have hA : A.card ≤ (p+1)/2*p^f := card_image_le.trans (by simp [V,ZMod.card])
    have hB : B.card ≤ 2*((f+1)*Nat.log 2 p)+1 := by
      apply (card_insert_le _ _).trans
      apply Nat.add_le_add_right
      apply card_image_le.trans
      simp [hd];exact le_of_eq (by ring)
    omega
  have hφ : ∃ y, φ y ≠ 0 := ⟨e.symm (1,0),by simp [φ]⟩
  obtain ⟨i,hi⟩ := nonzero_step b φ hφ hc
  rcases dyadic_interval (φ y) (φ (c*b i)) hi with h|⟨j,s,h⟩
  · exact ⟨_,ha _ h,_,h₂,by simp⟩
  let z := signedStep p j s • b i
  have hz : z ∈ B := mem_insert.mpr (Or.inr (mem_image.mpr ⟨(i,j,s),mem_univ _,rfl⟩))
  refine ⟨y-c*z,ha _ ?_,z,hz,sub_add_cancel _ _⟩
  simpa [z,mul_smul_comm] using h

end InfoTheory.PaperProofs.LinearFccStructuralGaps
