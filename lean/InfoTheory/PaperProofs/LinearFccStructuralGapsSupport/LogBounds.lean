module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Plotkin
public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Blocks

/-! Finite integer logarithmic estimates. The floor in Nat.log changes
each fixed-coefficient real logarithm estimate by at most a constant. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {k l t n d a u : ℕ}
    {F : V K k →ₗ[K] V K l}

theorem classical_le_linear (K : Type) [Field K] [DecidableEq K] (k d : ℕ) :
    classicalLength K k d ≤ linearLength K k d := by
  obtain ⟨g,hg⟩ := linearLength_attained K k d
  exact Nat.sInf_le (s := {n | ∃ f : V K k → V K n, ∀ x y, x ≠ y →
    d ≤ hammingDist (f x) (f y)}) ⟨g,hg⟩

omit [Field K] in
theorem hamming_count (f : V K l → V K n)
    (h : ∀ x y, x ≠ y → 2*t+1 ≤ hammingDist (f x) (f y)) :
    Fintype.card K^l * volume (Fintype.card K) n t ≤ Fintype.card K^n := by
  let B (x) := ball (f x) t
  have hd : (↑(univ : Finset (V K l)) : Set (V K l)).PairwiseDisjoint B := by
    intro x _ y _ hxy
    apply disjoint_left.mpr
    intro v hv hw
    have h₁ := ball_iff.mp hv
    have h₂ := ball_iff.mp hw
    have h₃ := hammingDist_triangle (f x) v (f y)
    rw [hammingDist_comm v] at h₃
    have := h _ _ hxy
    omega
  have hh := card_le_univ (univ.biUnion B)
  rw [card_biUnion hd] at hh
  simpa [B,card_ball,volume,V] using hh

theorem hamming_lower (K : Type) [Field K] [Fintype K] [DecidableEq K] (l t : ℕ) :
    Fintype.card K^l * volume (Fintype.card K) (classicalLength K l (2*t+1)) t ≤
      Fintype.card K^classicalLength K l (2*t+1) := by
  obtain ⟨f,h⟩ := classical_attained K l (2*t+1)
  exact hamming_count f h

theorem volume_choose {q : ℕ} (hq : 1 < q) : n.choose t ≤ volume q n t := by
  apply le_trans _ (single_le_sum (f := fun i => n.choose i * (q-1)^i)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : t < t+1)))
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

def logLoss (t : ℕ) := t*(2*t) + 2^t*t.factorial

theorem hamming_log (f : V K l → V K n)
    (h : ∀ x y, x ≠ y → 2*t+1 ≤ hammingDist (f x) (f y)) :
    l+t*Nat.log (Fintype.card K) l ≤ n + logLoss t := by
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have hn : l ≤ n := length_injective (p := f) (by
    intro x y he
    by_contra hh
    have h' := h _ _ hh
    rw [he,hammingDist_self] at h'
    omega)
  by_cases hl : l ≤ 2*t ∨ l = 0
  · have := Nat.mul_le_mul_left t ((Nat.log_le_self q l).trans (show l ≤ 2*t by omega))
    change l+t*Nat.log q l ≤ n + logLoss t
    unfold logLoss
    omega
  have hb : q^l*n.choose t ≤ q^n :=
    (Nat.mul_le_mul_left _ (volume_choose hq)).trans (hamming_count f h)
  have hh : q^(Nat.log q l*t) ≤ q^(logLoss t)*n.choose t := by
    calc
      _ ≤ (2*(n+1-t))^t := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left ((Nat.pow_log_le_self q (by omega)).trans (by omega)) _
      _ ≤ 2^t*n.descFactorial t := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n _)
      _ ≤ _ := by
        rw [Nat.descFactorial_eq_factorial_mul_choose,←mul_assoc]
        exact Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans (Nat.lt_pow_self hq).le)
  apply (Nat.pow_le_pow_iff_right hq).mp
  change q^(l+t*Nat.log q l) ≤ _
  rw [pow_add,pow_add q n,mul_comm t]
  apply (Nat.mul_le_mul_left _ hh).trans
  rw [mul_comm (q^logLoss t),←mul_assoc]
  exact Nat.mul_le_mul_right _ hb

theorem free_log_lower (hf : Function.Surjective F) :
    t*Nat.log (Fintype.card K) l ≤ red F t .free + logLoss t := by
  obtain ⟨f,h⟩ := (free_iff hf).mp (attained F t .free)
  have := hamming_log f h
  omega

theorem family_log_upper (hu : 0 < u) (h : Family K d u a) :
    ∃ C : ℕ, ∀ l, u*linearLength K l d ≤ u*l + a*Nat.log (Fintype.card K) l + C := by
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  obtain ⟨M,hM,hM'⟩ := rate_offset hq hu a 1
  refine ⟨u*(a*M+1),fun l => ?_⟩
  let x := Nat.log q l / u
  have hx : Nat.log q l + 1 ≤ u*(x+1) := by
    have := Nat.div_add_mod (Nat.log q l) u
    have := Nat.mod_lt (Nat.log q l) hu
    unfold x
    rw [mul_add,mul_one]
    omega
  have hl : l ≤ 1*q^(u*(x+1)) := by
    rw [one_mul]
    exact (Nat.lt_pow_succ_log_self hq l).le.trans (Nat.pow_le_pow_right (by omega) hx)
  have hs := h _ (Nat.add_pos_right x hM) l ((Nat.add_le_add_right hl _).trans (hM' x))
  have h₁ : u*x ≤ Nat.log q l := Nat.mul_div_le _ _
  change _ ≤ u*l + a*Nat.log q l + _
  nlinarith [Nat.mul_le_mul_left u hs,Nat.mul_le_mul_left a h₁]

theorem full_parity_lower (ht : 0 < t) (hb : syndromeBall F 1 = Set.univ) :
    l+(t-1)*Nat.log (Fintype.card K) l ≤ red F t .unrestricted + logLoss (t-1) := by
  choose x hx hw using fun y => Set.eq_univ_iff_forall.mp hb y
  obtain ⟨p,hp⟩ := attained F t .unrestricted
  apply hamming_log (p ∘ x)
  intro y z hn
  have h := hp (x y) (x z) (by rwa [hx,hx])
  have h' := wt_of_sub (x y) (x z)
  rw [wt_sub] at h'
  have := hw y
  have := hw z
  simp only [Function.comp_apply]
  omega

/-- The maximal systematicity penalty is at least l - (a/u) log_q l - O(1). -/
def SysLower (K : Type) [Field K] [Fintype K] [DecidableEq K] (t a u : ℕ) :=
  ∃ C : ℕ, ∀ l, ∃ k > l, ∃ F : V K k →ₗ[K] V K l, Function.Surjective F ∧
    u*l ≤ u*(gaps F t).2 + a*Nat.log (Fintype.card K) l + C

/-- The maximal systematicity penalty is at most l - (a/u) log_q l + O(1). -/
def SysUpper (K : Type) [Field K] [Fintype K] [DecidableEq K] (t a u : ℕ) :=
  ∃ C : ℕ, ∀ l k, ∀ F : V K k →ₗ[K] V K l, Function.Surjective F →
    u*(gaps F t).2 + a*Nat.log (Fintype.card K) l ≤ u*l + C

theorem family_systematic_lower (ht : 0 < t) (hu : 0 < u)
    (h : Family K (2*t+1) u a) : SysLower K t (a-u*(t-1)) u := by
  obtain ⟨C,hC⟩ := family_log_upper hu h
  refine ⟨C+u*logLoss (t-1),fun l => ?_⟩
  obtain ⟨k,hk,F,hF⟩ := full_map K l
  have hf := full_surj hF
  refine ⟨k,hk,F,hf,?_⟩
  have h₁ := hC l
  rw [← free_length hf] at h₁
  have h₂ := full_parity_lower ht hF
  have h₃ := (le_min_iff.mp (basic_order F t).1).1
  have h₄ : red F t .linear ≤ (gaps F t).2 + red F t .free := by simp only [gaps];omega
  let L := Nat.log (Fintype.card K) l
  have he := Nat.mul_le_mul_right L (by omega : a ≤ a-u*(t-1)+u*(t-1))
  change _ ≤ _ + _*L + _
  change _ ≤ u*l+a*L+C at h₁
  change l+(t-1)*L ≤ _ at h₂
  nlinarith [Nat.mul_le_mul_left u h₂,Nat.mul_le_mul_left u (h₃.trans h₄)]

theorem family_systematic_upper (hu : 0 < u) (ha : a ≤ u*t)
    (h : Family K (2*t) u a) : SysUpper K t (u*t-a) u := by
  obtain ⟨C,hC⟩ := family_log_upper hu h
  refine ⟨C+u*logLoss t,fun l k F hf => ?_⟩
  have h₁ := (max_le_iff.mp (basic_order F t).2.2).1.trans (coset_linear_bound F)
  have h₂ := free_log_lower (t := t) hf
  have h₃ : (gaps F t).2 + red F t .free = red F t .linear :=
    Nat.sub_add_cancel (basic_order F t).2.1
  have h₄ := (Nat.mul_le_mul_left u h₁).trans (hC l)
  have hh := congrArg (fun a => a*Nat.log (Fintype.card K) l) (Nat.sub_add_cancel ha)
  nlinarith [Nat.mul_le_mul_left u h₂,congrArg (u * ·) h₃]

theorem general_systematic (K : Type) [Field K] [Fintype K] [DecidableEq K] (ht : 0 < t) :
    SysLower K t (t-(2*t-1)/Fintype.card K) 1 := by
  have h := bch_family K (2*t-1)
  rw [show 2*t-1+2 = 2*t+1 by omega] at h
  have h' := family_systematic_lower ht (by decide) h
  rwa [show 2*t-1 - (2*t-1)/Fintype.card K - 1*(t-1) =
    t - (2*t-1)/Fintype.card K by omega] at h'

theorem binary_systematic (hq : Fintype.card K = 2) (ht : 0 < t) :
    SysLower K t 1 1 ∧ SysUpper K t 1 1 := by
  have h := general_systematic K ht
  rw [hq,show t-(2*t-1)/2 = 1 by omega] at h
  have hh := bch_family K (2*t-2)
  rw [hq,show 2*t-2+2 = 2*t by omega,show 2*t-2-(2*t-2)/2 = t-1 by omega] at hh
  have hu := family_systematic_upper (t := t) (by decide) (by omega) hh
  rw [show 1*t-(t-1) = 1 by omega] at hu
  exact ⟨h,hu⟩

theorem cubic_systematic (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    SysLower K 2 4 3 :=
  family_systematic_lower (t := 2) (u := 3) (a := 7) (by decide) (by decide) (cubic_family K)

theorem projected_systematic (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    SysLower K 3 13 5 :=
  family_systematic_lower (t := 3) (u := 5) (a := 23) (by decide) (by decide) (projected_family K)

theorem jbn_systematic (hB : FieldBezout) (ht : 0 < t) (hc : 2*t-2 < ringChar K) :
    SysLower K t ((t-1)*(2*t-1)+1) (2*t-1) := by
  have h := jbn_family K hB hc
  rw [show 2*t-2+3 = 2*t+1 by omega,show 2*t-2+1 = 2*t-1 by omega] at h
  have h' := family_systematic_lower ht (Nat.mul_pos (by omega) (step_pos _)) h
  have he : (2*t-2)*(2*t-1)+1 = ((t-1)*(2*t-1)+1)+(2*t-1)*(t-1) := by
    rw [show 2*t-2 = 2*(t-1) by omega];ring
  rw [he,add_mul,mul_right_comm (2*t-1) (stepSize _),Nat.add_sub_cancel] at h'
  obtain ⟨C,hC⟩ := h'
  refine ⟨C,fun l => ?_⟩
  obtain ⟨k,hk,F,hf,hh⟩ := hC l
  refine ⟨k,hk,F,hf,Nat.le_of_mul_le_mul_right ?_ (step_pos (2*t-2))⟩
  nlinarith [Nat.le_mul_of_pos_right C (step_pos (2*t-2))]

end InfoTheory.PaperProofs.LinearFccStructuralGaps
