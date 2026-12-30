module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Endpoints

/-! Residual bound for the divisible-distance specialization of Griesmer. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {ι : Type} [Fintype ι]
    {l k t a d : ℕ}

def zeroes (x : ι → K) := univ.filter fun i => x i = 0

omit [Fintype K] in
theorem zeroes_card (x : ι → K) : (zeroes x).card + hammingNorm x = Fintype.card ι := by
  simpa [zeroes,hammingNorm] using card_filter_add_card_filter_not (s := univ) (fun i => x i = 0)

omit [Fintype K] in
def residual (x : ι → K) : (ι → K) →ₗ[K] (↥(zeroes x) → K) :=
  LinearMap.pi fun i => LinearMap.proj i.val

omit [Fintype K] in
theorem residual_card (x y : ι → K) :
    hammingNorm (residual x y) = ∑ i, if x i = 0 then (if y i ≠ 0 then 1 else 0) else 0 := by
  unfold hammingNorm
  rw [card_filter]
  let h (i : ι) := if y i ≠ 0 then 1 else (0:ℕ)
  calc
    _ = ∑ i ∈ zeroes x, h i := sum_attach (zeroes x) h
    _ = _ := by rw [zeroes,sum_filter]

theorem sum_residual (x y : ι → K) :
    ∑ c : K, hammingNorm (y+c • x) =
      Fintype.card K*hammingNorm (residual x y)+(Fintype.card K-1)*hammingNorm x := by
  rw [residual_card]
  simp only [hammingNorm,card_filter,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : x i = 0
  · simp [h]
  have he (c : K) : y i + c*x i ≠ 0 ↔ c ≠ -y i/x i := by
    rw [ne_eq,ne_eq,eq_div_iff h,add_comm,add_eq_zero_iff_eq_neg]
  simp_rw [he]
  rw [← card_filter]
  have hs : univ.filter (fun c => c ≠ -y i / x i) = univ.erase (-y i / x i) := by ext;simp
  rw [hs,card_erase_of_mem (mem_univ _),card_univ]
  simp [h]

theorem residual_min (x y : ι → K)
    (h : ∀ c : K, hammingNorm x ≤ hammingNorm (y+c • x)) :
    hammingNorm x ≤ Fintype.card K*hammingNorm (residual x y) := by
  have hs := sum_le_sum (s := univ) (fun c _ => h c)
  rw [sum_const,card_univ,smul_eq_mul,sum_residual,Nat.sub_mul,one_mul] at hs
  have := Nat.le_mul_of_pos_left (hammingNorm x) (Fintype.card_pos (α := K))
  omega

omit [Fintype K] [DecidableEq K] in
theorem delete_direction {u : V K (l+1)} (hu : u ≠ 0) :
    ∃ f : V K l →ₗ[K] V K (l+1), ∀ x, x ≠ 0 → ∀ c : K, f x + c • u ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  change u i ≠ 0 at hi
  let g : V K (l+1) →ₗ[K] K := LinearMap.proj i
  have hg : Function.Surjective g := fun c => ⟨fun _ => c,rfl⟩
  have hh := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg,finrank_top,finrank_self,finrank_pi,Fintype.card_fin] at hh
  let e := LinearEquiv.ofFinrankEq (R := K) (V K l) (LinearMap.ker g)
    (by rw [finrank_pi,Fintype.card_fin];rw [add_comm 1] at hh;exact Nat.add_right_cancel hh.symm)
  refine ⟨(LinearMap.ker g).subtype.comp e.toLinearMap,fun x hx c h => ?_⟩
  have hz : (e x).val i = 0 := (e x).property
  change (e x).val + c • u = 0 at h
  have hc : c = 0 := by simpa [hz,hi] using congrFun h i
  rw [hc,zero_smul,add_zero] at h
  exact hx (e.injective ((Subtype.ext h : e x = 0).trans (map_zero e).symm))

theorem residual_code (g : V K (l+1) →ₗ[K] (ι → K))
    (h : ∀ x, x ≠ 0 → d ≤ hammingNorm (g x)) :
    ∃ (J : Type) (_ : Fintype J), ∃ f : V K l →ₗ[K] (J → K),
      Fintype.card J + d ≤ Fintype.card ι ∧
      ∀ x, x ≠ 0 → d ≤ Fintype.card K * hammingNorm (f x) := by
  have hn : (univ.erase (0 : V K (l+1))).Nonempty :=
    ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩⟩
  obtain ⟨u,hu,hmin⟩ := exists_min_image _ (fun x => hammingNorm (g x)) hn
  have hu' := (mem_erase.mp hu).1
  obtain ⟨e,he⟩ := delete_direction hu'
  refine ⟨↥(zeroes (g u)),inferInstance,(residual (g u)).comp (g.comp e),?_,?_⟩
  · rw [Fintype.card_coe]
    exact (Nat.add_le_add_left (h _ hu') _).trans (zeroes_card _).le
  intro x hx
  apply (h _ hu').trans
  apply residual_min
  intro c
  change hammingNorm (g u) ≤ hammingNorm (g (e x)+c • g u)
  rw [←map_smul,←map_add]
  exact hmin _ (mem_erase.mpr ⟨he _ hx _,mem_univ _⟩)

def projectiveSize (q l : ℕ) := ∑ i ∈ range l, q^i

theorem projective_eq {q : ℕ} (hq : 1 < q) (l : ℕ) :
    projectiveSize q l = (q^l-1)/(q-1) := by
  rw [← geom_sum_mul_of_one_le (show 1 ≤ q by omega),Nat.mul_div_cancel _ (by omega)]
  rfl

theorem griesmer_divisible (g : V K (l+1) →ₗ[K] (ι → K))
    (h : ∀ x, x ≠ 0 → a * Fintype.card K^l+1 ≤ hammingNorm (g x)) :
    a*projectiveSize (Fintype.card K) (l+1)+(l+1) ≤ Fintype.card ι := by
  induction l generalizing ι with
  | zero =>
    have hh := (h 1 one_ne_zero).trans hammingNorm_le_card_fintype
    simpa [projectiveSize] using hh
  | succ l ih =>
    obtain ⟨J,_,f,hn,hf⟩ := residual_code g h
    have h' := ih f (by
      intro x hx
      have hv := hf x hx
      rw [pow_succ,←mul_assoc,mul_comm (a*_)] at hv
      exact Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hv))
    unfold projectiveSize at *
    rw [sum_range_succ,mul_add]
    omega

theorem griesmer_length (K : Type) [Field K] [DecidableEq K] [Fintype K]
    (l a : ℕ) :
    a*projectiveSize (Fintype.card K) (l+1)+(l+1) ≤
      linearLength K (l+1) (a*Fintype.card K^l+1) := by
  obtain ⟨g,hg⟩ := linearLength_attained K (l+1) (a*Fintype.card K^l+1)
  have h := griesmer_divisible (a := a) g (by intro x hx;simpa using hg x 0 hx)
  simpa using h

end InfoTheory.PaperProofs.LinearFccStructuralGaps
