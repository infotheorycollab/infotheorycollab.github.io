import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.Symmetrization

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section

theorem echo_atoms (k : Triple → ℝ) (a b : Bool) :
    marginal Prod.snd k (a,b) = k (true,a,b) + k (false,a,b) := by
  cases a <;> cases b <;> simp [marginal,Fintype.sum_prod_type]

theorem left_atoms (k : Triple → ℝ) (a b : Bool) :
    marginal leftObs k (a,b) = k (a,b,true) + k (a,b,false) := by
  cases a <;> cases b <;> simp [marginal,Fintype.sum_prod_type,leftObs]

theorem fiber_mean {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ m : ℝ, |m| ≤ 1 ∧ (a+2*b+c)*m = a-c ∧ (a+2*b+c)*|m| ≤ a+c := by
  by_cases h : a+2*b+c = 0
  · exact ⟨0,by norm_num,by linarith,by simp; linarith⟩
  have hp : 0 < a+2*b+c := lt_of_le_of_ne (by linarith) (Ne.symm h)
  refine ⟨(a-c)/(a+2*b+c), ?_, mul_div_cancel₀ _ h, ?_⟩
  · rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
    constructor <;> linarith
  · rw [abs_div,abs_of_pos hp,mul_div_cancel₀ _ h,abs_le]
    constructor <;> linarith

theorem agree_recover {p q γ : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    {k : Triple → ℝ} (hk : feasible γ true k) (hs : transposeLaw true k = k) :
    ∃ x ∈ agreeSet γ, pairKL p q true k = agreeObj p (1-2*q) x := by
  have h (a b : Bool) := hk.2 (a,b)
  simp only [echo_atoms] at h
  have h₁ := h true true
  have h₂ := h true false
  have h₃ := h false false
  simp [rad] at h₁ h₂ h₃
  have he (s : Bool) : k (s,false,true) = k (s,true,false) :=
    congrFun hs (s,true,false)
  let u := k (true,true,true) + 2*k (true,true,false) + k (true,false,false)
  have hu : 0 ≤ u := by unfold u; linarith [hk.1 (true,true,true),hk.1 (true,true,false),hk.1 (true,false,false)]
  have hv : k (false,true,true) + 2*k (false,true,false) + k (false,false,false) = 1-u := by
    unfold u
    linarith only [h₁,h₂,h₃]
  have hu' : u ≤ 1 := by
    linarith [hk.1 (false,true,true),hk.1 (false,true,false),hk.1 (false,false,false)]
  obtain ⟨a,ha,hma,hca⟩ := fiber_mean (hk.1 (true,true,true)) (hk.1 (true,true,false)) (hk.1 (true,false,false))
  obtain ⟨b,hb,hmb,hcb⟩ := fiber_mean (hk.1 (false,true,true)) (hk.1 (false,true,false)) (hk.1 (false,false,false))
  rw [hv] at hmb hcb
  refine ⟨(u,a,b),⟨⟨⟨hu,hu'⟩,abs_le.mp ha,abs_le.mp hb⟩,?_,?_⟩,?_⟩
  · change u*a+(1-u)*b = γ
    change u*a = _ at hma
    linarith only [hma,hmb,h₁,h₃]
  · change u*|a|+(1-u)*|b| ≤ (1+γ^2)/2
    change u*|a| ≤ _ at hca
    linarith only [hca,hcb,h₁,h₃]
  · rw [symmetric_cost hs]
    refine marginal_cost hp hq k u a b ?_ ?_ ?_ ?_
    · rw [left_atoms]
      unfold u
      linarith only [hma]
    · rw [left_atoms,he]
      unfold u
      linarith only [hma]
    · rw [left_atoms]
      linarith only [hmb,hv]
    · rw [left_atoms,he]
      linarith only [hmb,hv]

def equalAtom (m c : ℝ) (a b : Bool) :=
  if a = b then (if a then (1+2*m+c)/4 else (1-2*m+c)/4) else (1-c)/4

theorem equalAtom_nonneg {m c : ℝ} (h : agreeFiber m c) (a b : Bool) :
    0 ≤ equalAtom m c a b := by
  unfold equalAtom
  split_ifs
  · exact h.1
  · exact h.2.2
  · exact h.2.1

theorem agree_construct {p q γ : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) {x : Params} (hx : x ∈ agreeSet γ) :
    ∃ k, feasible γ true k ∧ pairKL p q true k = agreeObj p (1-2*q) x := by
  rcases x with ⟨u,a,b⟩
  have hu : 0 ≤ u ∧ u ≤ 1 := hx.1.1
  have ha : |a| ≤ 1 := abs_le.mpr hx.1.2.1
  have hb : |b| ≤ 1 := abs_le.mpr hx.1.2.2
  have he : u*a + (1-u)*b = γ := hx.2.1
  obtain ⟨c,d,hc,hd,hm⟩ := (agree_correlation_exists hγ hu ha hb).mpr hx.2.2
  let k : Triple → ℝ := fun z => if z.1 then u * equalAtom a c z.2.1 z.2.2
    else (1-u) * equalAtom b d z.2.1 z.2.2
  have hs : transposeLaw true k = k := by
    funext z
    rcases z with ⟨y,i,j⟩
    cases i <;> cases j <;> rfl
  refine ⟨k,⟨?_,?_⟩,?_⟩
  · intro z
    unfold k
    split
    · exact mul_nonneg hu.1 (equalAtom_nonneg hc _ _)
    · exact mul_nonneg (sub_nonneg.mpr hu.2) (equalAtom_nonneg hd _ _)
  · rintro ⟨i,j⟩
    rw [echo_atoms]
    cases i <;> cases j <;> simp [k,equalAtom,rad] <;> linarith only [he,hm]
  · rw [symmetric_cost hs]
    refine marginal_cost hp hq k u a b ?_ ?_ ?_ ?_ <;>
      rw [left_atoms] <;> simp [k,equalAtom] <;> ring

theorem agree_optimal {p q γ : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) {x : Params} (hx : x ∈ agreeSet γ)
    (hm : ∀ z ∈ agreeSet γ, agreeObj p (1-2*q) x ≤ agreeObj p (1-2*q) z) :
    IsLeast (pairKL p q true '' {k | feasible γ true k}) (agreeObj p (1-2*q) x) := by
  refine ⟨agree_construct hp hq hγ hx,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  obtain ⟨z,hz,he⟩ := agree_recover hp hq (sym_feasible (show feasible γ true k from hk)) (symmetric _ _)
  exact (hm z hz).trans (he.ge.trans (sym_cost_le hp hq hk))

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``agree_optimal
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "agree_optimal depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
