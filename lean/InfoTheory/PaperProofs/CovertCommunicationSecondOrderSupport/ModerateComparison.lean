import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateShell

/-! Acceptance comparison at arbitrary weights by monotonicity of the deterministic score test. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_comparison (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false))
    {A L : ℝ} (ha : 0 < A) (hl : 0 < L) (t : ℝ) :
    let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → Bool,
      eventMass (dmcRow (W.power n) x) (moderateAccept W n t L) ≤
        stdNormalCDF (t-A*√χ)+C/√n + √(2*χ)/√n * max (A*√n-binaryWeight x) 0 := by
  intro χ
  obtain ⟨C,hC,h⟩ := moderate_shell W hw hχ ha hl t
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C,hC,?_⟩
  filter_upwards [h,ht.eventually (eventually_ge_atTop (2*A))] with n hf hn x
  let w := ⌊A*√n⌋₊
  have hw' : (w:ℝ) ≤ A*√n := Nat.floor_le (by positivity)
  have hw2 : 2*w ≤ n := by
    have hu := mul_le_mul_of_nonneg_right hn (sqrt_nonneg (n:ℝ))
    rw [mul_self_sqrt (Nat.cast_nonneg _)] at hu
    exact_mod_cast (show 2*(w:ℝ) ≤ n by linarith)
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq
    (show w ≤ (univ : Finset (Fin n)).card by rw [card_univ,Fintype.card_fin]; omega)
  let a := fun i => decide (i ∈ S)
  have ha' : binaryWeight a = w := by simp [binaryWeight,Fintype.card_subtype,a,hS]
  let F := moderateAccept W n t L
  let T := fun z => if z ∈ F then (0:ℝ) else 1
  have ht0 (z) : 0 ≤ T z := by unfold T; split <;> norm_num
  have ht1 (z) : T z ≤ 1 := by unfold T; split <;> norm_num
  have hsym (σ : Equiv.Perm (Fin n)) (z) : T (z ∘ σ) = T z := by
    have hu := Equiv.sum_comp σ (fun i => moderateScore W (z i))
    simp [T,F,moderateAccept,hu]
  have hm (i : Fin n) (z : Fin n → Z) (a b : Z)
      (hab : W.trans true a/W.trans false a ≤ W.trans true b/W.trans false b) :
      T (Function.update z i a) ≤ T (Function.update z i b) := by
    have hsub : Function.update z i b ∈ F → Function.update z i a ∈ F := by
      intro hz
      refine mem_filter.mpr ⟨mem_univ _,le_trans ?_ (mem_filter.mp hz).2⟩
      apply sum_le_sum
      intro j _
      by_cases hj : j = i
      · subst j; simp only [Function.update_self,moderateScore]; exact sub_le_sub_right hab _
      simp [Function.update,hj]
    unfold T
    split_ifs <;> norm_num <;> tauto
  have hp (y : Fin n → Bool) :
      eventMass (dmcRow (W.power n) y) F + shellPower W T (binaryWeight y) = 1 := by
    let S := univ.filter fun i => y i = true
    have hcard : S.card = binaryWeight y := by rw [binaryWeight,Fintype.card_subtype]
    have hword := shellPower_word W T hsym S hcard
    have he : (fun i => decide (i ∈ S)) = y := by funext i; simp [S]
    simp only [wordMass,he] at hword
    rw [← hword,eventMass,show F = univ.filter (fun z => z ∈ F) by ext; simp,
      sum_filter,← sum_add_distrib,← (dmcRow (W.power n) y).sum_one]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : z ∈ F <;> simp [T,h,dmcRow]
  have hxn : binaryWeight x ≤ n := by
    rw [binaryWeight,Fintype.card_subtype]
    simpa using card_le_univ (univ.filter fun i => x i = true)
  have hj := shellPower_shortfall W hw T ht0 ht1 hsym hm hxn hw2
  have hu := mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub_right hw' (binaryWeight x:ℝ)) (le_refl (0:ℝ)))
      (show 0 ≤ √(2*χ)/√n by positivity)
  have hpa := hp a
  rw [ha'] at hpa
  have hfa : eventMass (dmcRow (W.power n) a) F ≤ stdNormalCDF (t-A*√χ)+C/√n := hf a ha'
  change shellPower W T w ≤ shellPower W T (binaryWeight x) +
    √(2*χ)/√n*max ((w:ℝ)-binaryWeight x) 0 at hj
  change eventMass (dmcRow (W.power n) x) F ≤ _
  linarith only [hfa,hpa,hp x,hj,hu]

end
open Lean in
run_cmd do
  for decl in [``moderate_comparison] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
