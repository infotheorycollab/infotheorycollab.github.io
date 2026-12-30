import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateNull

/-! Uniformly positive score acceptance on an event depending only on inactive coordinates. The active values are bounded deterministically. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_inactive (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false))
    {A L : ℝ} (ha : 0 < A) (hl : 0 < L) (t : ℝ) :
    ∃ p > 0, ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → Bool, (binaryWeight x:ℝ) ≤ A*√n →
      ∃ F : Finset (Fin n → Z), F ⊆ moderateAccept W n t L ∧
        (∀ y z : Fin n → Z, (∀ j, x j = false → y j = z j) → (y ∈ F ↔ z ∈ F)) ∧
        p ≤ eventMass (dmcRow (W.power n) x) F := by
  let P := dmcRow W false
  let χ := chiSqDivergence (dmcRow W true) P
  have hp : 0 < χ := hχ
  let u := moderateScore W
  let B := 1+∑ z, |u z|
  have hb : 0 < B := by unfold B; positivity
  have hbound (z) : |u z| ≤ B :=
    (single_le_sum (fun y _ => abs_nonneg (u y)) (mem_univ z)).trans
      (le_add_of_nonneg_left zero_le_one)
  let C := 2*(|t|+A*B/√χ)
  have hc : 0 < C := by unfold C; positivity
  let p := stdNormalCDF (-C)/2
  have hpos : 0 < p := half_pos (multiTesting_range _).1
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨p,hpos,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (2*A)),
    ht.eventually (eventually_ge_atTop (60*B/(p*√χ))),eventually_gt_atTop 0]
    with n hn hn' hn0 x hx
  let s := univ.filter fun i => x i = true
  let R := fun j => dmcRow W (x j)
  let k := sᶜ.card
  have hcard : (s.card:ℝ) ≤ A*√n := by
    simpa [s,binaryWeight,Fintype.card_subtype] using hx
  have he : s.card+k = n := by simp [k]
  have he' : (s.card:ℝ)+k = n := by exact_mod_cast he
  have hk : (n:ℝ)/2 ≤ k := by
    have h := mul_le_mul_of_nonneg_right hn (sqrt_nonneg (n:ℝ))
    rw [mul_self_sqrt (Nat.cast_nonneg _)] at h
    linarith only [h,hcard,he']
  have hk0 : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hk
  have hsq : √n ≤ 2*√k := by
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt hk0.le]
    exact ⟨by positivity,by linarith⟩
  let F := univ.filter fun z : Fin n → Z => (∑ i ∈ sᶜ, u (z i)) ≤ √(k*χ)*(-C)
  refine ⟨F,?_,?_,?_⟩
  · intro z hz
    have hz' := (mem_filter.mp hz).2
    have hs : (∑ i ∈ s, u (z i)) ≤ A*√n*B := by
      refine le_trans (sum_le_sum fun i (_ : i ∈ s) => (le_abs_self _).trans (hbound (z i))) ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hb.le
    have hct : C*√χ/2 = |t| *√χ+A*B := by unfold C; field_simp
    have hh := mul_le_mul_of_nonneg_right hsq (show 0 ≤ C*√χ by positivity)
    have hu := mul_le_mul_of_nonneg_right hct.le (sqrt_nonneg (n:ℝ))
    have hu' := mul_le_mul_of_nonneg_right hct.ge (sqrt_nonneg (n:ℝ))
    change (∑ i ∈ sᶜ, u (z i)) ≤ √(k*χ)*(-C) at hz'
    rw [sqrt_mul hk0.le] at hz'
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (∑ i, u (z i)) ≤ t*√χ*√n + L
    rw [← sum_add_sum_compl s]
    linarith only [hs,hz',hh,hu,hu',hl,mul_le_mul_of_nonneg_right
      (neg_le_abs t) (show 0 ≤ √χ*√n by positivity)]
  · intro y z hh
    have hu : ∑ i ∈ sᶜ, u (y i) = ∑ i ∈ sᶜ, u (z i) := by
      refine sum_congr rfl fun i hi => congrArg u (hh i ?_)
      simpa [s] using hi
    simp [F,hu]
  · obtain ⟨hm,hv,_⟩ := moderate_moments W hw
    have hv' : ∑ z, P.pmf z*(u z-0)^2 = χ := by simpa only [sub_zero] using hv
    have hh := (abs_le.mp (moderate_berry R P u hm hv' hp
      (fun z => by simpa only [sub_zero] using hbound z : ∀ z, |u z-0| ≤ B)
      sᶜ (by exact_mod_cast hk0) (fun i hi => by simp [R,P,show x i = false by simpa [s] using hi])
      (-C))).1
    rw [mul_zero,zero_add] at hh
    change -(30*B/√(k*χ)) ≤ eventMass (dmcRow (W.power n) x) F - stdNormalCDF (-C) at hh
    have hu : 30*B/√(k*χ) ≤ p := by
      rw [sqrt_mul hk0.le,div_le_iff₀ (by positivity)]
      linarith only [(div_le_iff₀ (by positivity)).mp hn',
        mul_le_mul_of_nonneg_right hsq (show 0 ≤ p*√χ by positivity)]
    linarith only [hh,hu,show p = stdNormalCDF (-C)/2 from rfl]

end
open Lean in
run_cmd do
  for decl in [``moderate_inactive] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
