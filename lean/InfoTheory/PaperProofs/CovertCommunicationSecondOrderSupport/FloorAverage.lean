import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorUniform

/-! A single deterministic acceptance event with both probability bounds on the actual uniform codeword mixture, retaining the exact Gaussian cutoff. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem floor_average (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hd : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hvb : 0 < binaryVariance B) (hv : 0 < binaryVariance W)
    (hp : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false))
    {ε A : ℝ} (hε : 0 < ε) (hε' : ε < 1) (ha : 0 < A) (t₀ : ℝ) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    let b := √(binaryVariance B)*gaussQinv (1-ε)
    let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ {n M : ℕ} (cover : ProbDist (Fin n → Z) → Prop),
      KeylessMeasure B W ε n cover M → x ≤ A*√n → 4*x ≤ n →
      log M = binaryRate D (binaryVariance B) ε x →
      ∃ R, cover R ∧ ∀ t : ℝ, t₀ ≤ t → t ≤ √x →
      ∃ F : Finset (Fin n → Z),
        stdNormalCDF t-C/√x ≤ eventMass (iidDist (dmcRow W false) n) F ∧
        eventMass R F ≤ floorSelf b (binaryVariance W) x * stdNormalCDF (t-x*√χ/√n)+C/√x := by
  intro D b χ
  obtain ⟨hd',H,hH,hs⟩ := weightShortfall petrov_berryEsseen_finite B hb hd hε hε'
  obtain ⟨J,hJ,hU⟩ := floor_union_null W hw hv
  obtain ⟨K,hK,hword⟩ := floor_uniform W hw (hd.trans_eq he) hv hp ha b t₀
  let L := H/(D/2)
  have hL : 0 < L := div_pos hH hd'
  let P := dmcRow W false
  let u := moderateScore W
  let d := 1+∑ z, |u z|
  let E := 30*d/√χ
  have hp' : 0 < χ := hp
  have hd0 : 0 < d := by unfold d; positivity
  have hE : 0 < E := by unfold E; positivity
  let C := max (J+E) (K*(1+L))
  refine ⟨C,lt_max_of_lt_left (by positivity),?_⟩
  filter_upwards [hword,eventually_ge_atTop 1] with x hx hx1 n M cover hcode ha' hn hm
  obtain ⟨hM,X,dec,herr,hcov⟩ := hcode
  have hx0 := zero_lt_one.trans_le hx1
  have hn0 : 0 < (n:ℝ) := by linarith
  have hm' : log M = floorRate (klNats (dmcRow W true) P) b x := by
    rw [hm,binaryRate,ite_eq_left hvb]
    change D*x+b*√x+1/2*log x = _
    change _ = klNats (dmcRow W true) (dmcRow W false)*x+b*√x+log x/2
    rw [← he]
    unfold D
    ring
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let Q := fun i => dmcRow (W.power n) (X i)
  let R := mixtureDist ProbDist.uniform Q
  refine ⟨R,hcov,?_⟩
  intro t ht ht'
  let G := moderateAccept W n t 0
  let U := floorUnion W X x
  let N := iidDist P n
  refine ⟨G \ U,?_,?_⟩
  · obtain ⟨h₁,h₂,_⟩ := moderate_moments W hw
    have hv' : ∑ z, P.pmf z*(u z-0)^2 = χ := by simpa only [sub_zero] using h₂
    have hb' (z) : |u z-0| ≤ d := by
      rw [sub_zero]
      exact (single_le_sum (fun y _ => abs_nonneg (u y)) (mem_univ z)).trans
        (le_add_of_nonneg_left zero_le_one)
    have hh := (abs_le.mp (moderate_berry (n := n) (fun _ => P) P u h₁ hv' hp hb'
      univ (by simpa using Nat.cast_pos.mp hn0) (fun _ _ => rfl) t)).1
    rw [card_univ,Fintype.card_fin,mul_zero,zero_add,sqrt_mul hn0.le,
      show √n*√χ*t = t*√χ*√n+0 by ring] at hh
    change -(30*d/(√n*√χ)) ≤ eventMass N G - stdNormalCDF t at hh
    have h₃ : 30*d/(√n*√χ) ≤ E/√x := by
      rw [mul_comm (√n),← div_div]
      exact div_le_div_of_nonneg_left hE.le (by positivity) (sqrt_le_sqrt (by linarith))
    have h₄ : eventMass N (G \ U) + eventMass N (G ∩ U) = eventMass N G := by
      unfold eventMass
      rw [add_comm,sum_inter_add_sum_sdiff]
    have h₅ : eventMass N (G ∩ U) ≤ J/√x :=
      (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun z _ _ => N.nonneg z)).trans (hU X hM hx0)
    have h₆ := div_le_div_of_nonneg_right (show J+E ≤ C from le_max_left _ _) (sqrt_nonneg x)
    rw [add_div] at h₆
    change _ ≤ eventMass N _
    linarith only [hh,h₃,h₄,h₅,h₆]
  let f := fun i => max (x-(binaryWeight (X i):ℝ)) 0
  have hs' : (∑ i, f i)/(M:ℝ) ≤ L := by
    simpa [f] using (hs hM one_pos (fun _ => X) (fun _ => dec) (fun _ => herr) x hx1 hm).2
  have hmp : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  let p := floorSelf b (binaryVariance W) x * stdNormalCDF (t-x*√χ/√n)
  rw [fixedKey_mass,Fintype.card_fin,div_le_iff₀ hmp]
  refine (sum_le_sum (s := univ) fun i _ => hx X i t ha' hn hm' ht ht').trans ?_
  change (∑ i, (p+K*(1+f i)/√x)) ≤ (p+C/√x)*M
  rw [sum_add_distrib,sum_const,← sum_div,← mul_sum,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,mul_one,add_mul p,mul_comm _ p]
  apply add_le_add le_rfl
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hmp).mp hs') hK.le,
    mul_le_mul_of_nonneg_right (show K*(1+L) ≤ C from le_max_right _ _) hmp.le]

end
open Lean in
run_cmd do
  for decl in [``floor_average] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
