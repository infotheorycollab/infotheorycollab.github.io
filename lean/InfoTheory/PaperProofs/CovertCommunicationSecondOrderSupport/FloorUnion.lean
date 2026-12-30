import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorAtoms

/-! Uniform keyless detection lower bound for every constant-null-budget likelihood union. The identity of the transmitted word is averaged under the original uniform prior. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem floor_union (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : 0 < binaryVariance W) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {u : ℝ} (hu : stdNormalCDF (√(binaryVariance B)*gaussQinv (1-ε)/√(binaryVariance W)) < u)
    (d : ℝ) :
    ∀ᶠ M : ℕ in atTop, ∀ n : ℕ, ∀ cover : ProbDist (Fin n → Z) → Prop,
      KeylessMeasure B W ε n cover M →
      ∃ R, cover R ∧ ∃ S, eventMass (iidDist (dmcRow W false) n) S ≤ exp (-d) ∧
        1-eventMass R S < u := by
  let D := klNats (dmcRow B true) (dmcRow B false)
  let V := binaryVariance W
  let z := √(binaryVariance B)*gaussQinv (1-ε)/√V
  let a := stdNormalCDF z
  have hu' : a < u := hu
  let p := (u-a)/4
  have hp : 0 < p := by unfold p; linarith
  let t := z+p
  have ht : z < t := lt_add_of_pos_right _ hp
  have hgauss : stdNormalCDF t - a ≤ t-z :=
    (normalCDF_increment_bounds ht.le (show -(|z|+|t|) ≤ z by linarith [neg_le_abs z,abs_nonneg t])
      (by linarith [le_abs_self t,abs_nonneg z])).2
  obtain ⟨hd,H,hH,hshort⟩ := weightShortfall petrov_berryEsseen_finite B hb hD hε hε'
  let L := H/(D/2)
  have hL : 0 < L := div_pos hH hd
  let C := L/p
  have hC : 0 < C := div_pos hL hp
  obtain ⟨J,hJ,hword⟩ := globalKL_word W hw hv
  have hc := floor_cutoff hD hv (binaryVariance B) ε ht hC d
  have hv' : 0 < V := hv
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hc.and
    (Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (2*J/(p*√V)))))
  have hlog : Tendsto (fun M : ℕ => log M) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop (binaryRate D (binaryVariance B) ε
    (max 1 N)))] with M hm n cover hcode
  obtain ⟨hM,enc,dec,herr,hcov⟩ := hcode
  obtain ⟨x,hx,hxm⟩ := binaryRate_exists_ge hD (le_max_left _ _) hm
  obtain ⟨hx1,hxn⟩ := max_le_iff.mp hx
  obtain ⟨hcut,hlarge⟩ := hN x hxn
  let I := Fin 1 × Fin M
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let X := fun i : I => enc i.2
  let Q := fun i => dmcRow (W.power n) (X i)
  let R := mixtureDist ProbDist.uniform Q
  let P := iidDist (dmcRow W false) n
  let S := likelihoodUnion Q P d
  have heq : R = codebookWardenLaw W ProbDist.uniform enc := by
    have hext (P Q : ProbDist (Fin n → Z)) (h : P.pmf = Q.pmf) : P = Q := by
      cases P; cases Q; congr
    apply hext
    funext y
    simp [R,Q,X,I,codebookWardenLaw,mixtureDist,ProbDist.uniform,Fintype.sum_prod_type]
  refine ⟨R,heq.symm ▸ hcov,S,likelihoodUnion_null_bound _ _ _,?_⟩
  let w := fun i : I => (binaryWeight (X i):ℝ)
  have hs : (∑ i, max (x-w i) 0) / Fintype.card I ≤ L := by
    have h := (hshort hM one_pos (fun _ => enc) (fun _ => dec) (fun _ => herr) x hx1 hxm).2
    simp only [I,w,X,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Fintype.sum_prod_type]
    simpa using h
  have hpt (i : I) : 1-stdNormalCDF t-p ≤ eventMass (Q i) S + p/L*max (x-w i) 0 := by
    by_cases h : x-w i ≤ C
    · obtain ⟨hroot,hth⟩ := hcut _ h
      have hx0 := zero_lt_one.trans_le hx1
      have hw0 : 0 < w i := Real.sqrt_pos.mp (lt_of_lt_of_le (by positivity) hroot)
      have hthr : log ((1:ℕ):ℝ)+log M+d ≤
          klNats (dmcRow W true) (dmcRow W false)*w i + √(w i*V)*t := by
        rw [Nat.cast_one,log_one,zero_add,← he,hxm]
        exact hth
      have hpow : 1-stdNormalCDF t ≤ eventMass (Q i) S+J/√(w i*V) :=
        hword X d t i one_pos hM hw0 hthr
      have hj : J/√(w i*V) ≤ p := by
        rw [sqrt_mul hw0.le,div_le_iff₀ (by positivity)]
        linarith only [(div_le_iff₀ (by positivity)).mp hlarge,
          mul_le_mul_of_nonneg_right hroot (mul_pos hp (sqrt_pos.mpr hv')).le]
      exact le_add_of_le_of_nonneg (by linarith only [hpow,hj])
        (mul_nonneg (by positivity) (le_max_right _ _))
    have h1 := mul_le_mul_of_nonneg_left ((not_le.mp h).le.trans (le_max_left _ 0))
      (show 0 ≤ p/L by positivity)
    rw [show p/L*C = 1 by unfold C; field_simp] at h1
    exact le_add_of_nonneg_of_le (sum_nonneg fun z _ => (Q i).nonneg z)
      (by linarith only [hp,h1,(multiTesting_range t).1])
  have h := sum_le_sum (s := univ) fun i _ => hpt i
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum,mul_comm _ (1-stdNormalCDF t-p),
    ← le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),add_div,mul_div_assoc (p/L),← fixedKey_mass] at h
  have h' := mul_le_mul_of_nonneg_left hs (show 0 ≤ p/L by positivity)
  rw [div_mul_cancel₀ _ hL.ne'] at h'
  change 1-stdNormalCDF t-p ≤ eventMass R S + _ at h
  change stdNormalCDF t-a ≤ z+p-z at hgauss
  linarith only [h,h',hgauss,show p = (u-a)/4 from rfl,hp]

end
open Lean in
run_cmd do
  for decl in [``floor_union] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
