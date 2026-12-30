import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.GlobalKLScale

/-! Theorem 3(3). The global key bound holds uniformly in the blocklength.
Weight shortfall controls the discarded fraction. A likelihood-union event
with null budget exp(−√m) suffices when m = log M. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem globalKL_bound (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : 0 < binaryVariance W) {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hδ : 0 ≤ δ) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    ∀ᶠ M : ℕ in atTop, ∀ n K : ℕ,
      fixedKeyMeasure B W ε n (fun R => klNats R (iidDist (dmcRow W false) n) ≤ δ) M K →
      c*√(binaryVariance W/D * log M * log (log M)) < log K := by
  intro D
  let V := binaryVariance W
  obtain ⟨_,A,hA,hshort⟩ := weightShortfall petrov_berryEsseen_finite B hb hD hε hε'
  let C := A/(D/2)
  have hd : 0 < D := hD
  have hC : 0 < C := by unfold C; positivity
  let L := δ + log 2 + C + 1
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨H,hH,hinv⟩ := globalKL_inverse hD (binaryVariance B) ε
  obtain ⟨t,⟨hct,ht⟩,r,hr,hcut⟩ := globalKL_cutoff hD hv
    (show 0 < H + D*L by positivity) hc hc'
  obtain ⟨J,hJ,hword⟩ := globalKL_word W hw hv
  have hwin := globalKL_window (hc.trans hct) ht (L+J/r)
  have htend : Tendsto (fun M : ℕ => log M) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually hinv,htend.eventually hcut,htend.eventually hwin,
    htend.eventually (eventually_ge_atTop 1)] with M h₁ h₂ h₃ h₄ n K hcode
  obtain ⟨hM,hK,enc,dec,herr,hcov⟩ := hcode
  obtain ⟨x,hx,hxm,hlo⟩ := h₁
  by_contra! hkey
  let m := log M
  have hm : 1 ≤ m := h₄
  have hmp := zero_lt_one.trans_le hm
  have hroot : 1 ≤ √m := by simpa using sqrt_le_sqrt hm
  letI : Nonempty (Fin K × Fin M) := ⟨⟨⟨0,hK⟩,⟨0,hM⟩⟩⟩
  let I := Fin K × Fin M
  let X : I → Fin n → Bool := fun i => enc i.1 i.2
  let Q := fun i => dmcRow (W.power n) (X i)
  let N := iidDist (dmcRow W false) n
  let R := mixtureDist ProbDist.uniform Q
  let S := likelihoodUnion Q N (√m)
  have hN (z) : 0 < N.pmf z := by
    change 0 < ∏ i, W.trans false (z i)
    exact prod_pos fun _ _ => hw _
  have hk : eventMass R S * √m - binEntropy (eventMass R S) ≤ δ :=
    (likelihoodUnion_kl_cost Q R N hN (√m)).trans hcov
  have hh : binEntropy (eventMass R S) ≤ log 2 := binEntropy_le_log_two
  have hs : (∑ i : I, max (x - (binaryWeight (X i):ℝ)) 0) / Fintype.card I ≤ C := by
    simp only [I,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Fintype.sum_prod_type]
    exact (hshort hM hK enc dec herr x hx hxm).2
  have hpt (i : I) : L ≤ eventMass (Q i) S * √m +
      max (x - (binaryWeight (X i):ℝ)) 0 := by
    let w := (binaryWeight (X i):ℝ)
    by_cases h : x - w ≤ L
    · have hw' : m ≤ D*w + (H+D*L)*√m := by
        change m ≤ D*x + H*√m at hlo
        linarith only [hlo,mul_le_mul_of_nonneg_left h hd.le,
          mul_le_mul_of_nonneg_left hroot (mul_nonneg hd.le hL.le)]
      obtain ⟨hwpos,hrw,hthr⟩ := h₂ w hw'
      change r*√m ≤ √(w*V) at hrw
      have hth : log K + log M + √m ≤
          klNats (dmcRow W true) (dmcRow W false)*w + √(w*V)*(t*√(log m)) := by
        rw [← he]
        exact (add_le_add (add_le_add hkey le_rfl) le_rfl).trans hthr
      have hpow : 1 - stdNormalCDF (t*√(log m)) ≤
          eventMass (Q i) S + J/√(w*V) := hword X _ _ i hK hM hwpos hth
      have hj : J/√(w*V)*√m ≤ J/r := by
        rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hr]
        linarith only [mul_le_mul_of_nonneg_left hrw hJ.le]
      change L+J/r ≤ (1-stdNormalCDF (t * √(log m)))*√m at h₃
      apply le_add_of_le_of_nonneg _ (le_max_right _ _)
      linarith only [h₃,hj,mul_le_mul_of_nonneg_right hpow (sqrt_nonneg m)]
    have hq : 0 ≤ eventMass (Q i) S := sum_nonneg fun z _ => (Q i).nonneg z
    exact le_add_of_nonneg_of_le (mul_nonneg hq (sqrt_nonneg _))
      ((le_of_not_ge h).trans (le_max_left _ _))
  have ht' := sum_le_sum (s := univ) fun i _ => hpt i
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← sum_mul,mul_comm _ L,
    ← le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),add_div,mul_div_right_comm,
    ← fixedKey_mass] at ht'
  change L ≤ eventMass R S * √m + _ at ht'
  unfold L at ht'
  linarith only [hk,hh,ht',hs]

end
open Lean in
run_cmd do
  for decl in [``globalKL_bound] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
