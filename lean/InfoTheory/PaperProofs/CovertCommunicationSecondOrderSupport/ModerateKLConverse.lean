import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateGrowth

/-! Theorem 3(1), positive warden variance. Operational sharp key converse under KL covertness. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_key_liminf {A V b : ℝ} (ha : 0 < A) (hv : 0 < V)
    (hb : 0 < b) (hb' : b ≤ 2) (K : ℕ → ℕ)
    (h : ∀ k r : ℝ, 0 < k → k^2 < 2*r → r ≤ 1 → r < b/2 →
      ∀ᶠ n : ℕ in atTop, k*√(A*V)*((n:ℝ)^(1/4:ℝ)*√(log n)) ≤ log (K n)) :
    ((√b*√(A*V):ℝ) : EReal) ≤ liminf (fun n =>
      ((log (K n)/((n:ℝ)^(1/4:ℝ)*√(log n)) : ℝ) : EReal)) atTop := by
  apply keyScale_liminf (by positivity)
  intro c hc hc'
  let k := c/√(A*V)
  have hk : 0 < k := by unfold k; positivity
  have hlt : k < √b := (div_lt_iff₀ (by positivity)).mpr hc'
  obtain ⟨r,hr,hr'⟩ := exists_between (show k^2/2 < b/2 from
    div_lt_div_of_pos_right ((Real.lt_sqrt hk.le).mp hlt) (by norm_num))
  filter_upwards [h k r hk (by linarith) (by linarith) hr',eventually_gt_atTop 1] with n hn hp
  have hl := log_pos (show (1:ℝ) < n by exact_mod_cast hp)
  rw [show k*√(A*V) = c from div_mul_cancel₀ _ (by positivity)] at hn
  exact (le_div_iff₀ (by positivity)).mpr hn

theorem equalPositive_kl_converse (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : 0 < binaryVariance W) {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 < δ) :
    let A := √(2*δ) / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    ∀ a ∈ Set.Icc (0:ℝ) (1/4), ∀ M K : ℕ → ℕ,
      (∀ᶠ n : ℕ in atTop, fixedKeyMeasure B W ε n
        (fun R => klNats R (iidDist (dmcRow W false) n) ≤ δ) (M n) (K n)) →
      fixedKeyOptimal A D V ε a M →
      ((√(3/2-2*a)*√(A*binaryVariance W):ℝ) : EReal) ≤ liminf (fun n =>
        ((log (K n)/((n:ℝ)^(1/4:ℝ)*√(log n)) : ℝ) : EReal)) atTop := by
  intro A D V a ha M K hcode hop
  let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
  have hχ : 0 < χ := chi_pos_of_ne _ _ hw hne
  have hA : 0 < A := div_pos (by positivity) (sqrt_pos.mpr hχ)
  have hδ' : δ = A^2*χ/2 := by
    change δ = (√(2*δ)/√χ)^2*χ/2
    rw [div_pow,sq_sqrt (by positivity),sq_sqrt hχ.le]
    field_simp
  apply moderate_key_liminf hA hv (by linarith only [ha.2]) (by linarith only [ha.1])
  intro k r hk hkr hr hr'
  obtain ⟨H,hH,C,hC,hret⟩ := moderate_retained B W hb hw hD he hv hε hε' hA ha.2 hk hkr hr hop
  obtain ⟨L,hL,hkl⟩ := moderate_kl_budget W hw hχ hA
  have hg := moderate_kl_growth ha.1 (show r < 3/4-a by linarith)
    (L+A*χ*C) (A*χ*H)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hcode,hret,hkl,hg,ht.eventually (eventually_ge_atTop (2*C)),eventually_gt_atTop 0]
    with n hfeas hret' hkl' hg' hq hp
  obtain ⟨hM,hK,enc,dec,herr,hcov⟩ := hfeas
  obtain ⟨x,hx,hgap,hh⟩ := hret'
  obtain ⟨hshort,hgain⟩ := hh (K n) hM hK enc dec herr
  by_contra! hkey
  let I := Fin (K n) × Fin (M n)
  letI : Nonempty I := ⟨⟨⟨0,hK⟩,⟨0,hM⟩⟩⟩
  let X := fun i : I => enc i.1 i.2
  let Q := fun i => dmcRow (W.power n) (X i)
  let N := iidDist (dmcRow W false) n
  let q := (n:ℝ)^(1/4:ℝ)
  let S := likelihoodUnion Q N q
  let R := codebookWardenLaw W ProbDist.uniform X
  have hq' : 0 < q := by unfold q; positivity
  have htail : 1/(n:ℝ)^r/2 ≤ eventMass R S := by
    refine moderate_union Q S (fun i => x-(binaryWeight (X i):ℝ))
      (by positivity) hq' ?_ hshort hq
    intro i hi
    have hu := hgain hkey.le i hi univ (by simp)
    rw [show eventMass (Q i) univ = 1 from (Q i).sum_one,mul_one,inter_univ] at hu
    exact hu
  have hmean : x ≤ averageActiveWeight ProbDist.uniform X + C := by
    apply le_trans (le_averageActiveWeight_add_shortfall hM hK enc x)
    apply add_le_add le_rfl
    simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Fintype.sum_prod_type] using hshort
  have hbud : q/4*eventMass R S*√n ≤ L+A*χ*(A*√n-averageActiveWeight ProbDist.uniform X) :=
    hkl' ProbDist.uniform X S (hcov.trans_eq hδ') (likelihoodUnion_null_bound Q N q)
  have hsum := mul_le_mul_of_nonneg_left (show A*√n-averageActiveWeight ProbDist.uniform X ≤
    C+H*moderateGap a n by linarith only [hgap,hmean]) (mul_pos hA hχ).le
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htail
    (show 0 ≤ q/4 by positivity)) (sqrt_nonneg (n:ℝ))
  change L+A*χ*C+A*χ*H*moderateGap a n < q/4*(1/(n:ℝ)^r/2)*√n at hg'
  linarith only [hg',hbud,hsum,hu]

end
open Lean in
run_cmd do
  for decl in [``moderate_key_liminf,
      ``equalPositive_kl_converse] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
