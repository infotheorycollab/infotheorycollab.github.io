import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateAverage

/-! Theorem 3(1), positive warden variance. One deterministic acceptance region for TV and both versions of the missed-detection constraint. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_testing_growth {a r p : ℝ} (ha : 0 ≤ a) (hr : r < 1/2-a)
    (hp : 0 < p) (D J H C : ℝ) :
    ∀ᶠ n : ℕ in atTop, D/√n+J/√n*(H*moderateGap a n+C) < 1/(n:ℝ)^r*p/2 := by
  filter_upwards [moderate_growth ha (show a < 1/2-r by linarith) ((D+J*C)*2/p) (J*H*2/p),
    eventually_gt_atTop 0] with n hn h0
  rw [Real.rpow_sub (by positivity),← sqrt_eq_rpow] at hn
  have hx : (D+J*(H*moderateGap a n+C))*2/p < √n/(n:ℝ)^r := by
    refine lt_of_eq_of_lt ?_ hn
    ring
  rw [div_lt_div_iff₀ hp (by positivity)] at hx
  rw [div_mul_eq_mul_div,← add_div,div_mul_eq_mul_div,div_div,div_lt_div_iff₀
    (by positivity) (by positivity)]
  linarith only [hx]

theorem equalPositive_testing_converse (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : 0 < binaryVariance W) {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {m : MultiTestingMetric} (hg : m.valid δ) :
    let A := m.shift δ / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    ∀ a ∈ Set.Icc (0:ℝ) (1/4), ∀ M K : ℕ → ℕ,
      (∀ᶠ n : ℕ in atTop, fixedKeyMeasure B W ε n
        (m.allowed δ (iidDist (dmcRow W false) n)) (M n) (K n)) →
      fixedKeyOptimal A D V ε a M →
      ((√(1-2*a)*√(A*binaryVariance W):ℝ) : EReal) ≤ liminf (fun n =>
        ((log (K n)/((n:ℝ)^(1/4:ℝ)*√(log n)) : ℝ) : EReal)) atTop := by
  intro A D V a ha M K hcode hop
  let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
  have hχ : 0 < χ := chi_pos_of_ne _ _ hw hne
  have hA : 0 < A := div_pos (MultiTestingMetric.parameters hg).1 (sqrt_pos.mpr hχ)
  have heq : A*√χ = m.shift δ := div_mul_cancel₀ _ (sqrt_pos.mpr hχ).ne'
  let t := m.threshold δ
  apply moderate_key_liminf hA hv (by linarith only [ha.2]) (by linarith only [ha.1])
  intro k r hk hkr hr hr'
  obtain ⟨H,hH,C,hC,hret⟩ := moderate_retained B W hb hw hD he hv hε hε' hA ha.2 hk hkr hr hop
  obtain ⟨L,hL,hnull⟩ := moderate_null W hw hχ t
  obtain ⟨J,hJ,p,hp,hword⟩ := moderate_test_word W hw hχ hA hL t
  have hgr := moderate_testing_growth ha.1 (show r < 1/2-a by linarith)
    hp J (√(2*χ)) H C
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hcode,hret,hnull,hword,hgr,ht.eventually (eventually_ge_atTop (2*C)),
    eventually_gt_atTop 1] with n hfeas hret' hn hw' hgr' hq hn'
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
  let G := moderateAccept W n t L
  let R := codebookWardenLaw W ProbDist.uniform X
  have hq' : 0 < q := by unfold q; positivity
  have hacc : stdNormalCDF (t-A*√χ) ≤ eventMass R (G \ S) := by
    rw [heq]
    exact moderate_acceptance N R G S t (m.shift δ) (exp (-q))
      (MultiTestingMetric.cover hg N R hcov) hn (likelihoodUnion_null_bound Q N q)
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn'
  have hr0 : 0 ≤ r := by linarith only [hkr,sq_nonneg k]
  have hb1 : 1/(n:ℝ)^r ≤ 1 := (div_le_one (by positivity)).mpr (Real.one_le_rpow hn1.le hr0)
  have hgap' : 0 ≤ H*moderateGap a n := mul_nonneg hH.le
    (add_nonneg (by positivity) (log_pos hn1).le)
  apply hgr'.not_ge
  refine moderate_average Q (G \ S) (fun i => (binaryWeight (X i):ℝ))
    (by positivity) hgap' hp (by positivity) hq' hgap hq hshort ?_ hacc
  intro i b hb0 hb' hi
  refine hw' (X i) S b hb0 (hb'.trans hb1) ?_
  intro F hF
  have h0 : 0 ≤ eventMass (Q i) F := sum_nonneg fun z _ => (Q i).nonneg z
  rcases hi with hi|rfl
  · exact (mul_le_mul_of_nonneg_right hb' h0).trans (hgain hkey.le i hi F hF)
  rw [zero_mul]
  exact sum_nonneg fun z _ => (Q i).nonneg z

end
open Lean in
run_cmd do
  for decl in [``moderate_testing_growth,
      ``equalPositive_testing_converse] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
