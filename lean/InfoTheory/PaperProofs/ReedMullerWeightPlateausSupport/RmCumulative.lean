import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.CentralCumulative
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReedMullerIndexed
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.PrefixLower
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.BinomialShift

/-! Applying central shell matching to Reed–Muller codes and their prefix subcodes. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open ReedMullerGeneralDmc CssStabilizerGvBarriers Filter Set
open scoped Topology

theorem reedMuller_central_cumulative_limit
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {m r : ℕ → ℕ} {R p : ℝ} (hR : R ∈ Ioo 0 1)
    (hm : Tendsto m atTop atTop) (hr : Tendsto (fun i => binomialRate (m i) (r i)) atTop (𝓝 R))
    (hp : p ∈ Ioc (contactWeight R) (1/2)) :
    Tendsto (fun i => binaryLog (rmLowWeightCount (m i) (r i) ⌊p*(2:ℝ)^(m i)⌋₊) /
      (2:ℝ)^(m i)) atTop (𝓝 (spectrumProfile R p)) := by
  have hN : Tendsto (fun i => (2:ℕ)^(m i)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp hm
  have hrate : Tendsto (fun i => codeRate (indexedReedMuller (m i) (r i))) atTop (𝓝 R) := by
    simpa only [indexedReedMuller_rate] using hr
  have h := (central_cumulative_and_list_limit hQ2 hPublished hR hN hrate
    (fun i => indexedReedMuller_doublyTransitive (m i) (r i)) hp).1
  simpa only [indexedReedMuller_origin_count, Nat.cast_pow, Nat.cast_ofNat] using h

/-- A fixed fraction of occupied prefixes transfers their central
exponent to a lower bound at a smaller radius in the full code. -/
theorem reedMuller_prefix_exponent_lower
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {r : ℕ → ℕ} {R p x : ℝ} (hR : R ∈ Ioo 0 1) (hx : 0 < x)
    (hr : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R))
    (hp : p ∈ Ioc (contactWeight R) (1/2)) {t L : ℕ} (hL : L ≤ 2^t)
    (hrt : ∀ᶠ m in atTop, t ≤ r m) (hxp : (L:ℝ)/(2:ℝ)^t*p < x) :
    ∀ δ > 0, ∀ᶠ m in atTop,
      (L:ℝ)/(2:ℝ)^t*spectrumProfile R p - δ <
        binaryLog (rmLowWeightCount m (r m) ⌊x*(2:ℝ)^m⌋₊) / (2:ℝ)^m := by
  let density := (L:ℝ)/(2:ℝ)^t
  let inner (m : ℕ) := rmLowWeightCount (m-t) (r m-t) ⌊p*(2:ℝ)^(m-t)⌋₊
  let outer (m : ℕ) := rmLowWeightCount m (r m) ⌊x*(2:ℝ)^m⌋₊
  have hp₀ := (contactWeight_range hR).1.trans hp.1
  have hm : Tendsto (fun m : ℕ => m-t) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+t)] with m hm
    omega
  have hrate := binomialRate_fixed_shifts_tendsto hr t t
  have hcentral := reedMuller_central_cumulative_limit hQ2 hPublished hR hm hrate hp
  have hlim : Tendsto (fun m => density*(binaryLog (inner m)/(2:ℝ)^(m-t))) atTop
      (𝓝 (density*spectrumProfile R p)) := hcentral.const_mul density
  intro δ hδ
  filter_upwards [eventually_ge_atTop t, hrt, hlim.eventually (eventually_gt_nhds (sub_lt_self _ hδ))]
    with m hmt hrt' hnear
  have hmSplit : t+(m-t)=m := by omega
  have hrSplit : (r m-t)+t=r m := by omega
  have hpow : (2:ℝ)^t*(2:ℝ)^(m-t) = (2:ℝ)^m := by rw [← pow_add,hmSplit]
  have hp' : 0 ≤ p*(2:ℝ)^(m-t) := by positivity
  have hterm : (L:ℝ)*p*(2:ℝ)^(m-t) ≤ x*(2:ℝ)^m := by
    calc
      _ = ((L:ℝ)/(2:ℝ)^t*p)*(2:ℝ)^m := by
        rw [← hpow]
        field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hxp.le (by positivity)
  have hFloor : L*⌊p*(2:ℝ)^(m-t)⌋₊ ≤ ⌊x*(2:ℝ)^m⌋₊ := by
    apply (Nat.le_floor_iff (by positivity : 0 ≤ x*(2:ℝ)^m)).2
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le hp') (Nat.cast_nonneg _)).trans (by linarith)
  have hc := prefix_count_interpolation (m := m-t) (r := r m-t) hL hFloor
  rw [hmSplit,hrSplit] at hc
  have hnat : inner m ^ L ≤ outer m := hc
  have hcomp : (inner m:ℝ)^L ≤ (outer m:ℝ) := by exact_mod_cast hnat
  have hin : 0 < inner m := rmLowWeightCount_pos _ _ _
  have hpos : 0 < (inner m:ℝ)^L := pow_pos (by exact_mod_cast hin) _
  have hlog := binaryLog_mono hpos hcomp
  have hlogpow : binaryLog ((inner m:ℝ)^L) = L*binaryLog (inner m) := by
    unfold binaryLog
    rw [Real.log_pow,mul_div_assoc]
  rw [hlogpow] at hlog
  have he : density*(binaryLog (inner m)/(2:ℝ)^(m-t)) = (L:ℝ)*binaryLog (inner m)/(2:ℝ)^m := by
    dsimp [density]
    rw [← hpow]
    field_simp
  exact hnear.trans_le (he.trans_le (div_le_div_of_nonneg_right hlog (by positivity)))

private theorem eventual_degree_ge_of_positive_rate {r : ℕ → ℕ} {R : ℝ} (hR : 0 < R)
    (hr : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R)) (t : ℕ) :
    ∀ᶠ m in atTop, t ≤ r m := by
  have hshift : Tendsto (fun m => binomialRate m (r m-t)) atTop (𝓝 R) := by
    simpa only [Nat.sub_zero] using binomialRate_fixed_shifts_tendsto hr 0 t
  have hzero : Tendsto (fun m => binomialRate m 0) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ => (2:ℝ)^m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    simpa [binomialRate] using
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hpow)
  filter_upwards [hshift.eventually (eventually_gt_nhds (half_lt_self hR)),
    hzero.eventually (eventually_lt_nhds (half_pos hR))] with m hshiftm hzerom
  by_contra! h
  rw [Nat.sub_eq_zero_of_le h.le] at hshiftm
  exact (not_lt_of_ge hshiftm.le) hzerom

/-- At a radius on the linear branch, dyadic prefix interpolation of
a central radius approaches the exact linear exponent. -/
private theorem exists_prefix_density {R x δ : ℝ} (hR : R ∈ Ioo 0 1)
    (hx : x ∈ Ioc 0 (contactWeight R)) (hδ : 0 < δ) :
    ∃ p : ℝ, p ∈ Ioc (contactWeight R) (1/2) ∧
      ∃ t L : ℕ, L ≤ 2^t ∧ (L:ℝ)/(2:ℝ)^t*p < x ∧
        spectrumProfile R x - δ < (L:ℝ)/(2:ℝ)^t*spectrumProfile R p := by
  let a := contactWeight R
  have ha : a ∈ Ioo (0:ℝ) (1/2) := contactWeight_range hR
  let G (p : ℝ) := x/p * spectrumProfile R p
  have hG : ContinuousAt G a :=
    (continuousAt_const.div continuousAt_id ha.1.ne').mul (spectrumProfile_continuous R).continuousAt
  obtain ⟨η,hη,hcont⟩ := Metric.continuousAt_iff.1 hG (δ/2) (half_pos hδ)
  let d := min (η/2) ((1/2-a)/2)
  let p := a+d
  have hd : 0 < d := lt_min (half_pos hη) (half_pos (sub_pos.2 ha.2))
  have hdη : d ≤ η/2 := min_le_left _ _
  have hda : d ≤ (1/2-a)/2 := min_le_right _ _
  have hp : p ∈ Ioc a (1/2) := ⟨by dsimp [p]; linarith, by dsimp [p]; linarith [ha.2]⟩
  have hp₀ : 0 < p := ha.1.trans hp.1
  have hdist : dist p a < η := by
    rw [Real.dist_eq, show p-a = d by dsimp [p]; ring, abs_of_pos hd]
    linarith
  have hGa : G a = spectrumProfile R x := by
    have hx' : x ≤ a := hx.2
    unfold G
    rw [spectrumProfile_eq_left hR hx', spectrumProfile_eq_left hR (x := a) le_rfl]
    field_simp [ha.1.ne'] <;> ring
  have hGp := hcont hdist
  rw [Real.dist_eq, abs_lt, hGa] at hGp
  have hratio : x/p ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hx.1 hp₀, (div_le_one hp₀).2 (hx.2.trans hp.1.le)⟩
  let ε := δ/2/(|spectrumProfile R p|+1)
  have hden : 0 < |spectrumProfile R p|+1 := by positivity
  have hε : 0 < ε := div_pos (half_pos hδ) hden
  obtain ⟨t,L,hL,_,hnear,hbelow⟩ := dyadic_prefix_approximation hratio hε
  let fraction := (L:ℝ)/(2:ℝ)^t
  change x/p - ε < fraction at hnear
  change fraction < x/p at hbelow
  have hdiff : 0 < x/p-fraction := sub_pos.2 hbelow
  have herr : (x/p-fraction)*(|spectrumProfile R p|+1) < δ/2 :=
    (lt_div_iff₀ hden).1 (by linarith only [hnear] : x/p-fraction < ε)
  have hcomp : (x/p-fraction)*spectrumProfile R p ≤ (x/p-fraction)*(|spectrumProfile R p|+1) := by
    apply mul_le_mul_of_nonneg_left _ hdiff.le
    linarith [le_abs_self (spectrumProfile R p)]
  refine ⟨p,hp,t,L,hL,(lt_div_iff₀ hp₀).1 hbelow,?_⟩
  change spectrumProfile R x - δ < fraction*spectrumProfile R p
  dsimp only [G] at hGp
  nlinarith [hGp.1]

/-- Part 1 of the constant-rate theorem on its full radius interval.
The list maximum ranges over all centers in the reindexed ambient cube. -/
theorem reedMuller_full_cumulative_and_list_limit
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {r : ℕ → ℕ} {R x : ℝ} (hR : R ∈ Ioo 0 1)
    (hr : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R)) (hx : x ∈ Ioc 0 (1/2)) :
    Tendsto (fun m => binaryLog (rmLowWeightCount m (r m) ⌊x*(2:ℝ)^m⌋₊) /
      (2:ℝ)^m) atTop (𝓝 (spectrumProfile R x)) ∧
    Tendsto (fun m => binaryLog (maximalListCount (indexedReedMuller m (r m))
      ⌊x*(2:ℝ)^m⌋₊) / (2:ℝ)^m) atTop (𝓝 (spectrumProfile R x)) := by
  let C (m : ℕ) := indexedReedMuller m (r m)
  let A (m : ℕ) := binaryLog (rmLowWeightCount m (r m) ⌊x*(2:ℝ)^m⌋₊) / (2:ℝ)^m
  let B (m : ℕ) := binaryLog (maximalListCount (C m) ⌊x*(2:ℝ)^m⌋₊) / (2:ℝ)^m
  have hN : Tendsto (fun m : ℕ => (2:ℕ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hrate : Tendsto (fun m => codeRate (C m)) atTop (𝓝 R) := by
    simpa only [C, indexedReedMuller_rate] using hr
  have hDT (m : ℕ) := indexedReedMuller_doublyTransitive m (r m)
  by_cases hxa : contactWeight R < x
  · have hcentral := central_cumulative_and_list_limit hQ2 hPublished hR hN hrate hDT ⟨hxa,hx.2⟩
    simpa only [C, indexedReedMuller_origin_count, Nat.cast_pow, Nat.cast_ofNat] using hcentral
  obtain ⟨ε,hε,hu⟩ := doubly_transitive_uniform_spectrum hQ2 hPublished hR hN hrate hDT
  have hAB (m : ℕ) : A m ≤ B m := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hlist : listCount (C m) 0 ⌊x*(2:ℝ)^m⌋₊ ≤
        maximalListCount (C m) ⌊x*(2:ℝ)^m⌋₊ := by
      unfold maximalListCount
      exact Finset.le_sup' (fun y => listCount (C m) y ⌊x*(2:ℝ)^m⌋₊)
        (Finset.mem_univ (0 : BitVector (2^m)))
    rw [show rmLowWeightCount m (r m) ⌊x*(2:ℝ)^m⌋₊ =
      listCount (C m) 0 ⌊x*(2:ℝ)^m⌋₊ from (indexedReedMuller_origin_count _ _ _).symm]
    exact binaryLog_mono (by exact_mod_cast listCount_zero_pos (C m) ⌊x*(2:ℝ)^m⌋₊)
      (by exact_mod_cast hlist)
  have hupper (m : ℕ) : B m ≤ spectrumProfile R x + ε m := by
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^m)).2
    have hb := binaryLog_mono
      (by exact_mod_cast maximalListCount_pos (C m) ⌊x*(2:ℝ)^m⌋₊)
      ((hu m).2 x ⟨hx.1.le,hx.2⟩)
    simpa only [Nat.cast_pow, Nat.cast_ofNat, binaryLog_rpow_two, mul_comm ((2:ℝ)^m)] using hb
  have hlower (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ m in atTop, spectrumProfile R x - δ < A m := by
    obtain ⟨p,hp,t,L,hL,hxp,hclose⟩ := exists_prefix_density hR ⟨hx.1,le_of_not_gt hxa⟩ (half_pos hδ)
    have hevent := reedMuller_prefix_exponent_lower hQ2 hPublished hR hx.1 hr hp hL
      (eventual_degree_ge_of_positive_rate hR.1 hr t) hxp (δ/2) (half_pos hδ)
    filter_upwards [hevent] with m hm
    change _ < A m at hm
    linarith
  have hlimit (f : ℕ → ℝ) (hleft : ∀ m, A m ≤ f m) (hright : ∀ m, f m ≤ B m) :
      Tendsto f atTop (𝓝 (spectrumProfile R x)) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    filter_upwards [hlower δ hδ, hε.eventually (eventually_lt_nhds hδ)] with m hlow herr
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hleft m, hright m, hupper m]
  exact ⟨hlimit A (fun _ => le_rfl) hAB,hlimit B hAB (fun _ => le_rfl)⟩

open Lean in
run_cmd do
  for name in #[``reedMuller_central_cumulative_limit, ``reedMuller_prefix_exponent_lower,
      ``reedMuller_full_cumulative_and_list_limit] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
