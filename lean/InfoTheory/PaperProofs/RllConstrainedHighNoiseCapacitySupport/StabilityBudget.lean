import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.LagStability

/-! Quantitative stability in the pair converse. The two error terms
are controlled jointly for every fixed multiple of the defect scale. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset Filter
noncomputable section

structure PairWitness (S : StationaryInput) (F : ℝ → ℝ) (t Δ : ℝ) : Prop where
  bias : t*S.bias^2/2 ≤ Δ
  pair : ∀ K : ℕ, 1 ≤ K → K*t ≤ 1/2 →
    (1-2*(K:ℝ)*t)*(t*S.bias^2/2) + t^2*(∑ j ∈ range K, F (S.r (j+1))) -
      (K:ℝ)^2*t^3 ≤ Δ

theorem bec_witness (S : StationaryInput) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    {R : ℝ} (h : RateLimit (erasureDmc t ht hu) S R) :
    PairWitness S deficit t (t*Real.log 2-R) := by
  obtain ⟨R',hr,hb,hp⟩ := bec_pair_converse S ht hu
  have he : R' = R := tendsto_nhds_unique (bec_rate_transfer S t ht hu R' hr) h
  subst R'
  exact ⟨hb,hp⟩

theorem bsc_witness (S : StationaryInput) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
    {R : ℝ} (h : RateLimit (bsc p hp hu) S R) :
    PairWitness S (fun u => u^2/2) ((1-2*p)^2) (Real.log 2-Real.binEntropy p-R) := by
  obtain ⟨R',hr,hb,hpair⟩ := bsc_pair_converse p hp hu S
  have he : R' = R := tendsto_nhds_unique hr h
  subst R'
  exact ⟨hb,hpair⟩

lemma scaled_pair_budget {x s d k C U B : ℝ}
    (hx : 0 < x) (hs : s*x = 1) (hk : 0 ≤ k) (hb : k*x ≤ B)
    (hc : C ≤ 1) (hd : x^3*d^2/2 ≤ C*x^5)
    (hp : (1-2*k*x^3)*(x^3*d^2/2) + (x^3)^2*U - k^2*(x^3)^3 ≤ C*x^5) :
    s*d ≤ 2 ∧ (s*d)^2/2 + x*U ≤ C + (2*B+B^2)*x^2 := by
  have he : (s*d)^2/2*x^5 = x^3*d^2/2 := by
    have h : (s*x)^2*(x^3*d^2/2) = x^3*d^2/2 := by rw [hs]; ring
    linarith only [h]
  have hu := hd.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hd' : (s*d)^2/2 ≤ 1 :=
    le_of_mul_le_mul_right (he.trans_le hu) (by positivity : 0 < x^5)
  refine ⟨by nlinarith only [hd',sq_nonneg (s*d-1)],?_⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0 < x^5)
  linarith only [hp,he,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*k*x^3),
    mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x^7),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2)
      (by positivity : 0 ≤ x^7)]

def stabilityCost (S : StationaryInput) (J s x B : ℝ) :=
  (s*S.bias-biasOpt J)^2/8 + x*lagSquares S ⌊B*s⌋₊/2

theorem stability_budget {S : StationaryInput} (hL : S.Legal)
    {F : ℝ → ℝ} {J s x Δ B e : ℝ} (hF : StableProfile F J)
    (h : PairWitness S F (x^3) Δ)
    (hx : 0 < x) (hu : x ≤ 1) (hs : s*x = 1)
    (hb : 2 ≤ B) (hb' : B*x^2 ≤ 1/2)
    (he : e ≤ 1/2) (hne : Δ ≤ (profileC J+e)*x^5) :
    s*S.bias ≤ 2 ∧ stabilityCost S J s x B ≤ e+x+(2*B+B^2)*x^2 := by
  have hsp : 1 ≤ s := le_of_mul_le_mul_right (by linarith only [hs,hu]) hx
  have hsp' : 0 < s := by linarith
  let K := ⌊B*s⌋₊
  have hbs := mul_le_mul_of_nonneg_right hb hsp'.le
  have hk : 1 ≤ K := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hK : (K:ℝ)*x ≤ B := by
    have hf : (K:ℝ) ≤ B*s := Nat.floor_le (by linarith)
    linarith only [mul_le_mul_of_nonneg_right hf hx.le,congrArg (fun z => B*z) hs]
  have hkt : (K:ℝ)*x^3 ≤ 1/2 :=
    by linarith only [mul_le_mul_of_nonneg_right hK (sq_nonneg x),hb']
  have hc : profileC J+e ≤ 1 := by
    linarith only [he,(profile_constants hF.lower hF.upper).2.2.1]
  obtain ⟨ha,hc'⟩ := scaled_pair_budget hx hs (by positivity) hK hc (h.bias.trans hne)
    ((h.pair K hk hkt).trans hne)
  refine ⟨ha,?_⟩
  have hsum := stable_lag_sum S hL hF hsp'.le (Nat.floor_mono hbs)
  have hmin := profile_stability hF hx hs (stationary_lags S hL).1
  unfold stabilityCost
  unfold K at hc'
  linarith only [hc',hmin,mul_le_mul_of_nonneg_left hsum hx.le]

end
run_cmd do
  for result in #[``bec_witness, ``bsc_witness, ``scaled_pair_budget, ``stability_budget] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
