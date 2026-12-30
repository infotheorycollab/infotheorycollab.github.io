import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.AlternatingReturn

/-! Lemma 6 implies a uniform lower geometric profile, without a
subsequence for the cycle-parity probability. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Set
noncomputable section

lemma short_decay_power {q u c x : ℝ} (hq : 0 ≤ q) (hu : u ∈ Icc (0:ℝ) 1)
    (hc : 0 < c) (hx : 0 < x) (hs : c*x < 1) (hd : q ≤ x*(c-c^2*x/2)) (k : ℕ) :
    (1-c*x)^k ≤ (1-2*q*u)^(k/2) := by
  have h1 : (1-c*x)^2 ≤ 1-2*q*u := by
    linarith only [hd,mul_le_of_le_one_right hq hu.2]
  apply le_trans _ (pow_le_pow_left₀ (sq_nonneg _) h1 (k/2))
  rw [← pow_mul]
  exact pow_le_pow_of_le_one (by linarith) (by nlinarith) (by omega)

lemma short_return_error {q β z d x ρ B c : ℝ} (k : ℕ)
    (hβ : 0 ≤ β) (hz : β ≤ z) (hd : 0 ≤ d) (hx : 0 < x) (hρ : 0 < ρ)
    (hk : k*x ≤ B) (hq : q ≤ c*x) :
    2*β+(4+2*((k/2:ℕ)+1:ℝ)*(β+d))/(ρ/x)+4*(ρ/x)*q ≤
      2*z+(4*x+(B+2*x)*(z+d))/ρ+4*ρ*c := by
  have hi : 2*((k/2:ℕ):ℝ) ≤ k := by exact_mod_cast (show 2*(k/2) ≤ k by omega)
  have hu : 2*((k/2:ℕ)+1:ℝ)*x ≤ B+2*x := by
    linarith only [hk,mul_le_mul_of_nonneg_right hi hx.le]
  apply add_le_add
  · apply add_le_add (by linarith)
    rw [div_div_eq_mul_div,div_le_div_iff_of_pos_right hρ]
    linarith only [mul_le_mul_of_nonneg_right hu (add_nonneg hβ hd),
      mul_le_mul_of_nonneg_left hz (show 0 ≤ B+2*x by linarith [show 0 ≤ k*x by positivity])]
  apply le_trans (mul_le_mul_of_nonneg_left hq (show 0 ≤ 4*(ρ/x) by positivity))
  exact le_of_eq (by field_simp)

theorem short_decay {μ : ProbabilityMeasure Paths} (hs : ShiftStationary μ)
    (hl : LegalPaths μ) {m : ℕ} (hm : MarkovOrder μ (m+1))
    {c B ρ x : ℝ} (hc : 0 < c) (hx : 0 < x) (hsx : c*x < 1) (hρ : x ≤ ρ)
    (hz : m*(fromPaths μ hs).bias ≤ 1/8)
    (hA : x⁻¹*(fromPaths μ hs).bias ≤
      (1/2-m*(fromPaths μ hs).bias)*(c-c^2*x/2))
    (k : ℕ) (hk : k*x ≤ B) :
    let S := fromPaths μ hs
    let z := m*S.bias
    (1-c*x)^k-(2*z+(4*x+(B+2*x)*(z+S.bias))/ρ+4*ρ*c) ≤ S.r k := by
  intro S z
  let β := 1-alternatingMass μ m
  let pA := (windowLaw μ (m+1)).pmf (altWord false m)
  let q := (historyRow hs (altWord false m)).pmf false
  obtain ⟨hb,hb',hp,hq,_,hf,u,hu,h⟩ := alternating_return hs hl hm hz
  have hd : 0 ≤ S.bias := (stationary_lags S (fromPaths_legal μ hs hl)).1
  have hp' : 1/2-z ≤ pA := by
    unfold z S pA
    unfold alternatingMass at hb'
    unfold S at hd
    linarith only [hd,hb',context_one_mass hs m]
  have he : q ≤ x*(c-c^2*x/2) := by
    apply le_of_mul_le_mul_right _ (show 0 < 1/2-z by unfold z S; linarith)
    have h0 : x*(x⁻¹*S.bias) = S.bias := by field_simp
    have h1 : q*(1/2-z) ≤ S.bias := (mul_le_mul_of_nonneg_left hp' hq).trans hf
    change x⁻¹*S.bias ≤ (1/2-z)*(c-c^2*x/2) at hA
    linarith only [h1,h0,mul_le_mul_of_nonneg_left hA hx.le]
  have h2 : q ≤ c*x := by linarith only [he,sq_nonneg (c*x)]
  have h3 := short_return_error k hb hb' hd hx (hx.trans_le hρ) hk h2
  have h4 := (abs_le.mp ((h k (ρ/x) ((one_le_div hx).mpr hρ)).trans h3)).1
  unfold z S
  linarith only [h4,short_decay_power hq hu hc hx hsx he k]

end
run_cmd do
  for result in #[``short_decay_power, ``short_return_error, ``short_decay] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
