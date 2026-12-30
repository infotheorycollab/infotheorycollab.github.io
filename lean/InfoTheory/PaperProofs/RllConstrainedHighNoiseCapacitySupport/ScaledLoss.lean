import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.NoiseScale

/-! Scaled finite-window errors. b = Lr², m = Tr⁵, and t = r⁶.
The constant 300 is only used to bound the cubic BSC correction. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section

def scaledTail (b m r : ℝ) := 2*m*b*r + m^2*b⁻¹^4*r^6/8

def scaledPair (b m r : ℝ) := b/3 + m*b⁻¹^3*r^3/4

def scaledQ (b m r c : ℝ) :=
  c*b⁻¹^2/4 + c^2*scaledPair b m r + c^3*scaledTail b m r

def scaledBec (b m r J : ℝ) :=
  (b⁻¹^2/8 + b*J) + b⁻¹^4*r^4/16 + r^2/2 + m*b⁻¹^2*r +
  m*r*(b⁻¹^2/4 + scaledPair b m r) + scaledTail b m r

lemma scaledQ_identity (n T : ℕ) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    cellQ n T c (r^6) =
      (T:ℝ)*r^10*scaledQ (cellWidth n r) (blockWidth T r) r c := by
  unfold cellQ scaledQ scaledPair scaledTail cellWidth blockWidth
  field_simp

lemma scaledBec_identity (n T : ℕ) {r : ℝ} (hr : 0 < r) :
    becQ n T (r^6) =
      (T:ℝ)*r^10*scaledBec (cellWidth n r) (blockWidth T r) r (Real.log 2-1/2) := by
  unfold becQ oneCost scaledBec scaledPair scaledTail cellWidth blockWidth
  field_simp
  ring

lemma scaled_bounds {b m r : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 2)
    (hm : 1 ≤ m) (hm' : m ≤ 2) (hr : 0 < r) (hr' : r ≤ 1) :
    scaledTail b m r ≤ 9*r ∧ scaledPair b m r ≤ b/3+r/2 ∧
      scaledPair b m r ≤ 2 := by
  have h0 : 0 ≤ b := by linarith
  have h1 : 0 ≤ m := by linarith
  have h2 : 0 ≤ b⁻¹ := by positivity
  have h3 : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have hp (k : ℕ) : b⁻¹^k ≤ 1 := pow_le_one₀ h2 h3
  have hrp (k : ℕ) (hk : 1 ≤ k) : r^k ≤ r := by
    simpa using pow_le_pow_of_le_one hr.le hr' hk
  have ht : scaledTail b m r ≤ 2*2*2*r+2^2*1*r/8 := by
    unfold scaledTail
    have hp4 := hp 4
    have hr6 := hrp 6 (by omega)
    gcongr
  have hq : scaledPair b m r ≤ b/3+2*1*r/4 := by
    unfold scaledPair
    have hp3 := hp 3
    have hr3 := hrp 3 (by omega)
    gcongr
  exact ⟨by linarith,by linarith,by linarith⟩

lemma scaled_costs {b m r : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 2)
    (hm : 1 ≤ m) (hm' : m ≤ 2) (hr : 0 < r) (hr' : r ≤ 1) :
    scaledQ b m r 1 ≤ 300 ∧ scaledQ b m r 3 ≤ 300 ∧
    scaledQ b m r 1/2 ≤ b⁻¹^2/8 + b*(1/6) + 5*r ∧
    ∀ J, scaledBec b m r J ≤ b⁻¹^2/8 + b*J + 20*r := by
  obtain ⟨ht,hp,hu⟩ := scaled_bounds hb hb' hm hm' hr hr'
  have h0 : 0 < b := by linarith
  have h1 : 0 < m := by linarith
  have h2 : 0 < b⁻¹ := by positivity
  have h3 : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have h4 := pow_le_one₀ h2.le h3 (n := 2)
  unfold scaledQ
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  intro J
  have hrp (k : ℕ) (hk : 1 ≤ k) : r^k ≤ r := by
    simpa using pow_le_pow_of_le_one hr.le hr' hk
  have ha : b⁻¹^4*r^4 ≤ 1*r :=
    mul_le_mul (pow_le_one₀ h2.le h3) (hrp _ (by omega)) (by positivity) zero_le_one
  have hc : m*b⁻¹^2*r ≤ 2*1*r := by gcongr
  have hd : m*r*(b⁻¹^2/4+scaledPair b m r) ≤ 2*r*(1/4+2) := by
    have he : 0 ≤ scaledPair b m r := by unfold scaledPair; positivity
    gcongr
  unfold scaledBec
  linarith [hrp 2 (by omega)]

end
run_cmd do
  for result in #[``scaledQ_identity, ``scaledBec_identity, ``scaled_bounds, ``scaled_costs] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
