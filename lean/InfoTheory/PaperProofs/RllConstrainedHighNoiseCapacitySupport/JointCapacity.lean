import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ScaledBlock

/-! Explicit small-noise bounds for the two constrained capacities.
The sole block-boundary overhead is at most r¹¹ per symbol. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section

lemma bsc_unconstrained_le (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    Real.log 2 - Real.binEntropy p ≤ (1-2*p)^2 := by
  have he (x : ℝ) (h : 0 ≤ x) :
      x*(Real.log 2 + Real.log x) ≤ x*(2*x-1) := by
    rcases h.eq_or_lt with hz | hx
    · simp [← hz]
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hx.ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) h
  simp only [Real.binEntropy,Real.log_inv]
  linarith only [he p hp,he (1-p) (by linarith)]

lemma cell_capacity_upper {B : Type} [Fintype B] (W : DMC Bool B)
    (hw : StationaryReduction W) {n T : ℕ} {J r C K : ℝ} (w : NoiseWindow J r n T)
    (hj : 0 ≤ J) (hk : 0 ≤ K) (hc : C ≤ r^6)
    (he : T*C - blockNats W (cellLaw n T) ≤ (T:ℝ)*(profileC J*r^10+K*r^11)) :
    C - constrainedCapacity W ≤ profileC J*r^10+(K+1)*r^11 := by
  have h := hw.2.1 T (cellLaw n T) (cellSource_legal n w.size T)
  have hl := (div_le_iff₀ (by positivity : 0 < (T:ℝ)+1)).mp h
  have hr := w.positive
  have h0 : 0 ≤ profileC J*r^10+(K+1)*r^11 := by unfold profileC; positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (T:ℝ)+1)
  linarith only [he,hl,hc,w.scale.2,h0]

lemma sixth_scale {t : ℝ} (ht : 0 < t) (hu : t ≤ (1/6:ℝ)^6) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/6 ∧ t = r^6 ∧
      t^(5/3:ℝ) = r^10 ∧ t^(11/6:ℝ) = r^11 := by
  let r := t^(1/6:ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have he : r^6 = t := by
    unfold r
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  have hb : r ≤ 1/6 :=
    (pow_le_pow_iff_left₀ hr.le (by norm_num : (0:ℝ) ≤ 1/6) (by decide : 6 ≠ 0)).mp
      (he.trans_le hu)
  refine ⟨r,hr,hb,he.symm,?_,?_⟩ <;>
    unfold r <;> rw [← Real.rpow_mul_natCast ht.le] <;> norm_num

theorem bec_capacity_upper (t : ℝ) (ht : 0 < t) (hu : t ≤ (1/6:ℝ)^6) :
    t*Real.log 2 - constrainedCapacity (erasureDmc t ht.le (by linarith)) ≤
      profileC (Real.log 2-1/2)*t^(5/3:ℝ) + 22*t^(11/6:ℝ) := by
  obtain ⟨r,hr,hs,he,h10,h11⟩ := sixth_scale ht hu
  obtain ⟨n,T,w⟩ := noise_window profile_bec.lower profile_bec.upper hr hs
  have hc : t*Real.log 2 ≤ r^6 := by
    exact (mul_le_of_le_one_right ht.le (by linarith [Real.log_two_lt_d9])).trans_eq he
  have h1 : t ≤ 1 := by linarith
  rw [h10,h11]
  exact (cell_capacity_upper _ (bec_stationary_reduction t ht.le h1) w
    (by linarith [profile_bec.lower]) (by norm_num : (0:ℝ) ≤ 21) hc
    (scaled_bec_loss w t ht.le h1 he)).trans_eq (by ring)

theorem bsc_capacity_upper (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
    (ht : 0 < (1-2*p)^2) (hs : (1-2*p)^2 ≤ (1/6:ℝ)^6) :
    let t := (1-2*p)^2
    Real.log 2 - Real.binEntropy p - constrainedCapacity (bsc p hp hu) ≤
      profileC (1/6)*t^(5/3:ℝ) + 4507*t^(11/6:ℝ) := by
  obtain ⟨r,hr,hl,he,h10,h11⟩ := sixth_scale ht hs
  obtain ⟨n,T,w⟩ := noise_window profile_bsc.lower profile_bsc.upper hr hl
  dsimp only
  rw [h10,h11]
  exact (cell_capacity_upper _ (bsc_stationary_reduction p hp hu) w
    (by norm_num) (by norm_num : (0:ℝ) ≤ 4506) ((bsc_unconstrained_le p hp hu).trans_eq he)
    (scaled_bsc_loss w p hp hu he)).trans_eq (by ring)

def CapacitySandwich (J t loss : ℝ) : Prop :=
  profileC J*t^(5/3:ℝ) - 7*t^2 ≤ loss ∧
    loss ≤ profileC J*t^(5/3:ℝ) + 4507*t^(11/6:ℝ)

/-- Theorem 1 with common explicit constants. Rates are in nats. -/
theorem high_noise_capacity :
    (∀ t : ℝ, ∀ (ht : 0 < t) (hu : t ≤ (1/6:ℝ)^6),
      CapacitySandwich (Real.log 2-1/2) t
        (t*Real.log 2 - constrainedCapacity (erasureDmc t ht.le (by linarith)))) ∧
    (∀ p : ℝ, ∀ (hp : 0 ≤ p) (hu : p ≤ 1), 0 < (1-2*p)^2 → (1-2*p)^2 ≤ (1/6:ℝ)^6 →
      CapacitySandwich (1/6) ((1-2*p)^2)
        (Real.log 2 - Real.binEntropy p - constrainedCapacity (bsc p hp hu))) := by
  constructor
  · intro t ht hu
    exact ⟨bec_capacity_converse t ht.le (by linarith),
      (bec_capacity_upper t ht hu).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))⟩
  intro p hp hu ht hs
  exact ⟨bsc_capacity_converse p hp hu (by linarith), bsc_capacity_upper p hp hu ht hs⟩

end
run_cmd do
  for result in #[``bsc_unconstrained_le, ``cell_capacity_upper, ``sixth_scale,
      ``bec_capacity_upper, ``bsc_capacity_upper, ``high_noise_capacity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
