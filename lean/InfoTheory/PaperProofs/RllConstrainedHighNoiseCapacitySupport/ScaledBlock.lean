import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ScaledLoss

/-! Normalizing the two finite loss bounds by Tr¹⁰. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section
variable {n T : ℕ} {J r : ℝ}

lemma NoiseWindow.energy (w : NoiseWindow J r n T) :
    cellQ n T 1 (r^6) ≤ (T:ℝ)*r^10*300 ∧
    cellQ n T 3 (r^6) ≤ (T:ℝ)*r^10*300 ∧
    cellQ n T 1 (r^6)/2 ≤
      (T:ℝ)*r^10*((cellWidth n r)⁻¹^2/8 + cellWidth n r*(1/6) + 5*r) := by
  have hr := w.positive
  obtain ⟨h1,h2,h3,_⟩ := scaled_costs w.left w.right w.lower w.upper hr (by linarith [w.small])
  have h : 0 ≤ (T:ℝ)*r^10 := by positivity
  rw [scaledQ_identity n T hr 1,scaledQ_identity n T hr 3,mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left h1 h,mul_le_mul_of_nonneg_left h2 h,
    mul_le_mul_of_nonneg_left h3 h⟩

lemma NoiseWindow.cubic (w : NoiseWindow J r n T) :
    Real.sqrt (cellQ n T 1 (r^6))*cellQ n T 3 (r^6)/2 ≤
      (T:ℝ)*r^10*(4500*r) := by
  have hr := w.positive
  have hh : r ≤ 1 := by linarith [w.small]
  have he : Real.sqrt (cellQ n T 1 (r^6)) ≤ 30*r := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,w.energy.1.trans ?_⟩
    have hp := pow_le_pow_of_le_one hr.le hh (show 2 ≤ 5 by omega)
    have ha := mul_le_mul_of_nonneg_right w.upper (by positivity : 0 ≤ r^5)
    unfold blockWidth at ha
    linarith only [ha,hp,sq_nonneg r]
  calc
    _ ≤ Real.sqrt (cellQ n T 1 (r^6))*((T:ℝ)*r^10*300)/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w.energy.2.1
        (Real.sqrt_nonneg _)) (by norm_num)
    _ ≤ (30*r)*((T:ℝ)*r^10*300)/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) (by norm_num)
    _ = _ := by ring

lemma scaled_bsc_loss (w : NoiseWindow (1/6) r n T)
    (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (ht : (1-2*p)^2 = r^6) :
    T*(Real.log 2 - Real.binEntropy p) - blockNats (bsc p hp hu) (cellLaw n T) ≤
      (T:ℝ)*(profileC (1/6)*r^10 + 4506*r^11) := by
  have h := bsc_cell_loss n T p hp hu (by rw [ht]; exact w.scale.1)
  dsimp only at h
  rw [ht] at h
  have he := add_le_add w.energy.2.2 w.cubic
  have hh := mul_le_mul_of_nonneg_left w.leading (by positivity : 0 ≤ (T:ℝ)*r^10)
  exact h.trans (he.trans (by linarith only [hh]))

lemma scaled_bec_loss (w : NoiseWindow (Real.log 2-1/2) r n T)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) (he : t = r^6) :
    T*(t*Real.log 2) - blockNats (erasureDmc t ht hu) (cellLaw n T) ≤
      (T:ℝ)*(profileC (Real.log 2-1/2)*r^10 + 21*r^11) := by
  have hr := w.positive
  have h := bec_cell_loss t ht hu n T (by
    rw [he]
    linarith only [w.scale.1])
  have hb := (scaled_costs w.left w.right w.lower w.upper hr (by linarith [w.small])).2.2.2
    (Real.log 2-1/2)
  have ha := hb.trans (add_le_add w.leading le_rfl)
  refine h.trans ?_
  rw [he,scaledBec_identity n T hr]
  exact (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (T:ℝ)*r^10)).trans_eq (by ring)

end
run_cmd do
  for result in #[``NoiseWindow.energy, ``NoiseWindow.cubic, ``scaled_bsc_loss,
      ``scaled_bec_loss] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
