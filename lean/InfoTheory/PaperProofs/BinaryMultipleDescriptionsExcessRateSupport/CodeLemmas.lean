import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Master

/-!
# Lemma 6(c) and Lemma 7 in the normalized form of the paper

These restate, for a code and its multiscale filtration, the two steps that `MDCode.master` uses
internally, with the paper's normalization `⟨U, V⟩ = (1/n) Σ_i E[U_i V_i]` (nats).
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real Finset

namespace MDCode

variable {n K1 K2 : ℕ} (C : MDCode n K1 K2)
variable {L : ℕ} (Q : (Fin K1 × Fin K2) × (Fin L → Fin (NP (Fin K1) (Fin K2) + 1)) → ℝ)
variable {η : ℕ → ℝ}

/-- **Lemma 6(c)** (nats): `|⟨m_L, x_L⟩| ≤ √(2 ω (E_L + Z/δ))`. -/
theorem energy_c_code (hF : IsFilt L η C.PM Q) (hn : 0 < n) (hpos : ∀ j ≤ L, 0 < η j)
    (hanti : ∀ j < L, η (j + 1) ≤ η j) :
    |ipj Q L (halfSum C.Av C.Bv) C.ξv / n|
      ≤ Real.sqrt (2 * C.ωN * (C.Eterm Q L η + C.Zterm Q L / η L)) := by
  have hQ := hF.nonneg
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ := hpos L le_rfl
  have hEa := C.energy_a_code Q hF hanti (fun j hj => (hpos j hj).le)
  have hEb := energy_b Q hQ C.Av C.Bv η (η L) hδ
    (fun j hj => anti_le L η hanti (j + 1) L (by omega) le_rfl)
  have hEc := energy_c Q hQ (halfSum C.Av C.Bv) C.ξv η (fun j hj => hpos (j + 1) (by omega))
    (C.ipj_zero Q hF _)
  have hnn : 0 ≤ ∑ j ∈ range L, dsq Q j (halfSum C.Av C.Bv) / η (j + 1) :=
    sum_nonneg fun j hj => div_nonneg (dsq_nonneg Q hQ _ _)
      (hpos (j + 1) (by have := mem_range.mp hj; omega)).le
  have hprod := hEc.trans (mul_le_mul hEa hEb hnn
    (by have := MI_nonneg C.PM C.PM_isLaw; linarith))
  have h := abs_le_mul_sqrt (ipj Q L (halfSum C.Av C.Bv) C.ξv / n) 1
    (2 * C.ωN * (C.Eterm Q L η + C.Zterm Q L / η L)) zero_le_one (by
      unfold ωN Eterm Zterm
      rw [div_pow, one_pow, one_mul]
      have e : 2 * (MI C.PM / n) * ((∑ j ∈ range L, (covC Q j C.Av C.Bv
          - covC Q (j + 1) C.Av C.Bv) / η (j + 1)) / n
          + nsq Q L (halfDiff C.Av C.Bv) / n / η L)
          = 2 * MI C.PM * ((∑ j ∈ range L, (covC Q j C.Av C.Bv
            - covC Q (j + 1) C.Av C.Bv) / η (j + 1))
            + nsq Q L (halfDiff C.Av C.Bv) / η L) / (n : ℝ) ^ 2 := by
        first | (field_simp; done) | (field_simp; ring)
      rw [e]
      exact div_le_div_of_nonneg_right hprod (by positivity))
  linarith

/-- **Lemma 7 (transport)** (normalized):
`d_Y ≥ s - k ⟨m_L, Y₀⟩ + M_eq/2 + b₀ Z - δ/2` with `δ = η_L`. -/
theorem transport_lemma (hF : IsFilt L η C.PM Q) (hn : 0 < n) (hη : ∀ j, 0 ≤ η j)
    (hη0 : η 0 = 1) :
    sC - kC * ((∑ i, EQ Q (fun x => proj Q L (halfSum C.Av C.Bv i) x * proj Q L (C.Yv i) x)) / n)
      + C.Meq Q L / 2 + b0C * C.Zterm Q L - η L / 2 ≤ C.dY := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hT0 := sum_le_sum fun i (_ : i ∈ univ) => C.transport_coord Q hF hη hη0 i
  have hT1 := (sum_lin5 n _ _ _ sC kC (1 / 2) b0C (η L / 2)).symm.trans_le hT0
  have hM : ∑ i, EQ Q (fun x => (|proj Q L (halfSum C.Av C.Bv i) x| - sC) ^ 2) = n * C.Meq Q L := by
    unfold Meq; rw [mul_div_cancel₀ _ hnR.ne']
  have hZ : ∑ i, EQ Q (fun x => proj Q L (halfDiff C.Av C.Bv i) x ^ 2) = n * C.Zterm Q L := by
    unfold Zterm nsq; rw [mul_div_cancel₀ _ hnR.ne']
  have hS : ∑ i, ∑ m, C.PM m * (ind (C.g0 m.1 m.2 i) (C.g1 m.1 i)
      + ind (C.g0 m.1 m.2 i) (C.g2 m.2 i)) = n * C.dY := by
    unfold dY; rw [mul_div_cancel₀ _ hnR.ne']
  rw [hM, hZ, hS] at hT1
  set IPY := ∑ i, EQ Q (fun x => proj Q L (halfSum C.Av C.Bv i) x * proj Q L (C.Yv i) x)
  have key : n * (sC - kC * (IPY / n) + C.Meq Q L / 2 + b0C * C.Zterm Q L - η L / 2)
      ≤ n * C.dY := by
    have e : n * (sC - kC * (IPY / n) + C.Meq Q L / 2 + b0C * C.Zterm Q L - η L / 2)
        = n * sC - kC * IPY + 1 / 2 * (n * C.Meq Q L) + b0C * (n * C.Zterm Q L)
          - n * (η L / 2) := by
      first | (field_simp; done) | (field_simp; ring)
    rw [e]; exact hT1
  exact le_of_mul_le_mul_left key hnR

end MDCode

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
