import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.BinaryWindow

/-!
# Pure-state binary channels: `κ_u = 1/2` and the exact subcritical window

For a binary channel whose two outputs are projections (`ρ_x² = ρ_x`, i.e. pure states, since
`Tr ρ_x = 1`), every Petz–Chernoff moment equals the affinity `z`, so `M_u = N_u = z`,
`κ_u = 1/2` for every `u`, and `κ_bin = 1/2`.  Theorem 2 then gives
`E_-(R) = E_+(R) = a - R` on `[h(τ(q)), a - d₀ q / 2]` (given Holevo (2000), eq. (7)).
-/

open scoped BigOperators Matrix

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

variable {d : ℕ} (W : CQChannel Bool d)

/-- A binary cq channel with pure outputs: both output states are projections. -/
def IsPureBinary : Prop := ∀ x, W.ρ x * W.ρ x = W.ρ x

lemma conj_diag (x : Bool) (M : Matrix (Fin d) (Fin d) ℂ) :
    (eU W x)ᴴ * (eU W x * M * (eU W x)ᴴ) * eU W x = M := by
  simp only [Matrix.mul_assoc]
  rw [eU_star_mul, Matrix.mul_one, ← Matrix.mul_assoc, eU_star_mul, Matrix.one_mul]

/-- The eigenvalues of a projection are `0` or `1`. -/
lemma eLam_proj (hp : IsPureBinary W) (x : Bool) (a : Fin d) :
    eLam W x a = 0 ∨ eLam W x a = 1 := by
  set D := Matrix.diagonal (fun a => (eLam W x a : ℂ))
  have hsq : W.ρ x * W.ρ x = eU W x * (D * D) * (eU W x)ᴴ := by
    rw [rho_eq W x]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (eU W x)ᴴ (eU W x), eU_star_mul, Matrix.one_mul]
  have h0 : (eU W x)ᴴ * (W.ρ x * W.ρ x) * eU W x = (eU W x)ᴴ * W.ρ x * eU W x := by
    rw [hp x]
  rw [hsq, conj_diag, rho_eq W x, conj_diag] at h0
  have h1 := congrFun (congrFun h0 a) a
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h1
  have h2 : eLam W x a * eLam W x a = eLam W x a := by exact_mod_cast h1
  have h3 : eLam W x a * (eLam W x a - 1) = 0 := by rw [mul_sub, h2]; ring
  rcases mul_eq_zero.mp h3 with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

lemma pw_proj {t : ℝ} (ht : t = 0 ∨ t = 1) (s : ℝ) : pw t s = t := by
  rcases ht with h | h
  · rw [h, pw_zero_left]
  · rw [h]; simp [pw]

lemma momC_pure (hp : IsPureBinary W) (x y : Bool) (a b : ℝ) :
    momC W x y a b = affinity W x y := by
  rw [← momC_half]; unfold momC
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [pw_proj (eLam_proj W hp x r), pw_proj (eLam_proj W hp y s), pw_proj (eLam_proj W hp x r),
    pw_proj (eLam_proj W hp y s)]

/-- Pure outputs: every moment equals `z`. -/
lemma mom_pure (hp : IsPureBinary W) (x : Bool) (s : ℝ) : mom W x s = zB W := by
  rw [mom_eq, momC_pure W hp, affinity_bool]
  cases x <;> simp

/-- Pure outputs: `κ_u = 1/2` for every `u`. -/
theorem kappaU_pure (hp : IsPureBinary W) (hz0 : 0 < zB W) (hz1 : zB W < 1) (u : ℝ) :
    kappaU W u = 1 / 2 := by
  have hd : 0 < d0B W := d0B_pos W hz0 hz1
  have hM : Mu W u = zB W := by unfold Mu; rw [mom_pure W hp, mom_pure W hp, max_self]
  have hN : Nu W u = zB W := by unfold Nu; rw [mom_pure W hp, mom_pure W hp, max_self]
  have hl : Real.log (zB W) = -d0B W := by unfold d0B; ring
  unfold kappaU
  rw [hM, hN, hl]
  have e1 : 1 + -d0B W / d0B W = 0 := by field_simp; ring
  have e2 : 2 + (-d0B W / 2 + -d0B W) / d0B W = 1 / 2 := by field_simp; ring
  rw [e1, e2]; norm_num

/-- Pure outputs: `κ_bin = 1/2`. -/
theorem kbin_pure (hp : IsPureBinary W) (hz0 : 0 < zB W) (hz1 : zB W < 1) : kbin W = 1 / 2 := by
  have : Nonempty (Set.Ioc (0 : ℝ) (1 / 2)) := ⟨⟨1 / 2, by norm_num, le_rfl⟩⟩
  unfold kbin
  simp only [kappaU_pure W hp hz0 hz1]
  exact ciInf_const

/-- **Pure-state binary window** (given Holevo (2000), eq. (7)): for pure outputs with affinity
`z = |⟨ψ₀|ψ₁⟩|² ∈ (0,1)`, `q = z/(1+z)` and `a = -ln((1+z)/2)`,
`E_-(R) = E_+(R) = a - R` for every `R ∈ [h(τ(q)), a - d₀ q / 2]`. -/
theorem pure_exact_window (hp : IsPureBinary W) (hz0 : 0 < zB W) (hz1 : zB W < 1)
    (hH : HolevoSRMBound) {R : ℝ}
    (hR1 : Real.binEntropy (tauB (zB W / (1 + zB W))) ≤ R)
    (hR2 : R ≤ aB W - d0B W * (zB W / (1 + zB W)) / 2) :
    Eminus W R = ((aB W - R : ℝ) : EReal) ∧ Eplus W R = ((aB W - R : ℝ) : EReal) := by
  refine binary_exact_window W hz0 hz1 hH hR1 ?_
  rw [kbin_pure W hp hz0 hz1]; linarith

end InfoTheory.PaperProofs.CqChannelLowRateReliability
