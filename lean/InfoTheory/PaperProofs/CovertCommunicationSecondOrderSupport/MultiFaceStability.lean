import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenKLShift

/-! Theorem 1, Step 4. Uniform dispersion control near the entire optimal
composition face, including nonunique and zero-dispersion optimizers. -/

open Set Real
open scoped InnerProductSpace

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem multiFace_max {u : I → E} {d : I → ℝ} {c s : ℝ} {g : E}
    (hne : (compositionFace u d c g s).Nonempty)
    (hcomp : IsCompact (compositionFace u d c g s)) (v : I → ℝ) (z : ℝ) :
    ∃ b ∈ compositionFace u d c g s, ∀ x ∈ compositionFace u d c g s,
      z * √(objective v x) ≤ z * √(objective v b) := by
  have hf : Continuous (fun x => z * √(objective v x)) :=
    continuous_const.mul (objective v).continuous_of_finiteDimensional.sqrt
  exact hcomp.exists_isMaxOn hne hf.continuousOn

theorem multiFace_stable {u : I → E} {d : I → ℝ} {c s : ℝ} {g : E}
    (hgeom : ProjectionGeometry u d) (hc : 0 < c) (hg : ‖g‖ = 1)
    (hsup : ∀ b : I → ℝ, (∀ i, 0 ≤ b i) → c * objective d b ≤ ⟪g,mix u b⟫_ℝ)
    (v : I → ℝ) (z : ℝ) {B : ℝ}
    (hB : ∀ b ∈ compositionFace u d c g s, z * √(objective v b) ≤ B)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : I → ℝ, (∀ i, 0 ≤ b i) →
      s/c - δ ≤ objective d b → ‖mix u b - s • g‖ < δ → z * √(objective v b) ≤ B + η := by
  obtain ⟨h,a,ha,_,hsep⟩ := hgeom.1
  let box := (univ : Set I).pi fun _ => Icc 0 (‖h‖ * (1+‖s • g‖) / a)
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  let bad := box ∩ {b | B + η ≤ z * √(objective v b)}
  have hbad : IsCompact bad := hbox.inter_right (isClosed_le continuous_const
    (continuous_const.mul (objective v).continuous_of_finiteDimensional.sqrt))
  let err := fun b => max ‖mix u b - s • g‖ (s/c - objective d b)
  have herr : Continuous err := Continuous.max
    ((mix u).continuous_of_finiteDimensional.sub continuous_const).norm
    (continuous_const.sub (objective d).continuous_of_finiteDimensional)
  have hpos (b) (hb : b ∈ bad) : 0 < err b := by
    by_contra! he
    have he' := max_le_iff.mp he
    have hmix := sub_eq_zero.mp (norm_le_zero_iff.mp he'.1)
    have hn (i) : 0 ≤ b i := (hb.1 i (mem_univ _)).1
    have hd := hsup b hn
    rw [hmix,real_inner_smul_right,real_inner_self_eq_norm_sq,hg,one_pow,mul_one] at hd
    have heq : objective d b = s/c :=
      le_antisymm ((le_div_iff₀ hc).mpr (by rwa [mul_comm])) (sub_nonpos.mp he'.2)
    exact (lt_add_of_pos_right B hη).not_ge (hb.2.trans (hB b ⟨hn,hmix,heq⟩))
  have hmin : ∃ r : ℝ, 0 < r ∧ ∀ b ∈ bad, r ≤ err b := by
    by_cases he : bad.Nonempty
    · obtain ⟨b,hb,hmin⟩ := hbad.exists_isMinOn he herr.continuousOn
      exact ⟨err b,hpos b hb,fun x hx => hmin hx⟩
    exact ⟨1,one_pos,fun b hb => (he ⟨b,hb⟩).elim⟩
  obtain ⟨r,hr,hmin⟩ := hmin
  let δ := min 1 (r/2)
  refine ⟨δ,lt_min one_pos (half_pos hr),?_⟩
  intro b hb hd hm
  by_contra! he
  have hnorm : ‖mix u b‖ ≤ 1 + ‖s • g‖ := by
    have h := norm_sub_le (mix u b - s • g) (-(s • g))
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h
    exact h.trans (add_le_add (hm.le.trans (min_le_left _ _)) le_rfl)
  have hmem : b ∈ box := by
    intro i _
    refine ⟨hb i,(le_div_iff₀ ha).mpr ?_⟩
    have hb' : b i ≤ ∑ j, |b j| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |b j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hb' ha.le).trans (((hsep b hb).1.trans (hsep b hb).2).trans
      (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
  have herr' : err b ≤ δ := max_le hm.le (by linarith only [hd])
  exact (half_lt_self hr).not_ge ((hmin b ⟨hmem,he.le⟩).trans
    (herr'.trans (min_le_right _ _)))

end

open Lean in
run_cmd do
  for decl in [``multiFace_max, ``multiFace_stable] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
