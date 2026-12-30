import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveDualBranches
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveBranchSqrt
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A holomorphic square root of the actual cleared dual discriminant on
the equilibrium disk with the paired real branch segment removed. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Polynomial Complex Set
open scoped BigOperators

variable {P : Params3}

/-- The dual discriminant admits a single-valued holomorphic square root
on the disk of radius `xEq` cut along its two inner roots. -/
theorem lemma1_dual_discriminant_holomorphic_sqrt (hB1 : P.Branch1) (law : ArrivalLaw) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ 1 ∧
      (∀ x ∈ Ioc 0 (1 : ℝ), P.swap23.discX law x = 0 ↔ x = a ∨ x = b) ∧
      ∃ F : ℂ → ℂ,
        DifferentiableOn ℂ F ({z : ℂ | ‖z‖ < P.xEq law} \ realBranchCut a b) ∧
        ∀ z ∈ ({z : ℂ | ‖z‖ < P.xEq law} \ realBranchCut a b),
          F z ^ 2 = ((P.swap23.kernelDiscriminantPolynomial law).map Complex.ofRealHom).eval z := by
  classical
  let p := P.swap23.kernelDiscriminantPolynomial law
  let q := p.map Complex.ofRealHom
  obtain ⟨a, b, ha, hab, hb, hnodup, hclass, hzeros⟩ := lemma1_dual_simple_positive_roots hB1 law
  have hp0 : 0 < p.eval 0 :=
    kernelDiscriminantPolynomial_eval_zero_pos (P.lam3_lt_one hB1) (P.lam2_lt_one hB1) law
  have hp : p ≠ 0 := by
    intro he
    rw [he, eval_zero] at hp0
    exact (lt_irrefl _) hp0
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp
  let T := q.roots.toFinset
  let U := (T.erase (a : ℂ)).erase (b : ℂ)
  let D : Set ℂ := {z | ‖z‖ < P.xEq law} \ realBranchCut a b
  have hroot (r : ℝ) (hr : 0 < r) :
      (r : ℂ) ∈ T ↔ P.swap23.discX law r = 0 := by
    obtain ⟨c, hc, he⟩ := kernelDiscriminantPolynomial_pos_scale (P := P.swap23)
      (P.lam2_lt_one hB1) law hr
    change p.eval r = c * P.swap23.discX law r at he
    dsimp only [T]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
    change (p.map Complex.ofRealHom).eval (Complex.ofRealHom r) = 0 ↔ _
    rw [eval_map_apply]
    change ((p.eval r : ℝ) : ℂ) = 0 ↔ _
    rw [Complex.ofReal_eq_zero, he, mul_eq_zero, or_iff_right hc.ne']
  have haT : (a : ℂ) ∈ T := (hroot a ha).2
    ((hzeros a ⟨ha, hab.le.trans hb⟩).2 (Or.inl rfl))
  have hbT : (b : ℂ) ∈ T := (hroot b (ha.trans hab)).2
    ((hzeros b ⟨ha.trans hab, hb⟩).2 (Or.inr rfl))
  have hbTa : (b : ℂ) ∈ T.erase (a : ℂ) :=
    Finset.mem_erase.mpr ⟨fun he => hab.ne (Complex.ofReal_injective he).symm, hbT⟩
  have hfar (w : ℂ) (hw : w ∈ U) : (w.re : ℂ) = w ∧ P.xEq law ≤ w.re := by
    have hwB := Finset.mem_erase.mp hw
    have hwA := Finset.mem_erase.mp hwB.2
    have hwroots : w ∈ q.roots := Multiset.mem_toFinset.mp hwA.2
    obtain ⟨him, hpos, hcase⟩ := hclass w hwroots
    have hreal : (w.re : ℂ) = w := Complex.ext (by simp) (by simpa using him.symm)
    refine ⟨hreal, hcase.resolve_left ?_⟩
    intro hw1
    have hDzero := (hroot w.re hpos).1 (hreal.symm ▸ hwA.2)
    rcases (hzeros w.re ⟨hpos, hw1⟩).mp hDzero with h | h
    · exact hwA.1 (by rw [← hreal, h])
    · exact hwB.1 (by rw [← hreal, h])
  let G : ℂ → ℂ → ℂ := fun w z =>
    (-w) ^ (2⁻¹ : ℂ) * outerBranchSqrt w.re z
  let F : ℂ → ℂ := fun z =>
    q.leadingCoeff ^ (2⁻¹ : ℂ) * pairedBranchSqrt a b z * ∏ w ∈ U, G w z
  have hdG (w : ℂ) (hw : w ∈ U) : DifferentiableOn ℂ (G w) D := by
    have hwe := (hfar w hw).2
    have hwpos := (zero_lt_one.trans (xEq_gt_one hB1 law)).trans_le hwe
    have hc : DifferentiableOn ℂ (fun _ : ℂ => (-w) ^ (2⁻¹ : ℂ)) D := differentiableOn_const _
    exact hc.mul ((outerBranchSqrt_holomorphic hwpos).mono
      (fun _ hz => hz.1.trans_le hwe))
  refine ⟨a, b, ha, hab, hb, hzeros, F, ?_, ?_⟩
  · have hc : DifferentiableOn ℂ (fun _ : ℂ => q.leadingCoeff ^ (2⁻¹ : ℂ)) D := differentiableOn_const _
    exact (hc.mul ((pairedBranchSqrt_holomorphic hab).mono
      (fun _ hz => hz.2))).mul (DifferentiableOn.fun_finsetProd hdG)
  · intro z hz
    have hGs (w : ℂ) (hw : w ∈ U) : G w z ^ 2 = z - w := by
      obtain ⟨hreal, hwe⟩ := hfar w hw
      have hwpos := (zero_lt_one.trans (xEq_gt_one hB1 law)).trans_le hwe
      dsimp only [G]
      rw [mul_pow, Complex.cpow_ofNat_inv_pow, outerBranchSqrt_sq, ← hreal]
      simp only [Complex.ofReal_re]
      field_simp [(Complex.ofReal_ne_zero.mpr hwpos.ne')] <;> ring
    have hprod :
        (∏ w ∈ U, G w z) ^ 2 = ∏ w ∈ U, (z - w) := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl hGs
    have hTprod :
        (q.roots.map (z - ·)).prod = ∏ w ∈ T, (z - w) := by
      change _ = (T.val.map (z - ·)).prod
      rw [Multiset.toFinset_val, hnodup.dedup]
    have hsplit := (IsAlgClosed.splits q).eval_eq_prod_roots z
    rw [hTprod] at hsplit
    rw [← Finset.prod_erase_mul _ _ haT, ← Finset.prod_erase_mul _ _ hbTa] at hsplit
    dsimp only [F]
    rw [mul_pow, mul_pow, Complex.cpow_ofNat_inv_pow, pairedBranchSqrt_sq hab hz.2, hprod, hsplit]
    ring

end

open Lean Elab Command in
run_cmd do
  let n := ``lemma1_dual_discriminant_holomorphic_sqrt
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
