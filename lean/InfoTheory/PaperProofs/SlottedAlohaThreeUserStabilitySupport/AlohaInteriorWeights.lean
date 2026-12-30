import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs
import Lean.Util.CollectAxioms

/-! The two strict inequalities of a stable branch provide positive integer
weights with negative drift in both quadrants adjacent to the priority axis. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- On Branch 1, (v Q_2 + u Q_3) has negative conditional mean drift
whenever the third queue is nonempty. Away from that axis the second
queue itself has negative mean drift. -/
theorem aloha_branch_one_weights (P : Params3) (hB : P.Branch1) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
      (v : ℝ) * (P.lam2 - P.s2) + (u : ℝ) * (P.lam3 - P.s3) < 0 ∧
      (v : ℝ) * P.lam2 + (u : ℝ) * (P.lam3 - P.r3) < 0 := by
  have hgap : 0 < P.s2 - P.lam2 := sub_pos.mpr (P.lam2_lt_s2 hB)
  have hq := P.q1_pos
  have hp : 0 < 1 - P.p3 := sub_pos.mpr P.hp3_lt
  have h3 : P.lam3 < P.r3 := by
    rw [P.lam3_eq, Params3.r3]
    apply mul_lt_mul_of_pos_left _ hq
    rw [← div_lt_one P.hp3_pos]
    have hpos := div_pos P.a2_pos hp
    linarith only [hB.2, hpos]
  have hraw : P.a2 * P.p3 / (1-P.p3) + P.a3 < P.p3 := by
    have heq : (P.a2 / (1-P.p3) + P.a3 / P.p3) * P.p3 =
        P.a2 * P.p3 / (1-P.p3) + P.a3 := by
      field_simp [hp.ne', P.hp3_pos.ne']
    have h := mul_lt_mul_of_pos_right hB.2 P.hp3_pos
    rw [heq, one_mul] at h
    exact h
  have hscaled : P.lam2 * P.p3 / (1-P.p3) + P.lam3 < P.r3 := by
    calc
      _ = P.q1 * (P.a2 * P.p3 / (1-P.p3) + P.a3) := by
        rw [P.lam2_eq, P.lam3_eq]
        ring
      _ < P.q1 * P.p3 := mul_lt_mul_of_pos_left hraw hq
      _ = P.r3 := rfl
  have heq : (P.lam2 * P.p3 / (1-P.p3)) * P.s2 = P.lam2 * P.c := by
    unfold Params3.s2 Params3.c
    field_simp [hp.ne']
  have hprod := mul_lt_mul_of_pos_right hscaled P.s2_pos
  rw [add_mul, heq] at hprod
  have hlt : (P.lam3-P.s3)*P.lam2 < (P.r3-P.lam3)*(P.s2-P.lam2) := by
    have hr : P.r3 - P.s3 = P.c := by linarith only [P.s3_add_c]
    nlinarith only [hprod, congrArg (· * P.lam2) hr]
  have hl : (P.lam3-P.s3)/(P.s2-P.lam2) < (P.r3-P.lam3)/P.lam2 :=
    (div_lt_div_iff₀ hgap P.hlam2_pos).2 hlt
  have hu : 0 < (P.r3-P.lam3)/P.lam2 := div_pos (sub_pos.mpr h3) P.hlam2_pos
  obtain ⟨β, hβl, hβr⟩ := exists_rat_btwn (max_lt hl hu)
  have hβ₀ : (0 : ℝ) < β := (le_max_right _ _).trans_lt hβl
  have hn : 0 < β.num := Rat.num_pos.mpr (Rat.cast_pos.mp hβ₀)
  let u := β.den
  let v := β.num.toNat
  have hv : 0 < v := by dsimp [v]; omega
  have hu₀ : 0 < u := β.den_pos
  have huv : (β : ℝ) = (v : ℝ) / (u : ℝ) := by
    rw [Rat.cast_def]
    have hvcast : (v : ℤ) = β.num := Int.toNat_of_nonneg hn.le
    exact congrArg (fun x : ℝ => x / (u : ℝ)) (by exact_mod_cast hvcast.symm)
  refine ⟨u, v, hu₀, hv, ?_, ?_⟩
  · have hlow := (le_max_left _ _).trans_lt hβl
    rw [huv, div_lt_div_iff₀ hgap (by exact_mod_cast hu₀)] at hlow
    nlinarith only [hlow]
  · rw [huv, div_lt_div_iff₀ (by exact_mod_cast hu₀) P.hlam2_pos] at hβr
    nlinarith only [hβr]

open Lean Elab Command in
run_cmd do
  let n := ``aloha_branch_one_weights
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
