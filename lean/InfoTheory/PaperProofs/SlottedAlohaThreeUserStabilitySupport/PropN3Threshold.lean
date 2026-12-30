import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PropN3Equiv
import Lean.Util.CollectAxioms

/-! The lower saturation threshold and the collision-envelope refutation
criterion for the three-user reduction. -/

open Set Filter Topology
open scoped Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- Change the second user’s access probability within the strict interior. -/
def Params3.withAccess2 (P : Params3) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : Params3 :=
  { P with p2 := t, hp2_pos := ht.1, hp2_lt := ht.2 }

private theorem branch2_iff_thresholds (P : Params3) (hΔ : 0 < P.discDelta)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (P.withAccess2 t ht).Branch2 ↔
      t < 1 - P.a3 / P.p3 ∧ P.q2Ind < t ∧ t < P.a2 + P.xPlusInd := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  have hsplit : P.a3 < P.p3 * (1 - t) ↔ t < 1 - P.a3 / P.p3 := by
    rw [mul_comm P.p3, ← div_lt_iff₀ P.hp3_pos]
    constructor <;> intro h <;> linarith
  have hfac : P.quadF (t - P.a2) =
      (t - P.q2Ind) * (t - (P.a2 + P.xPlusInd)) := by
    rw [(quadF_roots hΔ).2.2]
    rw [Params3.q2Ind]
    ring
  have hpoly :
      (P.a3 / (1 - t) + P.a2 / t - 1) * ((1 - t) * t) = P.quadF (t - P.a2) := by
    unfold Params3.quadF
    field_simp [ht0.ne', ht1.ne']
    ring
  have hord : P.q2Ind < P.a2 + P.xPlusInd := by
    unfold Params3.q2Ind Params3.xMinusInd Params3.xPlusInd
    linarith [Real.sqrt_pos.mpr hΔ]
  have hsecond : P.a3 / (1 - t) + P.a2 / t < 1 ↔ P.q2Ind < t ∧ t < P.a2 + P.xPlusInd := by
    constructor
    · intro h
      have hprod := mul_neg_of_neg_of_pos (sub_neg.mpr h) (mul_pos ht1 ht0)
      rw [hpoly, hfac] at hprod
      constructor
      · by_contra hq
        exact hprod.not_ge (mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (le_of_not_gt hq)) (sub_nonpos.mpr (le_of_not_gt hq |>.trans hord.le)))
      · by_contra hp
        exact hprod.not_ge (mul_nonneg
          (sub_nonneg.mpr (hord.le.trans (le_of_not_gt hp))) (sub_nonneg.mpr (le_of_not_gt hp)))
    · rintro ⟨hlo, hhi⟩
      have hprod := mul_neg_of_pos_of_neg (sub_pos.mpr hlo) (sub_neg.mpr hhi)
      rw [← hfac, ← hpoly] at hprod
      exact sub_neg.mp (neg_of_mul_neg_left hprod (mul_pos ht1 ht0).le)
  change (P.a3 < P.p3 * (1 - t) ∧ P.a3 / (1 - t) + P.a2 / t < 1) ↔ _
  rw [hsplit, hsecond]

private theorem branch1_iff_threshold (P : Params3)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (P.withAccess2 t ht).Branch1 ↔
      P.a2 / (1 - P.p3) < t ∧ P.a2 / (1 - P.p3) < 1 - P.a3 / P.p3 := by
  change (P.a2 < t * (1 - P.p3) ∧ P.a2 / (1 - P.p3) + P.a3 / P.p3 < 1) ↔ _
  rw [← div_lt_iff₀ (sub_pos.mpr P.hp3_lt)]
  exact and_congr_right (fun _ => by constructor <;> intro h <;> linarith)

private theorem independent_root_order_of_strict_branch {P : Params3}
    (hB : P.Branch1 ∨ P.Branch2) (S : StationaryQuadrants P) :
    0 < P.discDelta ∧ 0 < P.q2Ind ∧ P.q2Ind < P.p2 := by
  rcases hB with hB1 | hB2
  · obtain ⟨_, _, _, _, hd, _, _, _, hq0, hqp, _⟩ := prop1_part2 hB1 S
    exact ⟨hd, hq0, hqp⟩
  · obtain ⟨_, _, _, _, hd, _, _, _, _, _, hq0, hqp, _⟩ :=
      prop1_part2 (P.branch1_swap23.mpr hB2) S.swap23
    rw [swap23_discDelta] at hd
    have hq : P.swap23.q3Ind = P.q2Ind := by
      rw [Params3.q3Ind, swap23_xMinusInd]
      rfl
    rw [hq] at hq0 hqp
    exact ⟨hd, hq0, hqp⟩

/-- At fixed arrival rates and fixed first and third access probabilities,
the two strict-branch conditions describe one open interval. Its lower
endpoint is the smaller-root fitted access parameter. -/
theorem prop1_second_access_strict_branch_interval {P : Params3}
    (hB : P.Branch1 ∨ P.Branch2) (S : StationaryQuadrants P) :
    ∃ hi : ℝ, 0 < P.q2Ind ∧ P.q2Ind < hi ∧ hi ≤ 1 ∧
      ∀ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1),
        ((P.withAccess2 t ht).Branch1 ∨ (P.withAccess2 t ht).Branch2) ↔
          t ∈ Ioo P.q2Ind hi := by
  obtain ⟨hΔ, hq0, hqp⟩ := independent_root_order_of_strict_branch hB S
  let B := P.a2 / (1 - P.p3)
  let U := 1 - P.a3 / P.p3
  let V := P.a2 + P.xPlusInd
  by_cases hBU : B < U
  · have hxEq : B = P.a2 + P.xB := by
      unfold B Params3.xB
      field_simp [ne_of_gt (sub_pos.mpr P.hp3_lt)]
      ring
    have hfx : P.quadF P.xB < 0 := by
      rw [quadF_xB_eq P]
      apply mul_neg_of_pos_of_neg
      · exact div_pos (mul_pos P.a2_pos P.hp3_pos) (sub_pos.mpr P.hp3_lt)
      · change B + P.a3 / P.p3 - 1 < 0
        dsimp only [U] at hBU
        linarith
    have hfac := (quadF_roots hΔ).2.2 P.xB
    rw [hfac] at hfx
    have hroot : P.xMinusInd < P.xPlusInd := by
      unfold Params3.xMinusInd Params3.xPlusInd
      linarith [Real.sqrt_pos.mpr hΔ]
    have hqB : P.q2Ind < B := by
      rw [hxEq, Params3.q2Ind]
      by_contra hn
      have hl : P.xB ≤ P.xMinusInd := by linarith
      exact hfx.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl)
        (sub_nonpos.mpr (hl.trans hroot.le)))
    have hBV : B < V := by
      rw [hxEq]
      change P.a2 + P.xB < P.a2 + P.xPlusInd
      by_contra hn
      have hh : P.xPlusInd ≤ P.xB := by linarith
      exact hfx.not_ge (mul_nonneg (sub_nonneg.mpr (hroot.le.trans hh)) (sub_nonneg.mpr hh))
    refine ⟨1, hq0, hqp.trans P.hp2_lt, le_rfl, fun t ht => ?_⟩
    rw [branch1_iff_threshold P t ht, branch2_iff_thresholds P hΔ t ht]
    change ((B < t ∧ B < U) ∨ (t < U ∧ P.q2Ind < t ∧ t < V)) ↔ P.q2Ind < t ∧ t < 1
    constructor
    · rintro (h | h)
      · exact ⟨hqB.trans h.1, ht.2⟩
      · exact ⟨h.2.1, ht.2⟩
    · intro h
      by_cases htB : B < t
      · exact Or.inl ⟨htB, hBU⟩
      · have hle : t ≤ B := le_of_not_gt htB
        exact Or.inr ⟨hle.trans_lt hBU, h.1, hle.trans_lt hBV⟩
  · refine ⟨min U V, hq0, ?_, ?_, fun t ht => ?_⟩
    · have hB2 : P.Branch2 := hB.resolve_left (fun hh => hBU (by
        dsimp only [B, U]
        linarith [hh.2]))
      have hp : (P.withAccess2 P.p2 ⟨P.hp2_pos, P.hp2_lt⟩).Branch2 := hB2
      have hh := (branch2_iff_thresholds P hΔ P.p2 ⟨P.hp2_pos, P.hp2_lt⟩).mp hp
      exact hqp.trans (lt_min hh.1 hh.2.2)
    · exact (min_le_left _ _).trans (by
        dsimp only [U]
        exact sub_le_self _ (div_nonneg P.a3_pos.le P.hp3_pos.le))
    · rw [branch1_iff_threshold P t ht, branch2_iff_thresholds P hΔ t ht]
      change ((B < t ∧ B < U) ∨ (t < U ∧ P.q2Ind < t ∧ t < V)) ↔
        P.q2Ind < t ∧ t < min U V
      simp only [hBU, and_false, false_or, lt_min_iff]
      tauto

/-- The analytic maximizer attains the maximum of the three-user envelope
slice at the prescribed other two arrival rates. -/
theorem prop1_part4_envelope_slice_maximum {lam2 lam3 : ℝ} (hM2 : inIntM2 lam2 lam3) :
    let tmax := 1 - (Real.sqrt lam2 + Real.sqrt lam3) ^ 2
    ∃ t ∈ Ioo (0 : ℝ) tmax,
      IsGreatest {lam1 : ℝ | (fun i : Fin 3 => ![lam1, lam2, lam3] i) ∈ regionM 3}
        (t * Pmax2 (lam2 / (1 - t)) (lam3 / (1 - t))) := by
  obtain ⟨_, _, t, ht, _, hall⟩ := prop1_part4_maximizer hM2
  exact ⟨t, ht, Pmax2_mem_M3 hM2.1 hM2.2.1 ht.1.le ht.2.le, fun _ h => hall _ h⟩

/-- At an envelope-maximizing first access probability, negative covariance
gives an injection vector outside the envelope. Any stability region
containing the corresponding dominant-system interval contains this vector. -/
theorem prop1_part4_refutation_witness {P : Params3} (hp1 : 0 < P.p1)
    (hB : P.Branch1 ∨ P.Branch2) (S : StationaryQuadrants P) {Stable : Set (Fin 3 → ℝ)}
    (hdom : ∀ lam1 : ℝ, 0 ≤ lam1 → lam1 < S.mu1 → (fun i => ![lam1, P.lam2, P.lam3] i) ∈ Stable)
    (hmax : IsGreatest {lam1 : ℝ | (fun i : Fin 3 => ![lam1, P.lam2, P.lam3] i) ∈ regionM 3}
      P.mu1Ind)
    (hneg : S.covI2I3 < 0) :
    ∃ lam ∈ Stable, lam ∉ regionM 3 := by
  have hgap : P.mu1Ind < S.mu1 := lt_of_not_ge fun h =>
    hneg.not_ge ((prop1_part3_cov_iff_mu1 hp1 hB S).2.mp h)
  have hzero : 0 ≤ P.mu1Ind := by
    have hmem : (fun i : Fin 3 => ![P.mu1Ind, P.lam2, P.lam3] i) ∈ regionM 3 := hmax.1
    exact hmem.1 0
  let lam1 := (P.mu1Ind + S.mu1) / 2
  have hlt : P.mu1Ind < lam1 := by dsimp only [lam1]; linarith
  have hfit : lam1 < S.mu1 := by dsimp only [lam1]; linarith
  exact ⟨_, hdom lam1 (hzero.trans hlt.le) hfit, fun hm => hlt.not_ge (hmax.2 hm)⟩

/-- Sensitivity equivalences on the strict stability interval, and the
service comparison from the cited lower-boundary saturation assumption. -/
theorem prop1_part4_monotonicity_on_strict_interval {P : Params3} (hp1 : 0 < P.p1)
    {hi : ℝ} (mu x rho2 rho3 : ℝ → ℝ)
    (hmu : ∀ t ∈ Ioo P.q2Ind hi, mu t = P.p1 * (1 - P.a2 - P.a3 - x t))
    (hr2 : ∀ t ∈ Ioo P.q2Ind hi, t * rho2 t = P.a2 + x t)
    (hr3 : ∀ t ∈ Ioo P.q2Ind hi, P.p3 * rho3 t = P.a3 + x t) :
    (AntitoneOn mu (Ioo P.q2Ind hi) ↔ MonotoneOn x (Ioo P.q2Ind hi)) ∧
    (MonotoneOn rho3 (Ioo P.q2Ind hi) ↔ MonotoneOn x (Ioo P.q2Ind hi)) ∧
    (MonotoneOn (fun t => t * rho2 t) (Ioo P.q2Ind hi) ↔ MonotoneOn x (Ioo P.q2Ind hi)) ∧
    (MonotoneOn x (Ioo P.q2Ind hi) → Tendsto rho2 (𝓝[>] P.q2Ind) (𝓝 1) →
      ∀ t ∈ Ioo P.q2Ind hi, mu t ≤ P.mu1Ind) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> intro h a ha b hb hab
    · have hh := h ha hb hab
      rw [hmu a ha, hmu b hb] at hh
      nlinarith
    · rw [hmu a ha, hmu b hb]
      nlinarith [h ha hb hab]
  · constructor <;> intro h a ha b hb hab
    · nlinarith [h ha hb hab, hr3 a ha, hr3 b hb, P.hp3_pos]
    · nlinarith [h ha hb hab, hr3 a ha, hr3 b hb, P.hp3_pos]
  · constructor <;> intro h a ha b hb hab
    · linarith [h ha hb hab, hr2 a ha, hr2 b hb]
    · dsimp only
      linarith [h ha hb hab, hr2 a ha, hr2 b hb]
  · intro hmono hsat t ht
    have hlim : Tendsto x (𝓝[>] P.q2Ind) (𝓝 P.xMinusInd) := by
      have hh := (((continuous_id.tendsto P.q2Ind).mono_left nhdsWithin_le_nhds).mul hsat).sub
        (tendsto_const_nhds (x := P.a2))
      have he : P.q2Ind * 1 - P.a2 = P.xMinusInd := by simp [Params3.q2Ind]
      simp only [id_eq] at hh
      rw [he] at hh
      refine hh.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (ht.1.trans ht.2)] with v hv
      linarith [hr2 v hv]
    have he : ∀ᶠ v in 𝓝[>] P.q2Ind, x v ≤ x t := by
      filter_upwards [Ioo_mem_nhdsGT ht.1] with v hv
      exact hmono ⟨hv.1, hv.2.trans ht.2⟩ ht hv.2.le
    rw [hmu t ht, Params3.mu1Ind]
    nlinarith [le_of_tendsto hlim he]

open Lean Elab Command in
run_cmd do
  for n in [``prop1_second_access_strict_branch_interval, ``prop1_part4_envelope_slice_maximum,
      ``prop1_part4_refutation_witness, ``prop1_part4_monotonicity_on_strict_interval] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
