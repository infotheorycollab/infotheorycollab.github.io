import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDependentPrintedQuadrants
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PropN3Threshold
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CitedInputs
import Lean.Util.CollectAxioms

/-! The envelope, refutation and sensitivity clauses of Proposition 1.
For the refutation, the dominant-system lower inclusion must apply to
the designated arrival model. The cited i.i.d. characterization alone
does not supply that premise for temporally dependent arrivals. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Set Filter Topology
open scoped Topology

/-- The scalar maximization printed in Proposition 1(4) has an interior
maximizer, and its value is the maximum of the three-user envelope slice. -/
theorem aloha_dependent_printed_envelope_maximum {lam2 lam3 : ℝ}
    (hM2 : inIntM2 lam2 lam3) :
    let tmax := 1-(Real.sqrt lam2+Real.sqrt lam3)^2
    let F := fun t : ℝ => t * Pmax2 (lam2/(1-t)) (lam3/(1-t))
    0 < tmax ∧ tmax < 1 ∧ ∃ t ∈ Ioo (0 : ℝ) tmax, IsMaxOn F (Icc 0 tmax) t ∧
      IsGreatest {lam1 : ℝ | (fun i : Fin 3 => ![lam1,lam2,lam3] i) ∈ regionM 3} (F t) := by
  obtain ⟨h0,h1,t,ht,hopt,hmax⟩ := prop1_part4_maximizer hM2
  exact ⟨h0,h1,t,ht,isMaxOn_iff.mpr hopt,
    Pmax2_mem_M3 hM2.1 hM2.2.1 ht.1.le ht.2.le, fun _ h => hmax _ h⟩

private theorem dependent_printed_maximizing_service {P : Params3}
    (hM2 : inIntM2 P.lam2 P.lam3)
    (hp : P.p1 ∈ Icc 0 (1-(Real.sqrt P.lam2+Real.sqrt P.lam3)^2))
    (hmax : IsMaxOn
      (fun t : ℝ => t * Pmax2 (P.lam2/(1-t)) (P.lam3/(1-t)))
      (Icc 0 (1-(Real.sqrt P.lam2+Real.sqrt P.lam3)^2)) P.p1) :
    IsGreatest {lam1 : ℝ | (fun i : Fin 3 => ![lam1,P.lam2,P.lam3] i) ∈ regionM 3} P.mu1Ind := by
  let F := fun t : ℝ => t * Pmax2 (P.lam2/(1-t)) (P.lam3/(1-t))
  have hF : F P.p1 = P.mu1Ind := by
    change P.p1 * Pmax2 P.a2 P.a3 = _
    rw [Pmax2_eq_one_sub]
    rfl
  obtain ⟨_,_,t,ht,_,hupper⟩ := prop1_part4_maximizer hM2
  rw [← hF]
  refine ⟨Pmax2_mem_M3 hM2.1 hM2.2.1 hp.1 hp.2, ?_⟩
  intro lam1 hlam1
  exact (hupper lam1 hlam1).trans (isMaxOn_iff.mp hmax t ⟨ht.1.le,ht.2.le⟩)

/-- Refutation at an envelope-maximizing first access probability.
The lower inclusion is for the actual first dominant slice and the
designated arrival family. -/
theorem aloha_dependent_printed_refutation {P : Params3} (L : AlohaDependentPrintedLaw P)
    (hB : P.Branch1 ∨ P.Branch2)
    (hM2 : inIntM2 P.lam2 P.lam3)
    (hp : P.p1 ∈ Ioo 0 (1-(Real.sqrt P.lam2+Real.sqrt P.lam3)^2))
    (hmax : IsMaxOn
      (fun t : ℝ => t * Pmax2 (P.lam2/(1-t)) (P.lam3/(1-t)))
      (Icc 0 (1-(Real.sqrt P.lam2+Real.sqrt P.lam3)^2)) P.p1)
    (hneg : L.quadrants.covI2I3 < 0)
    (Λ : (Fin 3 → ℝ) → Set (Fin 3 → ℝ)) (R₁ : Set (Fin 3 → ℝ))
    (hLower : R₁ ⊆ Λ ![P.p1,P.p2,P.p3])
    (hR₁ : ∀ lam1 : ℝ, 0 ≤ lam1 → lam1 < L.quadrants.mu1 →
      ![lam1,P.lam2,P.lam3] ∈ R₁) :
    (∃ lam ∈ Λ ![P.p1,P.p2,P.p3], lam ∉ regionM 3) ∧
    closure (⋃ (p : Fin 3 → ℝ) (_ : ∀ i, 0 ≤ p i ∧ p i ≤ 1), Λ p) ≠ regionM 3 := by
  have hGreat := dependent_printed_maximizing_service hM2 ⟨hp.1.le,hp.2.le⟩ hmax
  obtain ⟨lam,hLam,hOutside⟩ := prop1_part4_refutation_witness hp.1 hB L.quadrants
    (fun lam1 h0 h1 => hLower (hR₁ lam1 h0 h1)) hGreat hneg
  have hP : ∀ i : Fin 3, 0 ≤ ![P.p1,P.p2,P.p3] i ∧ ![P.p1,P.p2,P.p3] i ≤ 1 := by
    intro i
    fin_cases i
    · exact ⟨P.hp1_nonneg,P.hp1_lt.le⟩
    · exact ⟨P.hp2_pos.le,P.hp2_lt.le⟩
    · exact ⟨P.hp3_pos.le,P.hp3_lt.le⟩
  have hS : lam ∈ closure (⋃ (p : Fin 3 → ℝ) (_ : ∀ i, 0 ≤ p i ∧ p i ≤ 1), Λ p) :=
    subset_closure (mem_iUnion_of_mem ![P.p1,P.p2,P.p3] (mem_iUnion_of_mem hP hLam))
  exact ⟨⟨lam,hLam,hOutside⟩, fun he => hOutside (he ▸ hS)⟩

/-- Specialization to an applicable cited dominant-system certificate.
The membership premise identifies its abstract first dominant region
with the actual stationary service slice used in the comparison. -/
theorem aloha_dependent_printed_refutation_of_cited_dominance {P : Params3}
    (L : AlohaDependentPrintedLaw P) (hB : P.Branch1 ∨ P.Branch2)
    (hM2 : inIntM2 P.lam2 P.lam3)
    (hp : P.p1 ∈ Ioo 0 (1-(Real.sqrt P.lam2+Real.sqrt P.lam3)^2))
    (hmax : IsMaxOn
      (fun t : ℝ => t * Pmax2 (P.lam2/(1-t)) (P.lam3/(1-t)))
      (Icc 0 (1-(Real.sqrt P.lam2+Real.sqrt P.lam3)^2)) P.p1)
    (hneg : L.quadrants.covI2I3 < 0)
    (Dom : SzpankowskiDominanceInput 3)
    (hR₁ : ∀ lam1 : ℝ, 0 ≤ lam1 → lam1 < L.quadrants.mu1 →
      ![lam1,P.lam2,P.lam3] ∈ Dom.R_dom 0 ![P.p1,P.p2,P.p3]) :
    regionSALOHA Dom ≠ regionM 3 := by
  have hP : ∀ i : Fin 3, 0 ≤ ![P.p1,P.p2,P.p3] i ∧ ![P.p1,P.p2,P.p3] i ≤ 1 := by
    intro i
    fin_cases i
    · exact ⟨P.hp1_nonneg,P.hp1_lt.le⟩
    · exact ⟨P.hp2_pos.le,P.hp2_lt.le⟩
    · exact ⟨P.hp3_pos.le,P.hp3_lt.le⟩
  exact (aloha_dependent_printed_refutation L hB hM2 hp hmax hneg Dom.Lambda
    (Dom.R_dom 0 ![P.p1,P.p2,P.p3]) (fun _ hl => Dom.szpankowski_lower _ hP (mem_iUnion_of_mem 0 hl))
    hR₁).2

/-- Proposition 1(4), sensitivity clause, for a family of actual
stationary laws throughout the strict branches. The lower access
endpoint is `q₂`. The one-sided saturation limit is explicit. -/
theorem aloha_dependent_printed_access_sensitivity {P : Params3}
    (L : AlohaDependentPrintedLaw P) (hB : P.Branch1 ∨ P.Branch2) (hp1 : 0 < P.p1)
    (family : ∀ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1),
      ((P.withAccess2 t ht).Branch1 ∨ (P.withAccess2 t ht).Branch2) →
        AlohaDependentPrintedLaw (P.withAccess2 t ht)) :
    ∃ (hi : ℝ) (hq0 : 0 < P.q2Ind) (hhi : hi ≤ 1)
      (hinterval : ∀ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1),
        ((P.withAccess2 t ht).Branch1 ∨ (P.withAccess2 t ht).Branch2) ↔ t ∈ Ioo P.q2Ind hi),
      P.q2Ind < hi ∧ ∃ mu x rho2 rho3 : ℝ → ℝ,
      (∀ t (ht : t ∈ Ioo P.q2Ind hi),
        let ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hq0.trans ht.1, ht.2.trans_le hhi⟩
        let S := (family t ht' ((hinterval t ht').mpr ht)).quadrants
        mu t = S.mu1 ∧ x t = S.xColl ∧ rho2 t = S.rho2 ∧ rho3 t = S.rho3) ∧
      (AntitoneOn mu (Ioo P.q2Ind hi) ↔ MonotoneOn x (Ioo P.q2Ind hi)) ∧
      (MonotoneOn rho3 (Ioo P.q2Ind hi) ↔ MonotoneOn x (Ioo P.q2Ind hi)) ∧
      (MonotoneOn (fun t => t * rho2 t) (Ioo P.q2Ind hi) ↔ MonotoneOn x (Ioo P.q2Ind hi)) ∧
      (MonotoneOn x (Ioo P.q2Ind hi) → Tendsto rho2 (𝓝[>] P.q2Ind) (𝓝 1) →
        ∀ t ∈ Ioo P.q2Ind hi, mu t ≤ P.mu1Ind) := by
  classical
  obtain ⟨hi,hq0,hqhi,hhi,hinterval⟩ := prop1_second_access_strict_branch_interval hB L.quadrants
  let D := Ioo P.q2Ind hi
  let hAccess (t : ℝ) (ht : t ∈ D) : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨hq0.trans ht.1, ht.2.trans_le hhi⟩
  let S (t : ℝ) (ht : t ∈ D) : StationaryQuadrants (P.withAccess2 t (hAccess t ht)) :=
    (family t (hAccess t ht) ((hinterval t (hAccess t ht)).mpr ht)).quadrants
  let mu (t : ℝ) : ℝ := if ht : t ∈ D then (S t ht).mu1 else 0
  let x (t : ℝ) : ℝ := if ht : t ∈ D then (S t ht).xColl else 0
  let rho2 (t : ℝ) : ℝ := if ht : t ∈ D then (S t ht).rho2 else 0
  let rho3 (t : ℝ) : ℝ := if ht : t ∈ D then (S t ht).rho3 else 0
  have hmatch (t : ℝ) (ht : t ∈ D) :
      mu t = (S t ht).mu1 ∧ x t = (S t ht).xColl ∧
        rho2 t = (S t ht).rho2 ∧ rho3 t = (S t ht).rho3 := by
    simp [mu,x,rho2,rho3,ht]
  have hμ (t : ℝ) (ht : t ∈ D) : mu t = P.p1*(1-P.a2-P.a3-x t) := by
    rw [(hmatch t ht).1,(hmatch t ht).2.1]
    exact (prop1_part1 (S t ht)).2.2.2.1
  have h2 (t : ℝ) (ht : t ∈ D) : t * rho2 t = P.a2 + x t := by
    rw [(hmatch t ht).2.2.1,(hmatch t ht).2.1]
    have h := (prop1_part1 (S t ht)).1
    change P.a2 = t*(S t ht).rho2-(S t ht).xColl at h
    linarith only [h]
  have h3 (t : ℝ) (ht : t ∈ D) : P.p3 * rho3 t = P.a3 + x t := by
    rw [(hmatch t ht).2.2.2,(hmatch t ht).2.1]
    have h := (prop1_part1 (S t ht)).2.1
    change P.a3 = P.p3*(S t ht).rho3-(S t ht).xColl at h
    linarith only [h]
  exact ⟨hi,hq0,hhi,hinterval,hqhi,mu,x,rho2,rho3,hmatch,
    prop1_part4_monotonicity_on_strict_interval hp1 mu x rho2 rho3 hμ h2 h3⟩

open Lean Elab Command in
run_cmd do
  for n in [``aloha_dependent_printed_envelope_maximum, ``aloha_dependent_printed_refutation,
      ``aloha_dependent_printed_refutation_of_cited_dominance, ``aloha_dependent_printed_access_sensitivity] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
