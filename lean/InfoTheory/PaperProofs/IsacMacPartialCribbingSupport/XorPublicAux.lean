import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorPublicProof
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Known.Operational EntropyChain CondDist DialogueEnt GeneralChannel Dialogue Record Packing Strategy
open scoped Classical

namespace Xor

theorem llloy_sample_nonempty {k : ℕ} (L : LlloyLaw general k) : Nonempty L.Sample := by
  by_contra h
  haveI : IsEmpty L.Sample := not_nonempty_iff.mp h
  have h1 := L.joint.sum_one
  simp at h1

/-- Marginal of `(u, u₁, u₂, k₁, k₂, a₁, a₂)` under `L.joint` for arbitrary `k`. -/
theorem llloy_map_uk_s {k : ℕ} (L : LlloyLaw general k)
    (u : Fin L.nU) (u₁ : Fin L.nU₁) (u₂ : Fin L.nU₂)
    (k₁ : Strat general.Z₁ general.X₁ k) (k₂ : Strat general.Z₂ general.X₂ k)
    (a₁ a₂ : Fin k → Bool) :
    (L.joint.map (fun ω => (L.u ω, L.u₁ ω, L.u₂ ω, L.k₁ ω, L.k₂ ω,
      (fun i => (L.s ω i).1), (fun i => (L.s ω i).2)))).pmf (u, u₁, u₂, k₁, k₂, a₁, a₂) =
    L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
    (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ *
    (Bridge.iidDist fair k).pmf a₁ * (Bridge.iidDist fair k).pmf a₂ := by
  let t0 := xorTraj a₁ a₂ (xorFlow L (u, u₁, u₂) a₁ a₂ k₁ k₂)
  simp only [ProbDist.map, LlloyLaw.joint, LlloyLaw.Sample, LlloyLaw.u, LlloyLaw.u₁, LlloyLaw.u₂,
    LlloyLaw.k₁, LlloyLaw.k₂, LlloyLaw.traj, LlloyLaw.s, LlloyLaw.z₁, LlloyLaw.z₂,
    LlloyLaw.v₁c, LlloyLaw.v₁p, LlloyLaw.v₂c, LlloyLaw.v₂p]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single u₁]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single u₂]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single k₁]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single k₂]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single t0]
            · rw [Fintype.sum_prod_type]
              have ht0 : (u, u₁, u₂, k₁, k₂, (fun i => (t0.1 i).1), (fun i => (t0.1 i).2)) =
                  (u, u₁, u₂, k₁, k₂, a₁, a₂) := rfl
              simp only [ht0, ↓reduceIte, Prod.mk.eta, ← mul_sum, ProbDist.sum_one, mul_one]
              rw [xor_trajDist_pmf L (u, u₁, u₂) k₁ k₂ t0]
              have ht0' : t0 = xorTraj (fun i => (t0.1 i).1) (fun i => (t0.1 i).2)
                  (xorFlow L (u, u₁, u₂) (fun i => (t0.1 i).1) (fun i => (t0.1 i).2) k₁ k₂) := rfl
              rw [if_pos ht0']; dsimp only [t0, xorTraj]; ring
            · intro t _ hne
              refine Finset.sum_eq_zero fun v _ => ?_
              by_cases hc : (u, u₁, u₂, k₁, k₂, fun i => (t.1 i).1, fun i => (t.1 i).2) =
                  (u, u₁, u₂, k₁, k₂, a₁, a₂)
              · simp only [hc, ↓reduceIte]
                simp only [Prod.mk.injEq] at hc
                rw [xor_trajDist_pmf L (u, u₁, u₂) k₁ k₂ t]
                have hne' : t ≠ xorTraj (fun i => (t.1 i).1) (fun i => (t.1 i).2)
                    (xorFlow L (u, u₁, u₂) (fun i => (t.1 i).1) (fun i => (t.1 i).2) k₁ k₂) := by
                  rw [hc.2.2.2.2.2.1, hc.2.2.2.2.2.2]; exact hne
                simp only [hne', ↓reduceIte]; ring
              · simp [hc]
            · intro h; exact absurd (mem_univ t0) h
          · intro k₂' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (mem_univ k₂) h
        · intro k₁' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (mem_univ k₁) h
      · intro u₂' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (mem_univ u₂) h
    · intro u₁' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (mem_univ u₁) h
  · intro u' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (mem_univ u) h

/-- Conditional independence `a₂ ⊥ u₁ | (u, u₂, k₂)` for arbitrary `k`. -/
theorem llloy_a2_indep_u1 {k : ℕ} (L : LlloyLaw general k) :
    cmi L.joint L.u₁ (fun ω i => (L.s ω i).2) (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω)) = 0 := by
  apply cmi_zero_of_factor
  intro u₁ a₂ ⟨u, u₂, k₂⟩
  have h1 : ∀ u₁ a₂, (L.joint.map (fun ω => (L.u₁ ω, (fun i => (L.s ω i).2), L.u ω, L.u₂ ω, L.k₂ ω))).pmf (u₁, a₂, u, u₂, k₂) =
      L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ * (L.pK₂ (u, u₂)).pmf k₂ * (Bridge.iidDist fair k).pmf a₂ := by
    intro u₁ a₂
    have hs : (L.joint.map (fun ω => (L.u₁ ω, (fun i => (L.s ω i).2), L.u ω, L.u₂ ω, L.k₂ ω))).pmf (u₁, a₂, u, u₂, k₂) =
        ∑ k₁', ∑ a₁', (L.joint.map (fun ω => (L.u ω, L.u₁ ω, L.u₂ ω, L.k₁ ω, L.k₂ ω,
          (fun i => (L.s ω i).1), (fun i => (L.s ω i).2)))).pmf (u, u₁, u₂, k₁', k₂, a₁', a₂) := by
      simp only [ProbDist.map]
      symm
      calc
        ∑ k₁', ∑ a₁', ∑ ω, _ = ∑ k₁', ∑ ω, ∑ a₁', _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ ω, ∑ k₁', ∑ a₁', _ := Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.sum_eq_single (L.k₁ ω)]
          · rw [Finset.sum_eq_single (fun i => (L.s ω i).1)]
            · by_cases h : (L.u₁ ω, (fun i => (L.s ω i).2), L.u ω, L.u₂ ω, L.k₂ ω) = (u₁, a₂, u, u₂, k₂)
              · simp only [Prod.mk.injEq] at h; simp [h]
              · have h' : (L.u ω, L.u₁ ω, L.u₂ ω, L.k₁ ω, L.k₂ ω, (fun i => (L.s ω i).1), (fun i => (L.s ω i).2)) ≠
                    (u, u₁, u₂, L.k₁ ω, k₂, (fun i => (L.s ω i).1), a₂) := by
                  intro heq; apply h; simp only [Prod.mk.injEq] at heq; simp [heq]
                simp [h, h']
            · intro a₁' _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (mem_univ _) h
          · intro k₁' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro h; exact absurd (mem_univ _) h
    rw [hs]
    simp_rw [llloy_map_uk_s L u u₁ u₂]
    have hinner : ∀ k₁', ∑ a₁' : Fin k → Bool,
        L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
        (L.pK₁ (u, u₁)).pmf k₁' * (L.pK₂ (u, u₂)).pmf k₂ *
        (Bridge.iidDist fair k).pmf a₁' * (Bridge.iidDist fair k).pmf a₂ =
        L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
        (L.pK₁ (u, u₁)).pmf k₁' * (L.pK₂ (u, u₂)).pmf k₂ * (Bridge.iidDist fair k).pmf a₂ := by
      intro k₁'
      calc
        _ = (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
            (L.pK₁ (u, u₁)).pmf k₁' * (L.pK₂ (u, u₂)).pmf k₂ * (Bridge.iidDist fair k).pmf a₂) *
            ∑ a₁' : Fin k → Bool, (Bridge.iidDist fair k).pmf a₁' := by
            rw [mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [ProbDist.sum_one, mul_one]
    simp_rw [hinner]
    calc
      _ = (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
          (L.pK₂ (u, u₂)).pmf k₂ * (Bridge.iidDist fair k).pmf a₂) *
          ∑ k₁', (L.pK₁ (u, u₁)).pmf k₁' := by
          rw [mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [ProbDist.sum_one, mul_one]
  have h2 : (L.joint.map (fun ω => (L.u₁ ω, L.u ω, L.u₂ ω, L.k₂ ω))).pmf (u₁, u, u₂, k₂) =
      L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ * (L.pK₂ (u, u₂)).pmf k₂ := by
    have hs : (L.joint.map (fun ω => (L.u₁ ω, L.u ω, L.u₂ ω, L.k₂ ω))).pmf (u₁, u, u₂, k₂) =
        ∑ a₂', (L.joint.map (fun ω => (L.u₁ ω, (fun i => (L.s ω i).2), L.u ω, L.u₂ ω, L.k₂ ω))).pmf (u₁, a₂', u, u₂, k₂) := by
      simp only [ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (fun i => (L.s ω i).2)]
      · simp
      · intro a₂' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun heq => by
          rcases Prod.mk.inj heq with ⟨_, heq2⟩; rcases Prod.mk.inj heq2 with ⟨heq3, _⟩; exact False.elim (hne heq3.symm)
      · intro h; exact absurd (mem_univ _) h
    rw [hs]; refine (Finset.sum_congr rfl fun a₂' _ => h1 u₁ a₂').trans ?_
    rw [← mul_sum, ProbDist.sum_one, mul_one]
  have h3 : ∀ a₂, (L.joint.map (fun ω => ((fun i => (L.s ω i).2), L.u ω, L.u₂ ω, L.k₂ ω))).pmf (a₂, u, u₂, k₂) =
      L.pU.pmf u * (L.pU₂ u).pmf u₂ * (L.pK₂ (u, u₂)).pmf k₂ * (Bridge.iidDist fair k).pmf a₂ := by
    intro a₂
    have hs : (L.joint.map (fun ω => ((fun i => (L.s ω i).2), L.u ω, L.u₂ ω, L.k₂ ω))).pmf (a₂, u, u₂, k₂) =
        ∑ u₁', (L.joint.map (fun ω => (L.u₁ ω, (fun i => (L.s ω i).2), L.u ω, L.u₂ ω, L.k₂ ω))).pmf (u₁', a₂, u, u₂, k₂) := by
      simp only [ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (L.u₁ ω)]
      · simp
      · intro u₁' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun heq => by
          rcases Prod.mk.inj heq with ⟨heq1, _⟩; exact False.elim (hne heq1.symm)
      · intro h; exact absurd (mem_univ _) h
    rw [hs]; refine (Finset.sum_congr rfl fun u₁' _ => h1 u₁' a₂).trans ?_
    calc
      _ = (L.pU.pmf u * (L.pU₂ u).pmf u₂ * (L.pK₂ (u, u₂)).pmf k₂ * (Bridge.iidDist fair k).pmf a₂) *
          ∑ u₁', (L.pU₁ u).pmf u₁' := by
          rw [mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [ProbDist.sum_one, mul_one]
  have h4 : (L.joint.map (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω))).pmf (u, u₂, k₂) =
      L.pU.pmf u * (L.pU₂ u).pmf u₂ * (L.pK₂ (u, u₂)).pmf k₂ := by
    have hs : (L.joint.map (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω))).pmf (u, u₂, k₂) =
        ∑ a₂', (L.joint.map (fun ω => ((fun i => (L.s ω i).2), L.u ω, L.u₂ ω, L.k₂ ω))).pmf (a₂', u, u₂, k₂) := by
      simp only [ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (fun i => (L.s ω i).2)]
      · simp
      · intro a₂' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun heq => by
          rcases Prod.mk.inj heq with ⟨heq1, _⟩; exact False.elim (hne heq1.symm)
      · intro h; exact absurd (mem_univ _) h
    rw [hs]; refine (Finset.sum_congr rfl fun a₂' _ => h3 a₂').trans ?_
    rw [← mul_sum, ProbDist.sum_one, mul_one]
  rw [h1 u₁ a₂, h2, h3 a₂, h4]; ring

/-- Symmetric conditional independence `a₁ ⊥ u₂ | (u, u₁, k₁)` for arbitrary `k`. -/
theorem llloy_a1_indep_u2 {k : ℕ} (L : LlloyLaw general k) :
    cmi L.joint L.u₂ (fun ω i => (L.s ω i).1) (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω)) = 0 := by
  apply cmi_zero_of_factor
  intro u₂ a₁ ⟨u, u₁, k₁⟩
  have h1 : ∀ u₂ a₁, (L.joint.map (fun ω => (L.u₂ ω, (fun i => (L.s ω i).1), L.u ω, L.u₁ ω, L.k₁ ω))).pmf (u₂, a₁, u, u₁, k₁) =
      L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ * (L.pK₁ (u, u₁)).pmf k₁ * (Bridge.iidDist fair k).pmf a₁ := by
    intro u₂ a₁
    have hs : (L.joint.map (fun ω => (L.u₂ ω, (fun i => (L.s ω i).1), L.u ω, L.u₁ ω, L.k₁ ω))).pmf (u₂, a₁, u, u₁, k₁) =
        ∑ k₂', ∑ a₂', (L.joint.map (fun ω => (L.u ω, L.u₁ ω, L.u₂ ω, L.k₁ ω, L.k₂ ω,
          (fun i => (L.s ω i).1), (fun i => (L.s ω i).2)))).pmf (u, u₁, u₂, k₁, k₂', a₁, a₂') := by
      simp only [ProbDist.map]
      symm
      calc
        ∑ k₂', ∑ a₂', ∑ ω, _ = ∑ k₂', ∑ ω, ∑ a₂', _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ ω, ∑ k₂', ∑ a₂', _ := Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.sum_eq_single (L.k₂ ω)]
          · rw [Finset.sum_eq_single (fun i => (L.s ω i).2)]
            · by_cases h : (L.u₂ ω, (fun i => (L.s ω i).1), L.u ω, L.u₁ ω, L.k₁ ω) = (u₂, a₁, u, u₁, k₁)
              · simp only [Prod.mk.injEq] at h; simp [h]
              · have h' : (L.u ω, L.u₁ ω, L.u₂ ω, L.k₁ ω, L.k₂ ω, (fun i => (L.s ω i).1), (fun i => (L.s ω i).2)) ≠
                    (u, u₁, u₂, k₁, L.k₂ ω, a₁, (fun i => (L.s ω i).2)) := by
                  intro heq; apply h; simp only [Prod.mk.injEq] at heq; simp [heq]
                simp [h, h']
            · intro a₂' _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (mem_univ _) h
          · intro k₂' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro h; exact absurd (mem_univ _) h
    rw [hs]
    simp_rw [llloy_map_uk_s L u u₁ u₂, ← mul_sum, ProbDist.sum_one, mul_one]
    calc
      _ = (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
          (L.pK₁ (u, u₁)).pmf k₁ * (Bridge.iidDist fair k).pmf a₁) *
          ∑ k₂', (L.pK₂ (u, u₂)).pmf k₂' := by
          rw [mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [ProbDist.sum_one, mul_one]
  have h2 : (L.joint.map (fun ω => (L.u₂ ω, L.u ω, L.u₁ ω, L.k₁ ω))).pmf (u₂, u, u₁, k₁) =
      L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ * (L.pK₁ (u, u₁)).pmf k₁ := by
    have hs : (L.joint.map (fun ω => (L.u₂ ω, L.u ω, L.u₁ ω, L.k₁ ω))).pmf (u₂, u, u₁, k₁) =
        ∑ a₁', (L.joint.map (fun ω => (L.u₂ ω, (fun i => (L.s ω i).1), L.u ω, L.u₁ ω, L.k₁ ω))).pmf (u₂, a₁', u, u₁, k₁) := by
      simp only [ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (fun i => (L.s ω i).1)]
      · simp
      · intro a₁' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun heq => by
          rcases Prod.mk.inj heq with ⟨_, heq2⟩; rcases Prod.mk.inj heq2 with ⟨heq3, _⟩; exact False.elim (hne heq3.symm)
      · intro h; exact absurd (mem_univ _) h
    rw [hs]; refine (Finset.sum_congr rfl fun a₁' _ => h1 u₂ a₁').trans ?_
    rw [← mul_sum, ProbDist.sum_one, mul_one]
  have h3 : ∀ a₁, (L.joint.map (fun ω => ((fun i => (L.s ω i).1), L.u ω, L.u₁ ω, L.k₁ ω))).pmf (a₁, u, u₁, k₁) =
      L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pK₁ (u, u₁)).pmf k₁ * (Bridge.iidDist fair k).pmf a₁ := by
    intro a₁
    have hs : (L.joint.map (fun ω => ((fun i => (L.s ω i).1), L.u ω, L.u₁ ω, L.k₁ ω))).pmf (a₁, u, u₁, k₁) =
        ∑ u₂', (L.joint.map (fun ω => (L.u₂ ω, (fun i => (L.s ω i).1), L.u ω, L.u₁ ω, L.k₁ ω))).pmf (u₂', a₁, u, u₁, k₁) := by
      simp only [ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (L.u₂ ω)]
      · simp
      · intro u₂' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun heq => by
          rcases Prod.mk.inj heq with ⟨heq1, _⟩; exact False.elim (hne heq1.symm)
      · intro h; exact absurd (mem_univ _) h
    rw [hs]; refine (Finset.sum_congr rfl fun u₂' _ => h1 u₂' a₁).trans ?_
    calc
      _ = (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pK₁ (u, u₁)).pmf k₁ * (Bridge.iidDist fair k).pmf a₁) *
          ∑ u₂', (L.pU₂ u).pmf u₂' := by
          rw [mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [ProbDist.sum_one, mul_one]
  have h4 : (L.joint.map (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω))).pmf (u, u₁, k₁) =
      L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pK₁ (u, u₁)).pmf k₁ := by
    have hs : (L.joint.map (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω))).pmf (u, u₁, k₁) =
        ∑ a₁', (L.joint.map (fun ω => ((fun i => (L.s ω i).1), L.u ω, L.u₁ ω, L.k₁ ω))).pmf (a₁', u, u₁, k₁) := by
      simp only [ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (fun i => (L.s ω i).1)]
      · simp
      · intro a₁' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun heq => by
          rcases Prod.mk.inj heq with ⟨heq1, _⟩; exact False.elim (hne heq1.symm)
      · intro h; exact absurd (mem_univ _) h
    rw [hs]; refine (Finset.sum_congr rfl fun a₁' _ => h3 a₁').trans ?_
    rw [← mul_sum, ProbDist.sum_one, mul_one]
  rw [h1 u₂ a₁, h2, h3 a₁, h4]; ring

/-- On the binary XOR-AND superchannel, `I(K₁, K₂; Y^k, S^k) = H(Y^k | S^k)`. -/
theorem llloy_mi_output_eq_condEnt {k : ℕ} (L : LlloyLaw general k) :
    mi L.joint (fun ω => (L.k₁ ω, L.k₂ ω)) L.yCSI = condEnt L.joint L.y L.s := by
  letI : Nonempty L.Sample := llloy_sample_nonempty L
  let ω₀ := Classical.arbitrary L.Sample
  rw [mi_unfold, condEnt]
  have hdet : shannonEntropy (L.joint.map (fun ω => ((L.k₁ ω, L.k₂ ω), L.yCSI ω))) =
      shannonEntropy (L.joint.map (fun ω => ((L.k₁ ω, L.k₂ ω), L.s ω))) := by
    have hsupp : L.joint.map (fun ω => ((L.k₁ ω, L.k₂ ω), L.yCSI ω)) =
        (L.joint.map (fun ω => ((L.k₁ ω, L.k₂ ω), L.s ω))).map
          (fun ks => (ks.1, (outY k (xorFlow L (L.f₀ ω₀) (fun i => (ks.2 i).1) (fun i => (ks.2 i).2) ks.1.1 ks.1.2), ks.2))) := by
      rw [map_comp]
      refine map_congr_pmf _ _ _ fun ω hp => ?_
      have hflow_indep : ∀ f₁ f₂,
          xorFlow L f₁ (fun i => (L.s ω i).1) (fun i => (L.s ω i).2) (L.k₁ ω) (L.k₂ ω) =
          xorFlow L f₂ (fun i => (L.s ω i).1) (fun i => (L.s ω i).2) (L.k₁ ω) (L.k₂ ω) := by
        intro f₁ f₂
        unfold xorFlow
        have hrec : ∀ m h,
            (xorCausalPair L f₁).duplex.flow (fun i => (L.s ω i).1, L.k₁ ω) (fun i => (L.s ω i).2, L.k₂ ω) m h =
            (xorCausalPair L f₂).duplex.flow (fun i => (L.s ω i).1, L.k₁ ω) (fun i => (L.s ω i).2, L.k₂ ω) m h := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ih => intro h; simp only [Duplex.flow, CausalPair.duplex, xorCausalPair]
        exact congrArg List.reverse (hrec k [])
      have hy := (llloy_pos_traj hp).1
      rw [hflow_indep (L.f₀ ω) (L.f₀ ω₀)] at hy
      exact Prod.ext rfl (Prod.ext hy rfl)
    rw [hsupp]
    exact shannonEntropy_map_inj (L.joint.map (fun ω => ((L.k₁ ω, L.k₂ ω), L.s ω)))
      (f := fun ks => (ks.1, (outY k (xorFlow L (L.f₀ ω₀) (fun i => (ks.2 i).1) (fun i => (ks.2 i).2) ks.1.1 ks.1.2), ks.2)))
      (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2)
  have hind : L.joint.map (fun ω => ((L.k₁ ω, L.k₂ ω), L.s ω)) =
      (L.joint.map (fun ω => (L.k₁ ω, L.k₂ ω))).prod (L.joint.map L.s) := by
    have hs_pmf : ∀ s : Fin k → Bool × Bool,
        (L.joint.map L.s).pmf s = (Bridge.iidDist fair k).pmf (fun i => (s i).1) * (Bridge.iidDist fair k).pmf (fun i => (s i).2) := by
      intro s
      have hsum : (L.joint.map L.s).pmf s =
          ∑ u, ∑ u₁, ∑ u₂, ∑ k₁, ∑ k₂,
            (L.joint.map (fun ω => (L.u ω, L.u₁ ω, L.u₂ ω, L.k₁ ω, L.k₂ ω,
              (fun i => (L.s ω i).1), (fun i => (L.s ω i).2)))).pmf
              (u, u₁, u₂, k₁, k₂, (fun i => (s i).1), (fun i => (s i).2)) := by
        simp only [ProbDist.map]
        symm
        calc
          ∑ u, ∑ u₁, ∑ u₂, ∑ k₁, ∑ k₂, ∑ ω, _
            = ∑ u, ∑ u₁, ∑ u₂, ∑ k₁, ∑ ω, ∑ k₂, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ u, ∑ u₁, ∑ u₂, ∑ ω, ∑ k₁, ∑ k₂, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ u, ∑ u₁, ∑ ω, ∑ u₂, ∑ k₁, ∑ k₂, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ u, ∑ ω, ∑ u₁, ∑ u₂, ∑ k₁, ∑ k₂, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ ω, ∑ u, ∑ u₁, ∑ u₂, ∑ k₁, ∑ k₂, _ := Finset.sum_comm
          _ = _ := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [Finset.sum_eq_single (L.u ω)]
            · rw [Finset.sum_eq_single (L.u₁ ω)]
              · rw [Finset.sum_eq_single (L.u₂ ω)]
                · rw [Finset.sum_eq_single (L.k₁ ω)]
                  · rw [Finset.sum_eq_single (L.k₂ ω)]
                    · by_cases h : L.s ω = s
                      · have h' : (L.u ω, L.u₁ ω, L.u₂ ω, L.k₁ ω, L.k₂ ω, fun i => (L.s ω i).1, fun i => (L.s ω i).2) =
                            (L.u ω, L.u₁ ω, L.u₂ ω, L.k₁ ω, L.k₂ ω, fun i => (s i).1, fun i => (s i).2) := by
                          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))))
                          · funext i; exact congrArg Prod.fst (congrFun h i)
                          · funext i; exact congrArg Prod.snd (congrFun h i)
                        rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn => absurd h' hn,
                            (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn => absurd h hn]
                      · have h' : (L.u ω, L.u₁ ω, L.u₂ ω, L.k₁ ω, L.k₂ ω, (fun i => (L.s ω i).1), (fun i => (L.s ω i).2)) ≠
                            (L.u ω, L.u₁ ω, L.u₂ ω, L.k₁ ω, L.k₂ ω, (fun i => (s i).1), (fun i => (s i).2)) := by
                          intro heq; apply h; simp only [Prod.mk.injEq] at heq
                          funext i; exact Prod.ext (congrFun heq.2.2.2.2.2.1 i) (congrFun heq.2.2.2.2.2.2 i)
                        simp [h, h']
                    · intro k₂ _ hne; simp [Ne.symm hne]
                    · intro h; exact absurd (mem_univ _) h
                  · intro k₁ _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
                  · intro h; exact absurd (mem_univ _) h
                · intro u₂ _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
                · intro h; exact absurd (mem_univ _) h
              · intro u₁ _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                  Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
              · intro h; exact absurd (mem_univ _) h
            · intro u _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
            · intro h; exact absurd (mem_univ _) h
      rw [hsum]
      simp_rw [llloy_map_uk_s L]
      have hfactor : ∀ u u₁ u₂ k₁,
          ∑ k₂, L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
            (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ *
            (Bridge.iidDist fair k).pmf (fun i => (s i).1) * (Bridge.iidDist fair k).pmf (fun i => (s i).2) =
          L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ * (L.pK₁ (u, u₁)).pmf k₁ *
            ((Bridge.iidDist fair k).pmf (fun i => (s i).1) * (Bridge.iidDist fair k).pmf (fun i => (s i).2)) := by
        intro u u₁ u₂ k₁
        calc
          _ = (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ * (L.pK₁ (u, u₁)).pmf k₁ *
              ((Bridge.iidDist fair k).pmf (fun i => (s i).1) * (Bridge.iidDist fair k).pmf (fun i => (s i).2))) *
              ∑ k₂, (L.pK₂ (u, u₂)).pmf k₂ := by
              rw [mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [ProbDist.sum_one, mul_one]
      simp only [hfactor, ← sum_mul, ← mul_sum, ProbDist.sum_one, mul_one, one_mul]
    apply probDist_eq_of_pmf; rintro ⟨⟨k₁, k₂⟩, s⟩
    simp only [ProbDist.prod]
    rw [hs_pmf s]
    have hks : (L.joint.map (fun ω => ((L.k₁ ω, L.k₂ ω), L.s ω))).pmf ((k₁, k₂), s) =
        ∑ u, ∑ u₁, ∑ u₂,
          (L.joint.map (fun ω => (L.u ω, L.u₁ ω, L.u₂ ω, L.k₁ ω, L.k₂ ω,
            (fun i => (L.s ω i).1), (fun i => (L.s ω i).2)))).pmf
            (u, u₁, u₂, k₁, k₂, (fun i => (s i).1), (fun i => (s i).2)) := by
      simp only [ProbDist.map]
      symm
      calc
        ∑ u, ∑ u₁, ∑ u₂, ∑ ω, _
          = ∑ u, ∑ u₁, ∑ ω, ∑ u₂, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u, ∑ ω, ∑ u₁, ∑ u₂, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ ω, ∑ u, ∑ u₁, ∑ u₂, _ := Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.sum_eq_single (L.u ω)]
          · rw [Finset.sum_eq_single (L.u₁ ω)]
            · rw [Finset.sum_eq_single (L.u₂ ω)]
              · by_cases h : ((L.k₁ ω, L.k₂ ω), L.s ω) = ((k₁, k₂), s)
                · simp only [Prod.mk.injEq] at h; simp [h]
                · have h' : (L.u ω, L.u₁ ω, L.u₂ ω, L.k₁ ω, L.k₂ ω, (fun i => (L.s ω i).1), (fun i => (L.s ω i).2)) ≠
                      (L.u ω, L.u₁ ω, L.u₂ ω, k₁, k₂, (fun i => (s i).1), (fun i => (s i).2)) := by
                    intro heq; apply h; simp only [Prod.mk.injEq] at heq
                    refine Prod.ext (Prod.ext heq.2.2.2.1 heq.2.2.2.2.1) ?_
                    funext i; exact Prod.ext (congrFun heq.2.2.2.2.2.1 i) (congrFun heq.2.2.2.2.2.2 i)
                  simp [h, h']
              · intro u₂ _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (mem_univ _) h
            · intro u₁ _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
            · intro h; exact absurd (mem_univ _) h
          · intro u _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro h; exact absurd (mem_univ _) h
    have hk : (L.joint.map (fun ω => (L.k₁ ω, L.k₂ ω))).pmf (k₁, k₂) =
        ∑ u, ∑ u₁, ∑ u₂,
          L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
          (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ := by
      have hs : (L.joint.map (fun ω => (L.k₁ ω, L.k₂ ω))).pmf (k₁, k₂) =
          ∑ a₁, ∑ a₂, ∑ u, ∑ u₁, ∑ u₂,
            (L.joint.map (fun ω => (L.u ω, L.u₁ ω, L.u₂ ω, L.k₁ ω, L.k₂ ω,
              (fun i => (L.s ω i).1), (fun i => (L.s ω i).2)))).pmf (u, u₁, u₂, k₁, k₂, a₁, a₂) := by
        simp only [ProbDist.map]
        symm
        calc
          ∑ a₁, ∑ a₂, ∑ u, ∑ u₁, ∑ u₂, ∑ ω, _
            = ∑ a₁, ∑ a₂, ∑ u, ∑ u₁, ∑ ω, ∑ u₂, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a₁, ∑ a₂, ∑ u, ∑ ω, ∑ u₁, ∑ u₂, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a₁, ∑ a₂, ∑ ω, ∑ u, ∑ u₁, ∑ u₂, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a₁, ∑ ω, ∑ a₂, ∑ u, ∑ u₁, ∑ u₂, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ ω, ∑ a₁, ∑ a₂, ∑ u, ∑ u₁, ∑ u₂, _ := Finset.sum_comm
          _ = _ := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [Finset.sum_eq_single (fun i => (L.s ω i).1)]
            · rw [Finset.sum_eq_single (fun i => (L.s ω i).2)]
              · rw [Finset.sum_eq_single (L.u ω)]
                · rw [Finset.sum_eq_single (L.u₁ ω)]
                  · rw [Finset.sum_eq_single (L.u₂ ω)]
                    · by_cases h : (L.k₁ ω, L.k₂ ω) = (k₁, k₂)
                      · simp only [Prod.mk.injEq] at h; simp [h]
                      · have h' : (L.u ω, L.u₁ ω, L.u₂ ω, L.k₁ ω, L.k₂ ω, (fun i => (L.s ω i).1), (fun i => (L.s ω i).2)) ≠
                            (L.u ω, L.u₁ ω, L.u₂ ω, k₁, k₂, (fun i => (L.s ω i).1), (fun i => (L.s ω i).2)) := by
                          intro heq; apply h; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2.2.2.1 heq.2.2.2.2.1
                        simp [h, h']
                    · intro u₂ _ hne; simp [Ne.symm hne]
                    · intro h; exact absurd (mem_univ _) h
                  · intro u₁ _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
                  · intro h; exact absurd (mem_univ _) h
                · intro u _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
                · intro h; exact absurd (mem_univ _) h
              · intro a₂ _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                  Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
              · intro h; exact absurd (mem_univ _) h
            · intro a₁ _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
            · intro h; exact absurd (mem_univ _) h
      rw [hs]
      simp_rw [llloy_map_uk_s L]
      have hinner : ∀ a₁ a₂, ∑ u, ∑ u₁, ∑ u₂,
          L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
          (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ *
          (Bridge.iidDist fair k).pmf a₁ * (Bridge.iidDist fair k).pmf a₂ =
          (∑ u, ∑ u₁, ∑ u₂,
            L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
            (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂) *
          (Bridge.iidDist fair k).pmf a₁ * (Bridge.iidDist fair k).pmf a₂ := by
        intro a₁ a₂; simp_rw [sum_mul]
      simp_rw [hinner, ← mul_sum, ProbDist.sum_one, mul_one]
      rw [← mul_sum, ProbDist.sum_one, mul_one]
    rw [hks, hk]
    simp_rw [llloy_map_uk_s L, sum_mul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u₁ _ =>
      Finset.sum_congr rfl fun u₂ _ => by ring
  rw [hdet, hind, Bridge.shannonEntropy_prod]
  unfold LlloyLaw.yCSI
  ring

end Xor

-- Standard-axiom guard
open Lean in
run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for decl in [
    `InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor.llloy_sample_nonempty,
    `InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor.llloy_map_uk_s,
    `InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor.llloy_a2_indep_u1,
    `InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor.llloy_a1_indep_u2,
    `InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor.llloy_mi_output_eq_condEnt
  ] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      if ax ∉ allowed then
        throwError "{decl} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
