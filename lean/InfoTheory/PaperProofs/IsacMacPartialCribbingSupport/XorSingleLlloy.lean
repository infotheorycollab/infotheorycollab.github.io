import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorOriginLlloy
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.CondDist
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SingleTests
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Known.Operational EntropyChain CondDist GeneralChannel Strategy
open scoped Classical

namespace Xor

theorem strat1_eq_const {Z : Type} (k : Strat Z Bool 1) :
    k = fun _ _ => k 0 Fin.elim0 := by
  funext i z
  fin_cases i
  congr 1
  funext j
  exact Fin.elim0 j

theorem strat1_eval_inj {Z : Type} :
    Function.Injective (fun k : Strat Z Bool 1 => k 0 Fin.elim0) := by
  intro k₁ k₂ h
  funext i z; fin_cases i
  have hz : z = Fin.elim0 := funext fun j => Fin.elim0 j
  rw [hz]; exact h

theorem llloy1_pmf_pos {L : LlloyLaw general 1} {ω : L.Sample} (h : L.joint.pmf ω ≠ 0) :
    L.y ω 0 = output (L.k₁ ω 0 Fin.elim0, L.k₂ ω 0 Fin.elim0) ∧
    L.z₁ ω 0 = ((L.s ω 0).1, L.k₂ ω 0 Fin.elim0) ∧
    L.z₂ ω 0 = ((L.s ω 0).2, L.k₁ ω 0 Fin.elim0) := by
  have htr_ne : (general.trajDist (L.k₁ ω) (L.k₂ ω)).pmf (L.traj ω) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
  simp only [trajDist, Fin.prod_univ_one, stepPmf] at htr_ne
  have hstep_ne := right_ne_zero_of_mul htr_ne
  have h1 : (fun j : Fin (0 : Fin 1).1 => (L.traj ω).2.2.1 ⟨j.1, j.2.trans (0 : Fin 1).2⟩) = Fin.elim0 :=
    funext fun j => Fin.elim0 j
  have h2 : (fun j : Fin (0 : Fin 1).1 => (L.traj ω).2.2.2 ⟨j.1, j.2.trans (0 : Fin 1).2⟩) = Fin.elim0 :=
    funext fun j => Fin.elim0 j
  rw [h1, h2] at hstep_ne
  simp only [general, diracDist] at hstep_ne
  have hstep : (L.y ω 0, L.z₁ ω 0, L.z₂ ω 0) =
      (output (L.k₁ ω 0 Fin.elim0, L.k₂ ω 0 Fin.elim0),
       ((L.s ω 0).1, L.k₂ ω 0 Fin.elim0),
       ((L.s ω 0).2, L.k₁ ω 0 Fin.elim0)) := by
    by_contra hne; exact hstep_ne (ite_eq_right_iff.mpr fun heq => absurd heq hne)
  exact ⟨(Prod.mk.inj hstep).1, (Prod.mk.inj (Prod.mk.inj hstep).2).1,
         (Prod.mk.inj (Prod.mk.inj hstep).2).2⟩

private theorem llloy1_sample_nonempty (L : LlloyLaw general 1) : Nonempty L.Sample := by
  by_contra h
  haveI : IsEmpty L.Sample := not_nonempty_iff.mp h
  have h1 := L.joint.sum_one
  simp at h1

private theorem trajDist_one_t0 (k₁ : Strat general.Z₁ general.X₁ 1)
    (k₂ : Strat general.Z₂ general.X₂ 1) (a₁ a₂ : Bool) :
    (general.trajDist k₁ k₂).pmf
      (fun _ => (a₁, a₂),
       fun _ => output (k₁ 0 Fin.elim0, k₂ 0 Fin.elim0),
       fun _ => (a₁, k₂ 0 Fin.elim0),
       fun _ => (a₂, k₁ 0 Fin.elim0)) = fair.pmf a₁ * fair.pmf a₂ := by
  simp only [trajDist, stepPmf, Fin.prod_univ_one]
  have hk1 : k₁ 0 (fun j : Fin (0 : Fin 1).1 => ((a₁, k₂ 0 Fin.elim0) : general.Z₁)) = k₁ 0 Fin.elim0 :=
    congrArg (k₁ 0) (funext fun j => Fin.elim0 j)
  have hk2 : k₂ 0 (fun j : Fin (0 : Fin 1).1 => ((a₂, k₁ 0 Fin.elim0) : general.Z₂)) = k₂ 0 Fin.elim0 :=
    congrArg (k₂ 0) (funext fun j => Fin.elim0 j)
  rw [hk1, hk2]
  simp [general, diracDist, ProbDist.prod]

/-- Marginal of (f₀, k₁, k₂, a₁, a₂, v₁c) under L.joint for k = 1. -/
theorem llloy1_map_w0_a_v1c (L : LlloyLaw general 1) :
    ∀ (f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
      (k₁ : Strat general.Z₁ general.X₁ 1) (k₂ : Strat general.Z₂ general.X₂ 1)
      (a₁ a₂ : Bool) (v₁c : Fin L.nV₁c),
    (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1, (L.s ω 0).2, L.v₁c ω))).pmf
      ((f₀, k₁, k₂), a₁, a₂, v₁c) =
    L.pU.pmf f₀.1 * (L.pU₁ f₀.1).pmf f₀.2.1 * (L.pU₂ f₀.1).pmf f₀.2.2 *
    (L.pK₁ (f₀.1, f₀.2.1)).pmf k₁ * (L.pK₂ (f₀.1, f₀.2.2)).pmf k₂ *
    fair.pmf a₁ * fair.pmf a₂ *
    ((L.pV₁ (f₀.1, f₀.2.1, f₀.2.2, k₁, fun _ => (a₁, k₂ 0 Fin.elim0))).fst).pmf v₁c := by
  intro ⟨u, u₁, u₂⟩ k₁ k₂ a₁ a₂ v₁c
  let t0 : Traj general 1 :=
    (fun _ => (a₁, a₂),
     fun _ => output (k₁ 0 Fin.elim0, k₂ 0 Fin.elim0),
     fun _ => (a₁, k₂ 0 Fin.elim0),
     fun _ => (a₂, k₁ 0 Fin.elim0))
  simp only [ProbDist.map, LlloyLaw.joint, LlloyLaw.Sample, LlloyLaw.f₀, LlloyLaw.u,
    LlloyLaw.u₁, LlloyLaw.u₂, LlloyLaw.k₁, LlloyLaw.k₂, LlloyLaw.traj, LlloyLaw.s,
    LlloyLaw.z₁, LlloyLaw.z₂, LlloyLaw.v₁c, LlloyLaw.v₁p, LlloyLaw.v₂c, LlloyLaw.v₂p]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single u₁]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single u₂]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single k₁]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single k₂]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single t0]
            · rw [Fintype.sum_prod_type]
              refine (Finset.sum_congr rfl fun v₁ _ => (?_ : _ =
                  if v₁.1 = v₁c then
                    L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
                    (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ *
                    (general.trajDist k₁ k₂).pmf t0 *
                    (L.pV₁ (u, u₁, u₂, k₁, t0.2.2.1)).pmf (v₁.1, v₁.2) else 0)).trans ?_
              · by_cases hv : v₁.1 = v₁c
                · simp only [hv, t0, ↓reduceIte, Prod.mk.eta, ← mul_sum, ProbDist.sum_one, mul_one]
                · simp only [hv, t0, ↓reduceIte]
                  refine Finset.sum_eq_zero fun v₂ _ =>
                    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h => by
                      exfalso; apply hv
                      have h' : (((u, u₁, u₂), k₁, k₂), a₁, a₂, v₁.1) = (((u, u₁, u₂), k₁, k₂), a₁, a₂, v₁c) := h
                      exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h').2).2).2
              rw [Fintype.sum_prod_type, Finset.sum_eq_single v₁c]
              · simp only [↓reduceIte, ← mul_sum]
                rw [trajDist_one_t0 k₁ k₂ a₁ a₂]
                change L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
                  (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ *
                  (fair.pmf a₁ * fair.pmf a₂) *
                  ((L.pV₁ (u, u₁, u₂, k₁, fun _ => (a₁, k₂ 0 Fin.elim0))).fst).pmf v₁c = _
                ring
              · intro v₁c' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (mem_univ v₁c) h
            · intro t _ hne
              rw [Fintype.sum_prod_type]
              refine Finset.sum_eq_zero fun v₁ _ => Finset.sum_eq_zero fun v₂ _ => ?_
              by_cases hc : (((u, u₁, u₂), k₁, k₂), (t.1 0).1, (t.1 0).2, v₁.1) =
                  (((u, u₁, u₂), k₁, k₂), a₁, a₂, v₁c)
              · simp only [Prod.mk.injEq] at hc
                have ht0 : (general.trajDist k₁ k₂).pmf t = 0 := by
                  simp only [trajDist, stepPmf, Fin.prod_univ_one, general, diracDist]
                  have h1 : (fun j : Fin (0 : Fin 1).1 => t.2.2.1 ⟨j.1, j.2.trans (0 : Fin 1).2⟩) = Fin.elim0 := by
                    funext j; exact Fin.elim0 j
                  have h2 : (fun j : Fin (0 : Fin 1).1 => t.2.2.2 ⟨j.1, j.2.trans (0 : Fin 1).2⟩) = Fin.elim0 := by
                    funext j; exact Fin.elim0 j
                  rw [h1, h2]
                  have hne_out : (output (k₁ 0 Fin.elim0, k₂ 0 Fin.elim0),
                      ((t.1 0).1, k₂ 0 Fin.elim0), ((t.1 0).2, k₁ 0 Fin.elim0)) ≠
                      (t.2.1 0, t.2.2.1 0, t.2.2.2 0) := by
                    intro heq
                    apply hne
                    rcases Prod.mk.inj heq with ⟨heq1, heq23⟩
                    rcases Prod.mk.inj heq23 with ⟨heq2, heq3⟩
                    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (funext i; fin_cases i)
                    · exact Prod.ext hc.2.1 hc.2.2.1
                    · exact heq1.symm
                    · exact heq2.symm.trans (by rw [hc.2.1]; rfl)
                    · exact heq3.symm.trans (by rw [hc.2.2.1]; rfl)
                  exact mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun h => absurd h hne_out.symm)
                simp only [ht0, mul_zero, zero_mul, ite_self]
              · exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h => absurd h hc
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

/-- Symmetric marginal of (f₀, k₁, k₂, a₁, a₂, v₂c) under L.joint for k = 1. -/
theorem llloy1_map_w0_a_v2c (L : LlloyLaw general 1) :
    ∀ (f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
      (k₁ : Strat general.Z₁ general.X₁ 1) (k₂ : Strat general.Z₂ general.X₂ 1)
      (a₁ a₂ : Bool) (v₂c : Fin L.nV₂c),
    (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1, (L.s ω 0).2, L.v₂c ω))).pmf
      ((f₀, k₁, k₂), a₁, a₂, v₂c) =
    L.pU.pmf f₀.1 * (L.pU₁ f₀.1).pmf f₀.2.1 * (L.pU₂ f₀.1).pmf f₀.2.2 *
    (L.pK₁ (f₀.1, f₀.2.1)).pmf k₁ * (L.pK₂ (f₀.1, f₀.2.2)).pmf k₂ *
    fair.pmf a₁ * fair.pmf a₂ *
    ((L.pV₂ (f₀.1, f₀.2.1, f₀.2.2, k₂, fun _ => (a₂, k₁ 0 Fin.elim0))).fst).pmf v₂c := by
  intro ⟨u, u₁, u₂⟩ k₁ k₂ a₁ a₂ v₂c
  let t0 : Traj general 1 :=
    (fun _ => (a₁, a₂),
     fun _ => output (k₁ 0 Fin.elim0, k₂ 0 Fin.elim0),
     fun _ => (a₁, k₂ 0 Fin.elim0),
     fun _ => (a₂, k₁ 0 Fin.elim0))
  simp only [ProbDist.map, LlloyLaw.joint, LlloyLaw.Sample, LlloyLaw.f₀, LlloyLaw.u,
    LlloyLaw.u₁, LlloyLaw.u₂, LlloyLaw.k₁, LlloyLaw.k₂, LlloyLaw.traj, LlloyLaw.s,
    LlloyLaw.z₁, LlloyLaw.z₂, LlloyLaw.v₁c, LlloyLaw.v₁p, LlloyLaw.v₂c, LlloyLaw.v₂p]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single u₁]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single u₂]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single k₁]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single k₂]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single t0]
            · rw [Fintype.sum_prod_type, Finset.sum_comm]
              refine (Finset.sum_congr rfl fun v₂ _ => (?_ : _ =
                  if v₂.1 = v₂c then
                    L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
                    (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ *
                    (general.trajDist k₁ k₂).pmf t0 *
                    (L.pV₂ (u, u₁, u₂, k₂, t0.2.2.2)).pmf (v₂.1, v₂.2) else 0)).trans ?_
              · by_cases hv : v₂.1 = v₂c
                · simp only [hv, t0, ↓reduceIte]
                  calc
                    ∑ v₁ : Fin L.nV₁c × Fin L.nV₁p,
                        L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
                        (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ *
                        (general.trajDist k₁ k₂).pmf t0 *
                        (L.pV₁ (u, u₁, u₂, k₁, fun _ => (a₁, k₂ 0 Fin.elim0))).pmf (v₁.1, v₁.2) *
                        (L.pV₂ (u, u₁, u₂, k₂, fun _ => (a₂, k₁ 0 Fin.elim0))).pmf (v₂c, v₂.2)
                      = (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
                        (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ *
                        (general.trajDist k₁ k₂).pmf t0 *
                        (L.pV₂ (u, u₁, u₂, k₂, fun _ => (a₂, k₁ 0 Fin.elim0))).pmf (v₂c, v₂.2)) *
                        ∑ v₁ : Fin L.nV₁c × Fin L.nV₁p,
                          (L.pV₁ (u, u₁, u₂, k₁, fun _ => (a₁, k₂ 0 Fin.elim0))).pmf v₁ := by
                        rw [mul_sum]; refine Finset.sum_congr rfl fun v₁ _ => by ring
                    _ = _ := by rw [ProbDist.sum_one, mul_one]
                · simp only [hv, t0, ↓reduceIte]
                  refine Finset.sum_eq_zero fun v₁ _ =>
                    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h => by
                      exfalso; apply hv
                      have h' : (((u, u₁, u₂), k₁, k₂), a₁, a₂, v₂.1) = (((u, u₁, u₂), k₁, k₂), a₁, a₂, v₂c) := h
                      exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h').2).2).2
              rw [Fintype.sum_prod_type, Finset.sum_eq_single v₂c]
              · simp only [↓reduceIte, ← mul_sum]
                rw [trajDist_one_t0 k₁ k₂ a₁ a₂]
                change L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
                  (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ *
                  (fair.pmf a₁ * fair.pmf a₂) *
                  ((L.pV₂ (u, u₁, u₂, k₂, fun _ => (a₂, k₁ 0 Fin.elim0))).fst).pmf v₂c = _
                ring
              · intro v₂c' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (mem_univ v₂c) h
            · intro t _ hne
              rw [Fintype.sum_prod_type]
              refine Finset.sum_eq_zero fun v₁ _ => Finset.sum_eq_zero fun v₂ _ => ?_
              by_cases hc : (((u, u₁, u₂), k₁, k₂), (t.1 0).1, (t.1 0).2, v₂.1) =
                  (((u, u₁, u₂), k₁, k₂), a₁, a₂, v₂c)
              · simp only [Prod.mk.injEq] at hc
                have ht0 : (general.trajDist k₁ k₂).pmf t = 0 := by
                  simp only [trajDist, stepPmf, Fin.prod_univ_one, general, diracDist]
                  have h1 : (fun j : Fin (0 : Fin 1).1 => t.2.2.1 ⟨j.1, j.2.trans (0 : Fin 1).2⟩) = Fin.elim0 := by
                    funext j; exact Fin.elim0 j
                  have h2 : (fun j : Fin (0 : Fin 1).1 => t.2.2.2 ⟨j.1, j.2.trans (0 : Fin 1).2⟩) = Fin.elim0 := by
                    funext j; exact Fin.elim0 j
                  rw [h1, h2]
                  have hne_out : (output (k₁ 0 Fin.elim0, k₂ 0 Fin.elim0),
                      ((t.1 0).1, k₂ 0 Fin.elim0), ((t.1 0).2, k₁ 0 Fin.elim0)) ≠
                      (t.2.1 0, t.2.2.1 0, t.2.2.2 0) := by
                    intro heq
                    apply hne
                    rcases Prod.mk.inj heq with ⟨heq1, heq23⟩
                    rcases Prod.mk.inj heq23 with ⟨heq2, heq3⟩
                    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (funext i; fin_cases i)
                    · exact Prod.ext hc.2.1 hc.2.2.1
                    · exact heq1.symm
                    · exact heq2.symm.trans (by rw [hc.2.1]; rfl)
                    · exact heq3.symm.trans (by rw [hc.2.2.1]; rfl)
                  exact mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun h => absurd h hne_out.symm)
                simp only [ht0, mul_zero, zero_mul, ite_self]
              · exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h => absurd h hc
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

/-- Construct the SingleView for User 1 from any k = 1 LLLOY law on the XOR-AND channel. -/
def singleView₁ (L : LlloyLaw general 1) : SingleView :=
  letI : Nonempty L.Sample := llloy1_sample_nonempty L
  let ω₀ := Classical.arbitrary L.Sample
  let O₁ := Strat general.Z₂ general.X₂ 1 ×
    ((Fin 1 → general.Y) × (Fin 1 → general.S)) ×
    Fin L.nV₁c × Fin L.nV₂c × Fin L.nV₂p
  let obs₁ : L.Sample → O₁ := fun ω => (L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₂p ω)
  let eF₀ := Fintype.equivFin (Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
  let eO₁ := Fintype.equivFin O₁
  let W₀ := (Fin L.nU × Fin L.nU₁ × Fin L.nU₂) ×
    Strat general.Z₁ general.X₁ 1 × Strat general.Z₂ general.X₂ 1
  let eW₀ := Fintype.equivFin W₀
  { coarse := wordLaw L.joint (fun ω _ => L.k₁ ω 0 Fin.elim0)
      (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω, (L.s ω 0).2))
    j := Fintype.card (Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
    k := Fintype.card O₁
    u := (L.joint.map L.f₀).map eF₀
    law := fun i => condFiber L.joint
      (fun ω => (L.k₁ ω 0 Fin.elim0, eO₁ (obs₁ ω))) L.f₀
      (diracDist (false, eO₁ (obs₁ ω₀))) (eF₀.symm i)
    l := Fintype.card W₀
    w := (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).map eW₀
    s := fun i =>
      let ⟨⟨u, u₁, u₂⟩, k₁, k₂⟩ := eW₀.symm i
      splitOfKernel (fun a₁ => (L.pV₁ (u, u₁, u₂, k₁, fun _ => (a₁, k₂ 0 Fin.elim0))).fst)
    d := fun i v₁c a₂ =>
      let ⟨⟨_, u₁, _⟩, k₁, k₂⟩ := eW₀.symm i
      L.est₂ k₂ u₁ (fun _ => (a₂, k₁ 0 Fin.elim0)) v₁c 0
    cost := cmi L.joint L.v₁p L.z₁
      (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₂p ω))
    pos := cmi_nonneg _ _ _ _ }

/-- Construct the SingleView for User 2 from any k = 1 LLLOY law on the XOR-AND channel. -/
def singleView₂ (L : LlloyLaw general 1) : SingleView :=
  letI : Nonempty L.Sample := llloy1_sample_nonempty L
  let ω₀ := Classical.arbitrary L.Sample
  let O₂ := Strat general.Z₁ general.X₁ 1 ×
    ((Fin 1 → general.Y) × (Fin 1 → general.S)) ×
    Fin L.nV₁c × Fin L.nV₂c × Fin L.nV₁p
  let obs₂ : L.Sample → O₂ := fun ω => (L.k₁ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₁p ω)
  let eF₀ := Fintype.equivFin (Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
  let eO₂ := Fintype.equivFin O₂
  let W₀ := (Fin L.nU × Fin L.nU₁ × Fin L.nU₂) ×
    Strat general.Z₁ general.X₁ 1 × Strat general.Z₂ general.X₂ 1
  let eW₀ := Fintype.equivFin W₀
  { coarse := wordLaw L.joint (fun ω _ => L.k₂ ω 0 Fin.elim0)
      (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω, (L.s ω 0).1))
    j := Fintype.card (Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
    k := Fintype.card O₂
    u := (L.joint.map L.f₀).map eF₀
    law := fun i => condFiber L.joint
      (fun ω => (L.k₂ ω 0 Fin.elim0, eO₂ (obs₂ ω))) L.f₀
      (diracDist (false, eO₂ (obs₂ ω₀))) (eF₀.symm i)
    l := Fintype.card W₀
    w := (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).map eW₀
    s := fun i =>
      let ⟨⟨u, u₁, u₂⟩, k₁, k₂⟩ := eW₀.symm i
      splitOfKernel (fun a₂ => (L.pV₂ (u, u₁, u₂, k₂, fun _ => (a₂, k₁ 0 Fin.elim0))).fst)
    d := fun i v₂c a₁ =>
      let ⟨⟨_, _, u₂⟩, k₁, k₂⟩ := eW₀.symm i
      L.est₁ k₁ u₂ (fun _ => (a₁, k₂ 0 Fin.elim0)) v₂c 0
    cost := cmi L.joint L.v₂p L.z₂
      (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₁p ω))
    pos := cmi_nonneg _ _ _ _ }

end Xor

open Lean in
run_cmd do
  for n in #[``Xor.singleView₁, ``Xor.singleView₂, ``Xor.llloy1_map_w0_a_v1c,
      ``Xor.llloy1_map_w0_a_v2c] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
