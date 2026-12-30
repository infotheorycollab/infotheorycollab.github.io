import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorPublicFrames
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Known.Operational EntropyChain CondDist DialogueEnt GeneralChannel Dialogue Record Packing Strategy
open scoped Classical

namespace Xor

private theorem llloy_fine₂ {k : ℕ} (L : LlloyLaw general k) :
    (∑ f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂,
      (L.joint.map L.f₀).pmf f₀ *
        Projection.fine₂ (F := (xorCausalPair L f₀).frame
          (fun r out rec => L.est₁ rec.2.1 f₀.2.2 (echo₁ rec.1 out.1) out.2.2 r)
          (fun r out rec => L.est₂ rec.2.1 f₀.2.1 (echo₂ rec.1 out.1) out.2.1 r))) =
      condEnt L.joint (fun ω i => (L.z₁ ω i).2)
        (fun ω => (L.f₀ ω, L.k₁ ω, fun i => (L.s ω i).1)) := by
  haveI : Nonempty L.Sample := llloy_sample_nonempty L
  let ω₀ := Classical.arbitrary L.Sample
  have hterm : ∀ f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂,
      (L.joint.map L.f₀).pmf f₀ *
        Projection.fine₂ (F := (xorCausalPair L f₀).frame
          (fun r out rec => L.est₁ rec.2.1 f₀.2.2 (echo₁ rec.1 out.1) out.2.2 r)
          (fun r out rec => L.est₂ rec.2.1 f₀.2.1 (echo₂ rec.1 out.1) out.2.1 r)) =
      (L.joint.map L.f₀).pmf f₀ *
        condEnt (condFiber L.joint
          (fun ω => ((fun i => (L.z₁ ω i).2), (L.k₁ ω, fun i => (L.s ω i).1))) L.f₀
          (diracDist (fun _ => false, (L.k₁ ω₀, fun _ => false))) f₀)
          Prod.fst Prod.snd := by
    intro f₀
    by_cases hpf : (L.joint.map L.f₀).pmf f₀ = 0
    · simp [hpf]
    · congr 1
      dsimp only [Projection.fine₂, Frame.left, Frame.right, CausalPair.frame]
      refine (prefixEntropy_congr_iff _ _ _
        (fun y x => word₂ k (xorFlow L f₀ x.1 y.1 x.2.1 y.2.1))
        (fun y z x => duplex_physical_right_iff L f₀ y z x)).trans ?_
      rw [prefixEntropy_eq_condEnt]
      have hd := frame_drop_tbl₁ L f₀
        (fun x y _ => word₂ k (xorFlow L f₀ x.1 y.1 x.2 y.2))
        (fun _ _ _ => ())
      have hre : condEnt ((source fair k (xorCausalPair L f₀).q).prod (source fair k (xorCausalPair L f₀).p))
          (fun yx => word₂ k (xorFlow L f₀ yx.2.1 yx.1.1 yx.2.2.1 yx.1.2.1)) Prod.snd =
        condEnt ((source fair k (xorCausalPair L f₀).q).prod (source fair k (xorCausalPair L f₀).p))
          (fun yx => word₂ k (xorFlow L f₀ yx.2.1 yx.1.1 yx.2.2.1 yx.1.2.1))
          (fun yx => ((), yx.2)) := by
        unfold condEnt
        have h1 := shannonEntropy_map_comp_inj ((source fair k (xorCausalPair L f₀).q).prod (source fair k (xorCausalPair L f₀).p))
          (fun yx => (word₂ k (xorFlow L f₀ yx.2.1 yx.1.1 yx.2.2.1 yx.1.2.1), yx.2))
          (f := fun t => (t.1, ((), t.2))) (fun _ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2)
        have h2 := shannonEntropy_map_comp_inj ((source fair k (xorCausalPair L f₀).q).prod (source fair k (xorCausalPair L f₀).p))
          Prod.snd (f := fun x => ((), x)) (fun _ _ h => (Prod.mk.inj h).2)
        rw [← h1, ← h2]; rfl
      rw [hre, hd]
      have hswap : ((source fair k (xorCausalPair L f₀).q).prod (source fair k (xorCausalPair L f₀).p)) =
          ((source fair k (xorCausalPair L f₀).p).prod (source fair k (xorCausalPair L f₀).q)).map Prod.swap := by
        apply probDist_eq_of_pmf; rintro ⟨y, x⟩
        simp only [ProbDist.map, ProbDist.prod]
        rw [Fintype.sum_prod_type (α₁ := Record (xorCausalPair L f₀).M Bool k), Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp; ring
          · intro y' _ hne; simp [hne]
          · intro h; exact absurd (mem_univ _) h
        · intro x' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (mem_univ _) h
      have hfm := frame_map_eq_condFiber L f₀ hpf
        (diracDist (fun _ => false, (L.k₁ ω₀, fun _ => false)))
        (fun x y _ => (word₂ k (xorFlow L f₀ x.1 y.1 x.2 y.2), (x.2, x.1)))
        (fun ω => ((fun i => (L.z₁ ω i).2), (L.k₁ ω, fun i => (L.s ω i).1)))
        (fun ω hp hf => by
          subst hf
          have hz1 := (llloy_pos_traj hp).2.1
          refine Prod.ext ?_ rfl
          funext i; rw [hz1]; rfl)
      unfold condEnt
      rw [hswap, map_comp, map_comp]
      have h1 : shannonEntropy (((source fair k (xorCausalPair L f₀).p).prod (source fair k (xorCausalPair L f₀).q)).map
          ((fun yx => (word₂ k (xorFlow L f₀ yx.2.1 yx.1.1 yx.2.2.1 yx.1.2.1), ((), (yx.2.1, yx.2.2.1)))) ∘ Prod.swap)) =
        shannonEntropy ((condFiber L.joint
          (fun ω => ((fun i => (L.z₁ ω i).2), (L.k₁ ω, fun i => (L.s ω i).1))) L.f₀
          (diracDist (fun _ => false, (L.k₁ ω₀, fun _ => false))) f₀).map (fun p => (p.1, p.2))) := by
        rw [← hfm, map_comp]
        exact (shannonEntropy_map_comp_inj ((source fair k (xorCausalPair L f₀).p).prod (source fair k (xorCausalPair L f₀).q))
          (fun xy => (word₂ k (xorFlow L f₀ xy.1.1 xy.2.1 xy.1.2.1 xy.2.2.1), (xy.1.2.1, xy.1.1)))
          (f := fun t : (Fin k → Bool) × (Strat general.Z₁ general.X₁ k × (Fin k → Bool)) =>
            (t.1, ((), (t.2.2, t.2.1))))
          (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2.2 h.2.2.1)))
      have h2 : shannonEntropy (((source fair k (xorCausalPair L f₀).p).prod (source fair k (xorCausalPair L f₀).q)).map
          ((fun yx => ((), (yx.2.1, yx.2.2.1))) ∘ Prod.swap)) =
        shannonEntropy ((condFiber L.joint
          (fun ω => ((fun i => (L.z₁ ω i).2), (L.k₁ ω, fun i => (L.s ω i).1))) L.f₀
          (diracDist (fun _ => false, (L.k₁ ω₀, fun _ => false))) f₀).map Prod.snd) := by
        rw [← hfm, map_comp]
        exact (shannonEntropy_map_comp_inj ((source fair k (xorCausalPair L f₀).p).prod (source fair k (xorCausalPair L f₀).q))
          (fun xy => (xy.1.2.1, xy.1.1))
          (f := fun t : Strat general.Z₁ general.X₁ k × (Fin k → Bool) => ((), (t.2, t.1)))
          (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.2 h.2.1))
      rw [h1, h2]
  refine (Finset.sum_congr rfl fun f₀ _ => hterm f₀).trans ?_
  have hchain : condEnt L.joint (fun ω i => (L.z₁ ω i).2)
      (fun ω => (L.f₀ ω, L.k₁ ω, fun i => (L.s ω i).1)) =
      condEnt L.joint (fun ω => ((fun i => (L.z₁ ω i).2), (L.k₁ ω, fun i => (L.s ω i).1))) L.f₀ -
      condEnt L.joint (fun ω => (L.k₁ ω, fun i => (L.s ω i).1)) L.f₀ := by
    unfold condEnt
    have hre := shannonEntropy_map_comp_inj L.joint
      (fun ω => ((fun i => (L.z₁ ω i).2), (L.f₀ ω, L.k₁ ω, fun i => (L.s ω i).1)))
      (f := fun t => ((t.1, t.2.2), t.2.1))
      (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2))
    have hre2 := shannonEntropy_map_comp_inj L.joint
      (fun ω => (L.f₀ ω, L.k₁ ω, fun i => (L.s ω i).1))
      (f := fun t => (t.2, t.1)) (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
    rw [← hre, ← hre2]; dsimp only [Function.comp_def]; ring
  rw [hchain, condEnt_eq_avg L.joint _ L.f₀ (diracDist (fun _ => false, (L.k₁ ω₀, fun _ => false))),
      condEnt_eq_avg L.joint _ L.f₀ (diracDist (L.k₁ ω₀, fun _ => false)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f₀ _ => ?_
  by_cases hpf : (L.joint.map L.f₀).pmf f₀ = 0
  · simp [hpf]
  · rw [← mul_sub]; congr 1
    unfold condEnt
    have hid : (condFiber L.joint (fun ω => ((fun i => (L.z₁ ω i).2), (L.k₁ ω, fun i => (L.s ω i).1))) L.f₀
        (diracDist (fun _ => false, (L.k₁ ω₀, fun _ => false))) f₀).map (fun p => (p.1, p.2)) =
        condFiber L.joint (fun ω => ((fun i => (L.z₁ ω i).2), (L.k₁ ω, fun i => (L.s ω i).1))) L.f₀
        (diracDist (fun _ => false, (L.k₁ ω₀, fun _ => false))) f₀ := by
      apply probDist_eq_of_pmf; intro p; simp only [ProbDist.map]
      rw [Finset.sum_eq_single p]
      · simp
      · intro x _ hne; simp [hne]
      · intro h; exact absurd (mem_univ _) h
    have hsnd : (condFiber L.joint (fun ω => ((fun i => (L.z₁ ω i).2), (L.k₁ ω, fun i => (L.s ω i).1))) L.f₀
        (diracDist (fun _ => false, (L.k₁ ω₀, fun _ => false))) f₀).map Prod.snd =
        condFiber L.joint (fun ω => (L.k₁ ω, fun i => (L.s ω i).1)) L.f₀
        (diracDist (L.k₁ ω₀, fun _ => false)) f₀ := by
      apply probDist_eq_of_pmf; intro b
      rw [condFiber_pmf_eq _ _ _ _ _ _ hpf]
      simp only [ProbDist.map]
      have hstep : ∀ a : (Fin k → Bool) × Strat general.Z₁ general.X₁ k × (Fin k → Bool),
          (@ite ℝ (a.2 = b) (Classical.propDecidable _)
            ((condFiber L.joint (fun ω => ((fun i => (L.z₁ ω i).2), (L.k₁ ω, fun i => (L.s ω i).1))) L.f₀
              (diracDist (fun _ => false, (L.k₁ ω₀, fun _ => false))) f₀).pmf a) 0) =
          (∑ ω, if a.2 = b ∧ (((fun i => (L.z₁ ω i).2), (L.k₁ ω, fun i => (L.s ω i).1)), L.f₀ ω) = (a, f₀) then L.joint.pmf ω else 0) /
            (L.joint.map L.f₀).pmf f₀ := by
        intro a; by_cases hga : a.2 = b
        · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn => absurd hga hn,
              condFiber_pmf_eq _ _ _ _ _ _ hpf]; congr 1
          refine Finset.sum_congr rfl fun _ _ => by simp only [hga, true_and]; split <;> (try split) <;> first | rfl | contradiction
        · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h => absurd h hga]
          symm; rw [div_eq_zero_iff]; left; refine Finset.sum_eq_zero fun ω _ => by simp [hga]
      refine (Finset.sum_congr rfl fun a _ => hstep a).trans ?_
      rw [← Finset.sum_div]; congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single ((fun i => (L.z₁ ω i).2), (L.k₁ ω, fun i => (L.s ω i).1))]
      · by_cases hb : (L.k₁ ω, fun i => (L.s ω i).1) = b ∧ L.f₀ ω = f₀ <;> simp [hb]
      · intro p _ hne; exact ite_eq_right_iff.mpr fun heq => by
          rcases Prod.mk.inj heq.2 with ⟨h1, _⟩; exact False.elim (hne h1.symm)
      · intro h; exact absurd (mem_univ _) h
    rw [hid, hsnd]

private theorem llloy_common₂ {k : ℕ} (L : LlloyLaw general k) :
    (∑ f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂,
      (L.joint.map L.f₀).pmf f₀ *
        ((xorCausalPair L f₀).project
          (fun r out rec => L.est₁ rec.2.1 f₀.2.2 (echo₁ rec.1 out.1) out.2.2 r)
          (fun r out rec => L.est₂ rec.2.1 f₀.2.1 (echo₂ rec.1 out.1) out.2.1 r)
          (fun out rec₂ a₁ => (rec₂.2.1, (outY k out.1, fun r => (a₁ r, rec₂.1 r)), out.2.1, out.2.2,
            (rec₂.2.2 (rec₂.2.1, echo₂ rec₂.1 out.1)).2))
          (fun out rec₁ a₂ => (rec₁.2.1, (outY k out.1, fun r => (rec₁.1 r, a₂ r)), out.2.1, out.2.2,
            (rec₁.2.2 (rec₁.2.1, echo₁ rec₁.1 out.1)).2))).common₂) =
      cmi L.joint L.v₂c (fun ω => (L.k₂ ω, L.z₂ ω)) (fun ω => (L.f₀ ω, L.k₁ ω, L.z₁ ω)) := by
  haveI : Nonempty L.Sample := llloy_sample_nonempty L
  let ω₀ := Classical.arbitrary L.Sample
  have hterm : ∀ f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂,
      (L.joint.map L.f₀).pmf f₀ *
        ((xorCausalPair L f₀).project
          (fun r out rec => L.est₁ rec.2.1 f₀.2.2 (echo₁ rec.1 out.1) out.2.2 r)
          (fun r out rec => L.est₂ rec.2.1 f₀.2.1 (echo₂ rec.1 out.1) out.2.1 r)
          (fun out rec₂ a₁ => (rec₂.2.1, (outY k out.1, fun r => (a₁ r, rec₂.1 r)), out.2.1, out.2.2,
            (rec₂.2.2 (rec₂.2.1, echo₂ rec₂.1 out.1)).2))
          (fun out rec₁ a₂ => (rec₁.2.1, (outY k out.1, fun r => (rec₁.1 r, a₂ r)), out.2.1, out.2.2,
            (rec₁.2.2 (rec₁.2.1, echo₁ rec₁.1 out.1)).2))).common₂ =
      (L.joint.map L.f₀).pmf f₀ *
        cmi (condFiber L.joint
          (fun ω => (L.v₂c ω, ((fun i => (L.s ω i).2), L.k₂ ω), (L.k₁ ω, L.z₁ ω))) L.f₀
          (diracDist (L.v₂c ω₀, (fun _ => false, L.k₂ ω₀), (L.k₁ ω₀, L.z₁ ω₀))) f₀)
          Prod.fst (fun t => t.2.1) (fun t => t.2.2) := by
    intro f₀
    by_cases hpf : (L.joint.map L.f₀).pmf f₀ = 0
    · simp [hpf]
    · congr 1
      dsimp only [Projection.common₂, Dialogue.commonCharge, Frame.left, Frame.right,
        CausalPair.frame, CausalPair.project]
      have hu1 := uncertainty_congr_iff (source fair k (xorCausalPair L f₀).q)
        (source fair k (xorCausalPair L f₀).p)
        ((xorCausalPair L f₀).duplex.tree k []).mirror.physical
        (fun y x => word₂ k (xorFlow L f₀ x.1 y.1 x.2.1 y.2.1))
        (Prod.map id (xorCausalPair L f₀).g)
        (fun y z x => duplex_physical_right_iff L f₀ y z x)
      have hu2 := uncertainty_congr_iff (source fair k (xorCausalPair L f₀).q)
        (source fair k (xorCausalPair L f₀).p)
        ((xorCausalPair L f₀).duplex.tree k []).mirror.sent
        (fun y x => (word₂ k (xorFlow L f₀ x.1 y.1 x.2.1 y.2.1),
          (y.2.2 (y.2.1, echo₂ y.1 (xorFlow L f₀ x.1 y.1 x.2.1 y.2.1))).1))
        (Prod.map id (xorCausalPair L f₀).g)
        (fun y z x => duplex_sent_right_iff L f₀ y z x)
      refine (congrArg₂ (· - ·) hu1 hu2).trans ?_
      rw [uncertainty_eq_condEnt, uncertainty_eq_condEnt]
      refine (congrArg₂ (· - ·)
        (frame_drop_tbl₁ L f₀ (fun _ y _ => y) (fun x y _ => word₂ k (xorFlow L f₀ x.1 y.1 x.2 y.2)))
        (frame_drop_tbl₁ L f₀ (fun _ y _ => y) (fun x y v₂ => (word₂ k (xorFlow L f₀ x.1 y.1 x.2 y.2), v₂.1)))).trans ?_
      have hswap : ((source fair k (xorCausalPair L f₀).q).prod (source fair k (xorCausalPair L f₀).p)) =
          ((source fair k (xorCausalPair L f₀).p).prod (source fair k (xorCausalPair L f₀).q)).map Prod.swap := by
        apply probDist_eq_of_pmf; rintro ⟨y, x⟩
        simp only [ProbDist.map, ProbDist.prod]
        rw [Fintype.sum_prod_type (α₁ := Record (xorCausalPair L f₀).M Bool k), Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp; ring
          · intro y' _ hne; simp [hne]
          · intro h; exact absurd (mem_univ _) h
        · intro x' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (mem_univ _) h
      have hfm := frame_map_eq_condFiber L f₀ hpf
        (diracDist (L.v₂c ω₀, (fun _ => false, L.k₂ ω₀), (L.k₁ ω₀, L.z₁ ω₀)))
        (fun x y v => (v.2.1, y, (x.2, echo₁ x.1 (xorFlow L f₀ x.1 y.1 x.2 y.2))))
        (fun ω => (L.v₂c ω, ((fun i => (L.s ω i).2), L.k₂ ω), (L.k₁ ω, L.z₁ ω)))
        (fun ω hp hf => by
          subst hf
          have hz1 := (llloy_pos_traj hp).2.1
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hz1)))
      rw [cmi_symm, cmi_eq_condEnt_sub]
      have hbij : Function.Injective (fun p : (Fin k → Bool) × ((Fin k → Bool) × Strat general.Z₁ general.X₁ k) =>
          (p.2.2, (fun i => (p.2.1 i, p.1 i)))) := by
        rintro ⟨w1, a1, k1⟩ ⟨w2, a2, k2⟩ h
        simp only [Prod.mk.injEq] at h
        refine Prod.ext ?_ (Prod.ext ?_ h.1)
        · funext i; exact (Prod.mk.inj (congrFun h.2 i)).2
        · funext i; exact (Prod.mk.inj (congrFun h.2 i)).1
      have h1 : condEnt ((source fair k (xorCausalPair L f₀).q).prod (source fair k (xorCausalPair L f₀).p))
          (fun yx => (yx.1.1, yx.1.2.1))
          (fun yx => (word₂ k (xorFlow L f₀ yx.2.1 yx.1.1 yx.2.2.1 yx.1.2.1), (yx.2.1, yx.2.2.1))) =
        condEnt (condFiber L.joint
          (fun ω => (L.v₂c ω, ((fun i => (L.s ω i).2), L.k₂ ω), (L.k₁ ω, L.z₁ ω))) L.f₀
          (diracDist (L.v₂c ω₀, (fun _ => false, L.k₂ ω₀), (L.k₁ ω₀, L.z₁ ω₀))) f₀)
          (fun t => t.2.1) (fun t => t.2.2) := by
        unfold condEnt
        rw [hswap, map_comp, map_comp, ← hfm, map_comp, map_comp]
        have ha := shannonEntropy_map_comp_inj ((source fair k (xorCausalPair L f₀).p).prod (source fair k (xorCausalPair L f₀).q))
          (fun xy => ((xy.2.1, xy.2.2.1), (word₂ k (xorFlow L f₀ xy.1.1 xy.2.1 xy.1.2.1 xy.2.2.1), (xy.1.1, xy.1.2.1))))
          (f := Prod.map id (fun p : (Fin k → Bool) × ((Fin k → Bool) × Strat general.Z₁ general.X₁ k) =>
            (p.2.2, (fun i => (p.2.1 i, p.1 i))))) (Function.injective_id.prodMap hbij)
        have hb := shannonEntropy_map_comp_inj ((source fair k (xorCausalPair L f₀).p).prod (source fair k (xorCausalPair L f₀).q))
          (fun xy => (word₂ k (xorFlow L f₀ xy.1.1 xy.2.1 xy.1.2.1 xy.2.2.1), (xy.1.1, xy.1.2.1))) hbij
        exact congrArg₂ (· - ·) ha.symm hb.symm
      have h2 : condEnt ((source fair k (xorCausalPair L f₀).q).prod (source fair k (xorCausalPair L f₀).p))
          (fun yx => (yx.1.1, yx.1.2.1))
          (fun yx => ((word₂ k (xorFlow L f₀ yx.2.1 yx.1.1 yx.2.2.1 yx.1.2.1),
            (yx.1.2.2 (yx.1.2.1, echo₂ yx.1.1 (xorFlow L f₀ yx.2.1 yx.1.1 yx.2.2.1 yx.1.2.1))).1),
            (yx.2.1, yx.2.2.1))) =
        condEnt (condFiber L.joint
          (fun ω => (L.v₂c ω, ((fun i => (L.s ω i).2), L.k₂ ω), (L.k₁ ω, L.z₁ ω))) L.f₀
          (diracDist (L.v₂c ω₀, (fun _ => false, L.k₂ ω₀), (L.k₁ ω₀, L.z₁ ω₀))) f₀)
          (fun t => t.2.1) (fun t => (t.1, t.2.2)) := by
        unfold condEnt
        rw [hswap, map_comp, map_comp, ← hfm, map_comp, map_comp]
        have hbij2 : Function.Injective (fun p : ((Fin k → Bool) × Fin L.nV₂c) × ((Fin k → Bool) × Strat general.Z₁ general.X₁ k) =>
            (p.1.2, (p.2.2, (fun i => (p.2.1 i, p.1.1 i))))) := by
          rintro ⟨⟨w1, v1⟩, a1, k1⟩ ⟨⟨w2, v2⟩, a2, k2⟩ h
          simp only [Prod.mk.injEq] at h
          refine Prod.ext (Prod.ext ?_ h.1) (Prod.ext ?_ h.2.1)
          · funext i; exact (Prod.mk.inj (congrFun h.2.2 i)).2
          · funext i; exact (Prod.mk.inj (congrFun h.2.2 i)).1
        have ha := shannonEntropy_map_comp_inj ((source fair k (xorCausalPair L f₀).p).prod (source fair k (xorCausalPair L f₀).q))
          (fun xy => ((xy.2.1, xy.2.2.1), ((word₂ k (xorFlow L f₀ xy.1.1 xy.2.1 xy.1.2.1 xy.2.2.1),
            (xy.2.2.2 (xy.2.2.1, echo₂ xy.2.1 (xorFlow L f₀ xy.1.1 xy.2.1 xy.1.2.1 xy.2.2.1))).1),
            (xy.1.1, xy.1.2.1))))
          (f := Prod.map id (fun p : ((Fin k → Bool) × Fin L.nV₂c) × ((Fin k → Bool) × Strat general.Z₁ general.X₁ k) =>
            (p.1.2, (p.2.2, (fun i => (p.2.1 i, p.1.1 i)))))) (Function.injective_id.prodMap hbij2)
        have hb := shannonEntropy_map_comp_inj ((source fair k (xorCausalPair L f₀).p).prod (source fair k (xorCausalPair L f₀).q))
          (fun xy => ((word₂ k (xorFlow L f₀ xy.1.1 xy.2.1 xy.1.2.1 xy.2.2.1),
            (xy.2.2.2 (xy.2.2.1, echo₂ xy.2.1 (xorFlow L f₀ xy.1.1 xy.2.1 xy.1.2.1 xy.2.2.1))).1),
            (xy.1.1, xy.1.2.1))) hbij2
        exact congrArg₂ (· - ·) ha.symm hb.symm
      rw [h1, h2]
  refine (Finset.sum_congr rfl fun f₀ _ => hterm f₀).trans ?_
  have havg : (∑ f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂, (L.joint.map L.f₀).pmf f₀ *
      cmi (condFiber L.joint
        (fun ω => (L.v₂c ω, ((fun i => (L.s ω i).2), L.k₂ ω), (L.k₁ ω, L.z₁ ω))) L.f₀
        (diracDist (L.v₂c ω₀, (fun _ => false, L.k₂ ω₀), (L.k₁ ω₀, L.z₁ ω₀))) f₀)
        Prod.fst (fun t => t.2.1) (fun t => t.2.2)) =
      cmi L.joint L.v₂c (fun ω => ((fun i => (L.s ω i).2), L.k₂ ω)) (fun ω => (L.f₀ ω, L.k₁ ω, L.z₁ ω)) := by
    rw [cmi_unfold]
    have hce : ∀ {α : Type} [Fintype α] (X : L.Sample → α) (fbX : ProbDist α),
        shannonEntropy (L.joint.map (fun ω => (X ω, L.f₀ ω))) - shannonEntropy (L.joint.map L.f₀) =
        ∑ f₀, (L.joint.map L.f₀).pmf f₀ * shannonEntropy (condFiber L.joint X L.f₀ fbX f₀) :=
      fun X fbX => condEnt_eq_avg L.joint X L.f₀ fbX
    have h1 := hce (fun ω => (L.v₂c ω, (L.k₁ ω, L.z₁ ω))) (diracDist (L.v₂c ω₀, (L.k₁ ω₀, L.z₁ ω₀)))
    have h2 := hce (fun ω => (((fun i => (L.s ω i).2), L.k₂ ω), (L.k₁ ω, L.z₁ ω)))
      (diracDist ((fun _ => false, L.k₂ ω₀), (L.k₁ ω₀, L.z₁ ω₀)))
    have h3 := hce (fun ω => (L.v₂c ω, ((fun i => (L.s ω i).2), L.k₂ ω), (L.k₁ ω, L.z₁ ω)))
      (diracDist (L.v₂c ω₀, (fun _ => false, L.k₂ ω₀), (L.k₁ ω₀, L.z₁ ω₀)))
    have h4 := hce (fun ω => (L.k₁ ω, L.z₁ ω)) (diracDist (L.k₁ ω₀, L.z₁ ω₀))
    have hcomb : shannonEntropy (L.joint.map (fun ω => (L.v₂c ω, (L.f₀ ω, L.k₁ ω, L.z₁ ω)))) +
        shannonEntropy (L.joint.map (fun ω => (((fun i => (L.s ω i).2), L.k₂ ω), (L.f₀ ω, L.k₁ ω, L.z₁ ω)))) -
        shannonEntropy (L.joint.map (fun ω => (L.v₂c ω, ((fun i => (L.s ω i).2), L.k₂ ω), (L.f₀ ω, L.k₁ ω, L.z₁ ω)))) -
        shannonEntropy (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.z₁ ω))) =
        (shannonEntropy (L.joint.map (fun ω => ((L.v₂c ω, (L.k₁ ω, L.z₁ ω)), L.f₀ ω))) - shannonEntropy (L.joint.map L.f₀)) +
        (shannonEntropy (L.joint.map (fun ω => ((((fun i => (L.s ω i).2), L.k₂ ω), (L.k₁ ω, L.z₁ ω)), L.f₀ ω))) - shannonEntropy (L.joint.map L.f₀)) -
        (shannonEntropy (L.joint.map (fun ω => ((L.v₂c ω, ((fun i => (L.s ω i).2), L.k₂ ω), (L.k₁ ω, L.z₁ ω)), L.f₀ ω))) - shannonEntropy (L.joint.map L.f₀)) -
        (shannonEntropy (L.joint.map (fun ω => ((L.k₁ ω, L.z₁ ω), L.f₀ ω))) - shannonEntropy (L.joint.map L.f₀)) := by
      have ha := shannonEntropy_map_comp_inj L.joint (fun ω => (L.v₂c ω, (L.f₀ ω, L.k₁ ω, L.z₁ ω)))
        (f := fun t => ((t.1, t.2.2), t.2.1)) (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2))
      have hb := shannonEntropy_map_comp_inj L.joint (fun ω => (((fun i => (L.s ω i).2), L.k₂ ω), (L.f₀ ω, L.k₁ ω, L.z₁ ω)))
        (f := fun t => ((t.1, t.2.2), t.2.1)) (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2))
      have hc := shannonEntropy_map_comp_inj L.joint (fun ω => (L.v₂c ω, ((fun i => (L.s ω i).2), L.k₂ ω), (L.f₀ ω, L.k₁ ω, L.z₁ ω)))
        (f := fun t => ((t.1, t.2.1, t.2.2.2), t.2.2.1)) (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 (Prod.ext h.1.2.1 (Prod.ext h.2 h.1.2.2)))
      have hd := shannonEntropy_map_comp_inj L.joint (fun ω => (L.f₀ ω, L.k₁ ω, L.z₁ ω))
        (f := fun t => (t.2, t.1)) (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
      rw [← ha, ← hb, ← hc, ← hd]; dsimp only [Function.comp_def]; ring
    rw [hcomb, h1, h2, h3, h4]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f₀ _ => ?_
    by_cases hpf : (L.joint.map L.f₀).pmf f₀ = 0
    · simp [hpf]
    · rw [← mul_add, ← mul_sub, ← mul_sub]; congr 1
      rw [cmi_unfold]
      have hproj : ∀ {α β : Type} [Fintype α] [Fintype β] (X : L.Sample → α) (g : α → β)
          (fbA : ProbDist α) (fbB : ProbDist β),
          (condFiber L.joint X L.f₀ fbA f₀).map g = condFiber L.joint (g ∘ X) L.f₀ fbB f₀ := by
        intro α β _ _ X g fbA fbB
        apply probDist_eq_of_pmf; intro b
        rw [condFiber_pmf_eq _ _ _ _ _ _ hpf]
        simp only [ProbDist.map]
        have hstep : ∀ a : α, (if g a = b then (condFiber L.joint X L.f₀ fbA f₀).pmf a else 0) =
            (∑ ω, if g a = b ∧ (X ω, L.f₀ ω) = (a, f₀) then L.joint.pmf ω else 0) / (L.joint.map L.f₀).pmf f₀ := by
          intro a; by_cases hga : g a = b
          · rw [if_pos hga, condFiber_pmf_eq _ _ _ _ _ _ hpf]; congr 1
            refine Finset.sum_congr rfl fun _ _ => by simp only [hga, true_and]; split <;> (try split) <;> first | rfl | contradiction
          · rw [if_neg hga]; symm; rw [div_eq_zero_iff]; left; refine Finset.sum_eq_zero fun ω _ => by simp [hga]
        refine (Finset.sum_congr rfl fun a _ => hstep a).trans ?_
        rw [← Finset.sum_div]; congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (X ω)]
        · by_cases h : g (X ω) = b ∧ L.f₀ ω = f₀ <;> simp [h]
        · intro a _ hne; exact ite_eq_right_iff.mpr fun heq =>
            False.elim (hne (Prod.mk.inj heq.2).1.symm)
        · intro h; exact absurd (mem_univ _) h
      let fb := diracDist (L.v₂c ω₀, ((fun _ : Fin k => false), L.k₂ ω₀), (L.k₁ ω₀, L.z₁ ω₀))
      have hp1 := hproj (fun ω => (L.v₂c ω, ((fun i => (L.s ω i).2), L.k₂ ω), (L.k₁ ω, L.z₁ ω)))
        (fun t => (t.1, t.2.2)) fb (diracDist (L.v₂c ω₀, (L.k₁ ω₀, L.z₁ ω₀)))
      have hp2 := hproj (fun ω => (L.v₂c ω, ((fun i => (L.s ω i).2), L.k₂ ω), (L.k₁ ω, L.z₁ ω)))
        (fun t => (t.2.1, t.2.2)) fb (diracDist ((fun _ => false, L.k₂ ω₀), (L.k₁ ω₀, L.z₁ ω₀)))
      have hp3 : (condFiber L.joint (fun ω => (L.v₂c ω, ((fun i => (L.s ω i).2), L.k₂ ω), (L.k₁ ω, L.z₁ ω))) L.f₀ fb f₀).map
          (fun t => (t.1, t.2.1, t.2.2)) =
          condFiber L.joint (fun ω => (L.v₂c ω, ((fun i => (L.s ω i).2), L.k₂ ω), (L.k₁ ω, L.z₁ ω))) L.f₀ fb f₀ := by
        apply probDist_eq_of_pmf; intro t; simp only [ProbDist.map]
        rw [Finset.sum_eq_single t]
        · simp
        · intro x _ hne; simp [hne]
        · intro h; exact absurd (mem_univ _) h
      have hp4 := hproj (fun ω => (L.v₂c ω, ((fun i => (L.s ω i).2), L.k₂ ω), (L.k₁ ω, L.z₁ ω)))
        (fun t => t.2.2) fb (diracDist (L.k₁ ω₀, L.z₁ ω₀))
      rw [hp1, hp2, hp3, hp4]; rfl
  rw [havg]
  have hdet_z2 : ∀ ω, L.joint.pmf ω ≠ 0 →
      L.z₂ ω = fun i => ((L.s ω i).2, L.k₁ ω i (fun j => L.z₁ ω ⟨j.1, j.2.trans i.2⟩)) := by
    intro ω hp
    have hstep : ∀ i : Fin k, general.stepPmf (L.k₁ ω) (L.k₂ ω) (L.traj ω) i ≠ 0 := by
      intro i hi; apply hp
      simp only [LlloyLaw.joint, trajDist, Finset.prod_eq_zero (mem_univ i) hi]; ring
    funext i
    have hs := hstep i
    simp only [stepPmf, general, diracDist] at hs
    have hdir := right_ne_zero_of_mul hs
    by_contra hne
    apply hdir; rw [ite_eq_right_iff]; intro heq
    exact False.elim (hne (Prod.mk.inj (Prod.mk.inj heq).2).2)
  rw [cmi_unfold, cmi_unfold]
  have h2 : shannonEntropy (L.joint.map (fun ω => (((fun i => (L.s ω i).2), L.k₂ ω), (L.f₀ ω, L.k₁ ω, L.z₁ ω)))) =
      shannonEntropy (L.joint.map (fun ω => ((L.k₂ ω, L.z₂ ω), (L.f₀ ω, L.k₁ ω, L.z₁ ω)))) := by
    have hsupp : L.joint.map (fun ω => ((L.k₂ ω, L.z₂ ω), (L.f₀ ω, L.k₁ ω, L.z₁ ω))) =
        (L.joint.map (fun ω => (((fun i => (L.s ω i).2), L.k₂ ω), (L.f₀ ω, L.k₁ ω, L.z₁ ω)))).map
          (fun t => ((t.1.2, fun i => (t.1.1 i, t.2.2.1 i (fun j => t.2.2.2 ⟨j.1, j.2.trans i.2⟩))), t.2)) := by
      rw [map_comp]
      refine map_congr_pmf _ _ _ fun ω hp => Prod.ext (Prod.ext rfl (hdet_z2 ω hp)) rfl
    rw [hsupp]
    exact (shannonEntropy_map_inj (L.joint.map (fun ω => (((fun i => (L.s ω i).2), L.k₂ ω), (L.f₀ ω, L.k₁ ω, L.z₁ ω))))
      (f := fun t => ((t.1.2, fun i => (t.1.1 i, t.2.2.1 i (fun j => t.2.2.2 ⟨j.1, j.2.trans i.2⟩))), t.2))
      (by
        rintro ⟨⟨a1, k1⟩, r1⟩ ⟨⟨a2, k2⟩, r2⟩ h
        simp only [Prod.mk.injEq] at h
        refine Prod.ext (Prod.ext ?_ h.1.1) h.2
        funext i; exact (Prod.mk.inj (congrFun h.1.2 i)).1)).symm
  have h3 : shannonEntropy (L.joint.map (fun ω => (L.v₂c ω, ((fun i => (L.s ω i).2), L.k₂ ω), (L.f₀ ω, L.k₁ ω, L.z₁ ω)))) =
      shannonEntropy (L.joint.map (fun ω => (L.v₂c ω, (L.k₂ ω, L.z₂ ω), (L.f₀ ω, L.k₁ ω, L.z₁ ω)))) := by
    have hsupp : L.joint.map (fun ω => (L.v₂c ω, (L.k₂ ω, L.z₂ ω), (L.f₀ ω, L.k₁ ω, L.z₁ ω))) =
        (L.joint.map (fun ω => (L.v₂c ω, ((fun i => (L.s ω i).2), L.k₂ ω), (L.f₀ ω, L.k₁ ω, L.z₁ ω)))).map
          (fun t => (t.1, (t.2.1.2, fun i => (t.2.1.1 i, t.2.2.2.1 i (fun j => t.2.2.2.2 ⟨j.1, j.2.trans i.2⟩))), t.2.2)) := by
      rw [map_comp]
      refine map_congr_pmf _ _ _ fun ω hp => Prod.ext rfl (Prod.ext (Prod.ext rfl (hdet_z2 ω hp)) rfl)
    rw [hsupp]
    exact (shannonEntropy_map_inj (L.joint.map (fun ω => (L.v₂c ω, ((fun i => (L.s ω i).2), L.k₂ ω), (L.f₀ ω, L.k₁ ω, L.z₁ ω))))
      (f := fun t => (t.1, (t.2.1.2, fun i => (t.2.1.1 i, t.2.2.2.1 i (fun j => t.2.2.2.2 ⟨j.1, j.2.trans i.2⟩))), t.2.2))
      (by
        rintro ⟨v1, ⟨a1, k1⟩, r1⟩ ⟨v2, ⟨a2, k2⟩, r2⟩ h
        simp only [Prod.mk.injEq] at h
        refine Prod.ext h.1 (Prod.ext (Prod.ext ?_ h.2.1.1) h.2.2)
        funext i; exact (Prod.mk.inj (congrFun h.2.1.2 i)).1)).symm
  rw [h2, h3]

private theorem llloy_diff₂ {k : ℕ} (L : LlloyLaw general k) :
    condEnt L.joint (fun ω i => (L.z₁ ω i).2) (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω, fun i => (L.s ω i).1)) -
      condEnt L.joint (fun ω i => (L.z₁ ω i).2) (fun ω => (L.f₀ ω, L.k₁ ω, fun i => (L.s ω i).1)) =
      cmi L.joint L.u₂ L.z₁ (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω)) := by
  have hz1_eq : cmi L.joint L.u₂ L.z₁ (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω)) =
      cmi L.joint L.u₂ (fun ω => ((fun i => (L.s ω i).1), (fun i => (L.z₁ ω i).2))) (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω)) := by
    have hsupp : L.joint.map (fun ω => (L.u₂ ω, L.z₁ ω, (L.u ω, L.u₁ ω, L.k₁ ω))) =
        (L.joint.map (fun ω => (L.u₂ ω, ((fun i => (L.s ω i).1), (fun i => (L.z₁ ω i).2)), (L.u ω, L.u₁ ω, L.k₁ ω)))).map
          (fun t => (t.1, (fun i => (t.2.1.1 i, t.2.1.2 i)), t.2.2)) := by
      rw [map_comp]
      refine map_congr_pmf _ _ _ fun ω hp => by
        dsimp only [Function.comp_def]
        refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
        change L.z₁ ω i = ((L.s ω i).1, (L.z₁ ω i).2)
        have hi := congrFun (llloy_pos_traj hp).2.1 i
        rw [hi]; rfl
    rw [cmi, hsupp, map_comp]
    exact cmi_map_inj L.joint L.u₂ (fun ω => ((fun i => (L.s ω i).1), (fun i => (L.z₁ ω i).2)))
      (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω)) id (fun p i => (p.1 i, p.2 i)) id
      Function.injective_id
      (fun a b h => Prod.ext (funext fun i => (Prod.mk.inj (congrFun h i)).1)
        (funext fun i => (Prod.mk.inj (congrFun h i)).2))
      Function.injective_id
  rw [hz1_eq, cmi_chain, llloy_a1_indep_u2 L, zero_add, cmi_symm, cmi_eq_condEnt_sub]
  have hre1 : condEnt L.joint (fun ω i => (L.z₁ ω i).2) (fun ω => ((fun i => (L.s ω i).1), L.u ω, L.u₁ ω, L.k₁ ω)) =
      condEnt L.joint (fun ω i => (L.z₁ ω i).2) (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω, fun i => (L.s ω i).1)) := by
    unfold condEnt
    have h1 := shannonEntropy_map_comp_inj L.joint (fun ω => ((fun i => (L.z₁ ω i).2), (L.u ω, L.u₁ ω, L.k₁ ω, fun i => (L.s ω i).1)))
      (f := fun t => (t.1, t.2.2.2.2, t.2.1, t.2.2.1, t.2.2.2.1))
      (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2.1 (Prod.ext h.2.2.2.1 (Prod.ext h.2.2.2.2 h.2.1))))
    have h2 := shannonEntropy_map_comp_inj L.joint (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω, fun i => (L.s ω i).1))
      (f := fun t => (t.2.2.2, t.1, t.2.1, t.2.2.1))
      (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.2.2.1 (Prod.ext h.2.2.2 h.1)))
    rw [← h1, ← h2]; rfl
  have hre2 : condEnt L.joint (fun ω i => (L.z₁ ω i).2) (fun ω => (L.u₂ ω, (fun i => (L.s ω i).1), L.u ω, L.u₁ ω, L.k₁ ω)) =
      condEnt L.joint (fun ω i => (L.z₁ ω i).2) (fun ω => (L.f₀ ω, L.k₁ ω, fun i => (L.s ω i).1)) := by
    unfold condEnt
    have h1 := shannonEntropy_map_comp_inj L.joint (fun ω => ((fun i => (L.z₁ ω i).2), (L.f₀ ω, L.k₁ ω, fun i => (L.s ω i).1)))
      (f := fun t => (t.1, t.2.1.2.2, t.2.2.2, t.2.1.1, t.2.1.2.1, t.2.2.1))
      (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext (Prod.ext h.2.2.2.1 (Prod.ext h.2.2.2.2.1 h.2.1)) (Prod.ext h.2.2.2.2.2 h.2.2.1)))
    have h2 := shannonEntropy_map_comp_inj L.joint (fun ω => (L.f₀ ω, L.k₁ ω, fun i => (L.s ω i).1))
      (f := fun t => (t.1.2.2, t.2.2, t.1.1, t.1.2.1, t.2.1))
      (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.2.2.1 (Prod.ext h.2.2.2.1 h.1)) (Prod.ext h.2.2.2.2 h.2.1))
    rw [← h1, ← h2]; rfl
  rw [hre1, hre2]

/-- Field 7 of `publicTestsOfLlloy_eq`: `(publicTestsOfLlloy L).test.crib₂ = L.tests.crib₂`. -/
theorem publicTestsOfLlloy_crib₂ {k : ℕ} (L : LlloyLaw general k) :
    (publicTestsOfLlloy L).test.crib₂ = L.tests.crib₂ := by
  dsimp only [PublicTests.test, publicTestsOfLlloy, LlloyLaw.tests]
  have hwb : (wordLaw L.joint (fun ω i => (L.z₁ ω i).2)
      (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω, fun i => (L.s ω i).1))).bits =
      condEnt L.joint (fun ω i => (L.z₁ ω i).2)
        (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω, fun i => (L.s ω i).1)) :=
    wordLaw_bits L.joint (fun ω i => (L.z₁ ω i).2)
      (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω, fun i => (L.s ω i).1))
  have hsf2 := sum_map_equivFin (L.joint.map L.f₀) (fun f₀ =>
    Projection.fine₂ (F := (xorCausalPair L f₀).frame
      (fun r out rec => L.est₁ rec.2.1 f₀.2.2 (echo₁ rec.1 out.1) out.2.2 r)
      (fun r out rec => L.est₂ rec.2.1 f₀.2.1 (echo₂ rec.1 out.1) out.2.1 r)))
  have hsc2 := sum_map_equivFin (L.joint.map L.f₀) (fun f₀ =>
    ((xorCausalPair L f₀).project
      (fun r out rec => L.est₁ rec.2.1 f₀.2.2 (echo₁ rec.1 out.1) out.2.2 r)
      (fun r out rec => L.est₂ rec.2.1 f₀.2.1 (echo₂ rec.1 out.1) out.2.1 r)
      (fun out rec₂ a₁ => (rec₂.2.1, (outY k out.1, fun r => (a₁ r, rec₂.1 r)), out.2.1, out.2.2,
        (rec₂.2.2 (rec₂.2.1, echo₂ rec₂.1 out.1)).2))
      (fun out rec₁ a₂ => (rec₁.2.1, (outY k out.1, fun r => (rec₁.1 r, a₂ r)), out.2.1, out.2.2,
        (rec₁.2.2 (rec₁.2.1, echo₁ rec₁.1 out.1)).2))).common₂)
  have hfine2' := hsf2.trans (llloy_fine₂ L)
  have hcommon2' := hsc2.trans (llloy_common₂ L)
  have hdiff2 := llloy_diff₂ L
  exact (congrArg₂ (· - ·) (congrArg₂ (· - ·) hwb hfine2') hcommon2').trans
    (congrArg (· - _) hdiff2)

end Xor

-- Standard-axiom guard
open Lean in
run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for decl in [
    `InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor.publicTestsOfLlloy_crib₂
  ] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      if ax ∉ allowed then
        throwError "{decl} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
