import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorPublicDef
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.DialogueEnt
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorSingleProof
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PublicBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Known.Operational EntropyChain CondDist DialogueEnt GeneralChannel Dialogue Record Packing Strategy
open scoped Classical

namespace Xor

/-- For any LLLOY law L on the k-use XOR-AND channel, the marginal of f₀ = (u, u₁, u₂)
is the product pU(u) * pU₁(u)(u₁) * pU₂(u)(u₂). -/
theorem llloy_map_f0_pmf {k : ℕ} (L : LlloyLaw general k)
    (f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂) :
    (L.joint.map L.f₀).pmf f₀ =
      L.pU.pmf f₀.1 * (L.pU₁ f₀.1).pmf f₀.2.1 * (L.pU₂ f₀.1).pmf f₀.2.2 := by
  rcases f₀ with ⟨u, u₁, u₂⟩
  simp only [ProbDist.map, LlloyLaw.joint, LlloyLaw.Sample, LlloyLaw.f₀, LlloyLaw.u,
    LlloyLaw.u₁, LlloyLaw.u₂, LlloyLaw.k₁, LlloyLaw.k₂, LlloyLaw.traj, LlloyLaw.z₁, LlloyLaw.z₂,
    LlloyLaw.v₁c, LlloyLaw.v₁p, LlloyLaw.v₂c, LlloyLaw.v₂p]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single u₁]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single u₂]
      · simp only [↓reduceIte]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type (α₁ := Strat general.Z₂ general.X₂ k)]
        simp_rw [Fintype.sum_prod_type (α₁ := Traj general k)]
        simp_rw [Fintype.sum_prod_type (α₁ := Fin L.nV₁c × Fin L.nV₁p)]
        simp only [Prod.mk.eta, ← mul_sum, ProbDist.sum_one, mul_one]
      · intro u₂' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (mem_univ _) h
    · intro u₁' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (mem_univ _) h
  · intro u' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (mem_univ _) h

/-- Fundamental coupling via `Packing.strategy_tables` and `xor_trajDist_pmf`:
for each public triple f₀, any expectation over the CausalPair frame (with private
random compression tables) equals the conditional expectation under L.joint given F₀ = f₀. -/
theorem frame_expect_eq_cond {k : ℕ} (L : LlloyLaw general k)
    (f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
    (φ : Record (Strat general.Z₁ general.X₁ k) Bool k →
         Record (Strat general.Z₂ general.X₂ k) Bool k →
         (Fin L.nV₁c × Fin L.nV₁p) × (Fin L.nV₂c × Fin L.nV₂p) → ℝ) :
    let P := xorCausalPair L f₀
    let pf := (L.joint.map L.f₀).pmf f₀
    pf * average (source fair k P.p) (source fair k P.q) (fun x y =>
      let h := xorFlow L f₀ x.1 y.1 x.2.1 y.2.1
      φ (x.1, x.2.1) (y.1, y.2.1)
        (x.2.2 (x.2.1, echo₁ x.1 h), y.2.2 (y.2.1, echo₂ y.1 h))) =
    ∑ ω : L.Sample, if L.f₀ ω = f₀ then
      L.joint.pmf ω *
        φ (fun i => (L.s ω i).1, L.k₁ ω) (fun i => (L.s ω i).2, L.k₂ ω)
          ((L.v₁c ω, L.v₁p ω), (L.v₂c ω, L.v₂p ω))
    else 0 := by
  intro P pf
  have hst := strategy_tables fair fair (L.pK₁ (f₀.1, f₀.2.1)) (L.pK₂ (f₀.1, f₀.2.2))
    (fun ix : Strat general.Z₁ general.X₁ k × (Fin k → general.Z₁) =>
      L.pV₁ (f₀.1, f₀.2.1, f₀.2.2, ix.1, ix.2))
    (fun iy : Strat general.Z₂ general.X₂ k × (Fin k → general.Z₂) =>
      L.pV₂ (f₀.1, f₀.2.1, f₀.2.2, iy.1, iy.2))
    (fun x y => (x.2, echo₁ x.1 (xorFlow L f₀ x.1 y.1 x.2 y.2)))
    (fun x y => (y.2, echo₂ y.1 (xorFlow L f₀ x.1 y.1 x.2 y.2)))
    φ
  refine (congrArg (pf * ·) hst).trans ?_
  rcases f₀ with ⟨u, u₁, u₂⟩
  have hpf : pf = L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ :=
    llloy_map_f0_pmf L (u, u₁, u₂)
  rw [hpf]
  -- Expand RHS by summing over u, u₁, u₂, k₁, k₂, traj, v₁, v₂
  symm
  simp only [LlloyLaw.joint, LlloyLaw.Sample, LlloyLaw.f₀, LlloyLaw.u, LlloyLaw.u₁, LlloyLaw.u₂,
    LlloyLaw.k₁, LlloyLaw.k₂, LlloyLaw.traj, LlloyLaw.s, LlloyLaw.z₁, LlloyLaw.z₂,
    LlloyLaw.v₁c, LlloyLaw.v₁p, LlloyLaw.v₂c, LlloyLaw.v₂p]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single u₁]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single u₂]
      · simp only [↓reduceIte]
        -- Collapse traj sum using xor_trajDist_pmf
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type (α₁ := Strat general.Z₂ general.X₂ k)]
        simp_rw [Fintype.sum_prod_type (α₁ := Traj general k)]
        -- Re-index Traj general k by (a₁, a₂) on support
        have htraj : ∀ k₁ k₂,
            ∑ t : Traj general k, ∑ v : (Fin L.nV₁c × Fin L.nV₁p) × (Fin L.nV₂c × Fin L.nV₂p),
              (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
                (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ *
                (general.trajDist k₁ k₂).pmf t *
                (L.pV₁ (u, u₁, u₂, k₁, t.2.2.1)).pmf (v.1.1, v.1.2) *
                (L.pV₂ (u, u₁, u₂, k₂, t.2.2.2)).pmf (v.2.1, v.2.2)) *
              φ (fun i => (t.1 i).1, k₁) (fun i => (t.1 i).2, k₂) (v.1, v.2) =
            ∑ a₁ : Fin k → Bool, ∑ a₂ : Fin k → Bool,
              let h := xorFlow L (u, u₁, u₂) a₁ a₂ k₁ k₂
              (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
                ((Bridge.iidDist fair k).pmf a₁ * (L.pK₁ (u, u₁)).pmf k₁) *
                ((Bridge.iidDist fair k).pmf a₂ * (L.pK₂ (u, u₂)).pmf k₂)) *
              mean ((L.pV₁ (u, u₁, u₂, k₁, echo₁ a₁ h)).prod (L.pV₂ (u, u₁, u₂, k₂, echo₂ a₂ h)))
                (φ (a₁, k₁) (a₂, k₂)) := by
          intro k₁ k₂
          -- Every t with nonzero trajDist has t = xorTraj a₁ a₂ h
          have hstep : ∀ t : Traj general k,
              (∑ v : (Fin L.nV₁c × Fin L.nV₁p) × (Fin L.nV₂c × Fin L.nV₂p),
                (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
                  (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ *
                  (general.trajDist k₁ k₂).pmf t *
                  (L.pV₁ (u, u₁, u₂, k₁, t.2.2.1)).pmf (v.1.1, v.1.2) *
                  (L.pV₂ (u, u₁, u₂, k₂, t.2.2.2)).pmf (v.2.1, v.2.2)) *
                φ (fun i => (t.1 i).1, k₁) (fun i => (t.1 i).2, k₂) (v.1, v.2)) =
              ∑ a₁ : Fin k → Bool, ∑ a₂ : Fin k → Bool,
                if t = xorTraj a₁ a₂ (xorFlow L (u, u₁, u₂) a₁ a₂ k₁ k₂) then
                  (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
                    ((Bridge.iidDist fair k).pmf a₁ * (L.pK₁ (u, u₁)).pmf k₁) *
                    ((Bridge.iidDist fair k).pmf a₂ * (L.pK₂ (u, u₂)).pmf k₂)) *
                  mean ((L.pV₁ (u, u₁, u₂, k₁, echo₁ a₁ (xorFlow L (u, u₁, u₂) a₁ a₂ k₁ k₂))).prod
                    (L.pV₂ (u, u₁, u₂, k₂, echo₂ a₂ (xorFlow L (u, u₁, u₂) a₁ a₂ k₁ k₂))))
                    (φ (a₁, k₁) (a₂, k₂))
                else 0 := by
            intro t
            rw [Finset.sum_eq_single (fun i => (t.1 i).1)]
            · rw [Finset.sum_eq_single (fun i => (t.1 i).2)]
              · rw [xor_trajDist_pmf L (u, u₁, u₂) k₁ k₂ t]
                by_cases ht : t = xorTraj (fun i => (t.1 i).1) (fun i => (t.1 i).2)
                    (xorFlow L (u, u₁, u₂) (fun i => (t.1 i).1) (fun i => (t.1 i).2) k₁ k₂)
                · rw [if_pos ht, if_pos ht]
                  have hz1 : t.2.2.1 = echo₁ (fun i => (t.1 i).1)
                      (xorFlow L (u, u₁, u₂) (fun i => (t.1 i).1) (fun i => (t.1 i).2) k₁ k₂) := by
                    rw [ht]; rfl
                  have hz2 : t.2.2.2 = echo₂ (fun i => (t.1 i).2)
                      (xorFlow L (u, u₁, u₂) (fun i => (t.1 i).1) (fun i => (t.1 i).2) k₁ k₂) := by
                    rw [ht]; rfl
                  rw [hz1, hz2]
                  simp only [mean, ProbDist.prod, mul_sum]
                  refine Finset.sum_congr rfl fun v _ => by ring
                · rw [if_neg ht, if_neg ht]
                  refine Finset.sum_eq_zero fun v _ => by ring
              · intro a₂ _ hne
                rw [if_neg]
                intro ht; apply hne
                funext i; exact congrArg Prod.snd (congrFun (congrArg Prod.fst ht) i).symm
              · intro h; exact absurd (mem_univ _) h
            · intro a₁ _ hne
              refine Finset.sum_eq_zero fun a₂ _ => ?_
              rw [if_neg]
              intro ht; apply hne
              funext i; exact congrArg Prod.fst (congrFun (congrArg Prod.fst ht) i).symm
            · intro h; exact absurd (mem_univ _) h
          refine (Finset.sum_congr rfl fun t _ => hstep t).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_eq_single (xorTraj a₁ a₂ (xorFlow L (u, u₁, u₂) a₁ a₂ k₁ k₂))]
          · simp
          · intro t _ hne; simp [hne]
          · intro h; exact absurd (mem_univ _) h
        refine (Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => htraj k₁ k₂).trans ?_
        -- Match with pf * mean (source fair k pK₁) (fun x => mean (source fair k pK₂) ...)
        symm
        change (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂) *
          (∑ x : Record (Strat general.Z₁ general.X₁ k) Bool k,
            (source fair k (L.pK₁ (u, u₁))).pmf x *
            (∑ y : Record (Strat general.Z₂ general.X₂ k) Bool k,
              (source fair k (L.pK₂ (u, u₂))).pmf y *
              mean ((L.pV₁ (u, u₁, u₂, x.2, echo₁ x.1 (xorFlow L (u, u₁, u₂) x.1 y.1 x.2 y.2))).prod
                (L.pV₂ (u, u₁, u₂, y.2, echo₂ y.1 (xorFlow L (u, u₁, u₂) x.1 y.1 x.2 y.2))))
                (φ x y))) = _
        rw [Fintype.sum_prod_type (α₁ := Fin k → Bool)]
        simp_rw [Fintype.sum_prod_type (α₁ := Fin k → Bool), source, ProbDist.prod, mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        refine (Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun a₁ _ =>
          Finset.sum_congr rfl fun a₂ _ => by ring
      · intro u₂' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (mem_univ _) h
    · intro u₁' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (mem_univ _) h
  · intro u' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (mem_univ _) h

/-- Helper: map of (F.left.prod F.right) equals condFiber of L.joint given F₀ = f₀. -/
theorem frame_map_eq_condFiber {k : ℕ} {α : Type} [Fintype α]
    (L : LlloyLaw general k) (f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
    (hpf : (L.joint.map L.f₀).pmf f₀ ≠ 0) (fb : ProbDist α)
    (g : Record (Strat general.Z₁ general.X₁ k) Bool k →
         Record (Strat general.Z₂ general.X₂ k) Bool k →
         (Fin L.nV₁c × Fin L.nV₁p) × (Fin L.nV₂c × Fin L.nV₂p) → α)
    (G : L.Sample → α)
    (hG : ∀ ω, L.joint.pmf ω ≠ 0 → L.f₀ ω = f₀ →
      G ω = g (fun i => (L.s ω i).1, L.k₁ ω) (fun i => (L.s ω i).2, L.k₂ ω)
        ((L.v₁c ω, L.v₁p ω), (L.v₂c ω, L.v₂p ω))) :
    let P := xorCausalPair L f₀
    ((source fair k P.p).prod (source fair k P.q)).map (fun xy =>
      let h := xorFlow L f₀ xy.1.1 xy.2.1 xy.1.2.1 xy.2.2.1
      g (xy.1.1, xy.1.2.1) (xy.2.1, xy.2.2.1)
        (xy.1.2.2 (xy.1.2.1, echo₁ xy.1.1 h), xy.2.2.2 (xy.2.2.1, echo₂ xy.2.1 h))) =
    condFiber L.joint G L.f₀ fb f₀ := by
  intro P
  apply probDist_eq_of_pmf; intro a
  rw [condFiber_pmf_eq _ _ _ _ _ _ hpf]
  apply (mul_left_cancel₀ hpf)
  rw [mul_div_cancel₀ _ hpf]
  have hfe := frame_expect_eq_cond L f₀ (fun x y v => if g x y v = a then (1 : ℝ) else 0)
  have hlhs : (((source fair k P.p).prod (source fair k P.q)).map (fun xy =>
      let h := xorFlow L f₀ xy.1.1 xy.2.1 xy.1.2.1 xy.2.2.1
      g (xy.1.1, xy.1.2.1) (xy.2.1, xy.2.2.1)
        (xy.1.2.2 (xy.1.2.1, echo₁ xy.1.1 h), xy.2.2.2 (xy.2.2.1, echo₂ xy.2.1 h)))).pmf a =
      average (source fair k P.p) (source fair k P.q) (fun x y =>
        let h := xorFlow L f₀ x.1 y.1 x.2.1 y.2.1
        if g (x.1, x.2.1) (y.1, y.2.1)
          (x.2.2 (x.2.1, echo₁ x.1 h), y.2.2 (y.2.1, echo₂ y.1 h)) = a then 1 else 0) := by
    simp only [ProbDist.map, ProbDist.prod, average]
    rw [Fintype.sum_prod_type (α₁ := Record P.M Bool k)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine Finset.sum_congr rfl fun y _ => by split <;> ring
  rw [hlhs, hfe]
  simp only [ProbDist.map, Prod.mk.injEq]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hp : L.joint.pmf ω = 0
  · simp [hp]
  · by_cases hf : L.f₀ ω = f₀
    · rw [if_pos hf, ← hG ω hp hf]
      by_cases hga : G ω = a <;> simp [hga, hf]
    · simp [hf]

/-- On support of L.joint, the trajectory components agree with xorFlow. -/
theorem llloy_pos_traj {k : ℕ} {L : LlloyLaw general k} {ω : L.Sample}
    (hp : L.joint.pmf ω ≠ 0) :
    let h := xorFlow L (L.f₀ ω) (fun i => (L.s ω i).1) (fun i => (L.s ω i).2) (L.k₁ ω) (L.k₂ ω)
    L.y ω = outY k h ∧
    L.z₁ ω = echo₁ (fun i => (L.s ω i).1) h ∧
    L.z₂ ω = echo₂ (fun i => (L.s ω i).2) h := by
  have htr : (general.trajDist (L.k₁ ω) (L.k₂ ω)).pmf (L.traj ω) ≠ 0 := by
    intro h0; apply hp
    simp only [LlloyLaw.joint, h0]; ring
  rw [xor_trajDist_pmf L (L.f₀ ω) (L.k₁ ω) (L.k₂ ω) (L.traj ω)] at htr
  have heq : L.traj ω = xorTraj (fun i => (L.s ω i).1) (fun i => (L.s ω i).2)
      (xorFlow L (L.f₀ ω) (fun i => (L.s ω i).1) (fun i => (L.s ω i).2) (L.k₁ ω) (L.k₂ ω)) := by
    by_contra hne; exact htr (if_neg hne)
  exact ⟨congrArg (fun t : Traj general k => t.2.1) heq,
         congrArg (fun t : Traj general k => t.2.2.1) heq,
         congrArg (fun t : Traj general k => t.2.2.2) heq⟩

/-- Physical outgoing word of User 1 in Duplex matches word₁ of xorFlow. -/
theorem duplex_physical_left_iff {k : ℕ} (L : LlloyLaw general k)
    (f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
    (x z : Record (xorCausalPair L f₀).M Bool k) (y : Record (xorCausalPair L f₀).N Bool k) :
    ((xorCausalPair L f₀).duplex.tree k []).physical z y =
      ((xorCausalPair L f₀).duplex.tree k []).physical x y ↔
    word₁ k (xorFlow L f₀ z.1 y.1 z.2.1 y.2.1) =
      word₁ k (xorFlow L f₀ x.1 y.1 x.2.1 y.2.1) := by
  let D := (xorCausalPair L f₀).duplex
  have h1 : ∀ u : Record (xorCausalPair L f₀).M Bool k,
      (D.tree k []).physical u y = (D.flow (D.f u) (D.g y) k []).map (fun t => t.1.val) := by
    intro u
    unfold Dialogue.physical
    rw [D.sent_left u y k []]
    simp [List.dropLast_append_of_ne_nil]
  rw [h1 z, h1 x]
  have hlen : ∀ u : Record (xorCausalPair L f₀).M Bool k,
      (D.flow (D.f u) (D.g y) k []).length = k := fun u => D.size (D.f u) (D.g y) k []
  constructor
  · intro heq
    funext i
    have hi : i.1 < ((D.flow (D.f z) (D.g y) k []).map (fun t => t.1.val)).length := by
      simp [hlen z, i.2]
    have hget := congrArg (fun l => l.getD i.1 0) heq
    simp only [word₁, bitAt, xorFlow, List.reverse_reverse]
    have hg : ∀ u : Record (xorCausalPair L f₀).M Bool k,
        ((D.flow (D.f u) (D.g y) k []).getD i.1 (0, 0)).1.val =
        ((D.flow (D.f u) (D.g y) k []).map (fun t => t.1.val)).getD i.1 0 := by
      intro u
      have hu : i.1 < (D.flow (D.f u) (D.g y) k []).length := by rw [hlen u]; exact i.2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu,
        List.getElem?_eq_getElem (show i.1 < ((D.flow (D.f u) (D.g y) k []).map (fun t => t.1.val)).length by simp [hu]),
        Option.getD_some, List.getElem_map]
    change decide (((D.flow (D.f z) (D.g y) k []).getD i.1 (0, 0)).1.val = 1) =
           decide (((D.flow (D.f x) (D.g y) k []).getD i.1 (0, 0)).1.val = 1)
    rw [hg z, hg x, hget]
  · intro heq
    apply List.ext_getElem
    · simp [hlen z, hlen x]
    · intro i h1 h2
      have hik : i < k := by simpa [hlen z] using h1
      have hwi := congrFun heq ⟨i, hik⟩
      simp only [word₁, bitAt, xorFlow, List.reverse_reverse] at hwi
      have hg : ∀ u : Record (xorCausalPair L f₀).M Bool k,
          (D.flow (D.f u) (D.g y) k []).getD i (0, 0) =
          (D.flow (D.f u) (D.g y) k [])[i]'(by rw [hlen u]; exact hik) := by
        intro u; simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i < (D.flow (D.f u) (D.g y) k []).length by rw [hlen u]; exact hik),
          Option.getD_some]
      change decide (((D.flow (D.f z) (D.g y) k []).getD i (0, 0)).1.val = 1) =
             decide (((D.flow (D.f x) (D.g y) k []).getD i (0, 0)).1.val = 1) at hwi
      rw [hg z, hg x] at hwi
      have hfin : ((D.flow (D.f z) (D.g y) k [])[i]'(by rw [hlen z]; exact hik)).1 =
                  ((D.flow (D.f x) (D.g y) k [])[i]'(by rw [hlen x]; exact hik)).1 := by
        rw [← b2f_dec ((D.flow (D.f z) (D.g y) k [])[i]'(by rw [hlen z]; exact hik)).1,
            ← b2f_dec ((D.flow (D.f x) (D.g y) k [])[i]'(by rw [hlen x]; exact hik)).1, hwi]
      simp [List.getElem_map, hfin]

/-- Full outgoing word (physical + v₁c) of User 1 in Duplex matches (word₁, v₁c). -/
theorem duplex_sent_left_iff {k : ℕ} (L : LlloyLaw general k)
    (f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
    (x z : Record (xorCausalPair L f₀).M Bool k) (y : Record (xorCausalPair L f₀).N Bool k) :
    ((xorCausalPair L f₀).duplex.tree k []).sent z y =
      ((xorCausalPair L f₀).duplex.tree k []).sent x y ↔
    (word₁ k (xorFlow L f₀ z.1 y.1 z.2.1 y.2.1),
      z.2.2 (z.2.1, echo₁ z.1 (xorFlow L f₀ z.1 y.1 z.2.1 y.2.1)) |>.1) =
    (word₁ k (xorFlow L f₀ x.1 y.1 x.2.1 y.2.1),
      x.2.2 (x.2.1, echo₁ x.1 (xorFlow L f₀ x.1 y.1 x.2.1 y.2.1)) |>.1) := by
  let D := (xorCausalPair L f₀).duplex
  rw [D.sent_left z y k [], D.sent_left x y k []]
  have hlen : ((D.flow (D.f z) (D.g y) k []).map (fun t => t.1.val)).length =
      ((D.flow (D.f x) (D.g y) k []).map (fun t => t.1.val)).length := by
    simp [D.size]
  have happ : (List.map (fun t => t.1.val) (D.flow (D.f z) (D.g y) k []) ++
        [(D.v ((D.flow (D.f z) (D.g y) k []).reverse ++ []) z).val] =
      List.map (fun t => t.1.val) (D.flow (D.f x) (D.g y) k []) ++
        [(D.v ((D.flow (D.f x) (D.g y) k []).reverse ++ []) x).val]) ↔
      (List.map (fun t => t.1.val) (D.flow (D.f z) (D.g y) k []) =
        List.map (fun t => t.1.val) (D.flow (D.f x) (D.g y) k []) ∧
      [(D.v ((D.flow (D.f z) (D.g y) k []).reverse ++ []) z).val] =
        [(D.v ((D.flow (D.f x) (D.g y) k []).reverse ++ []) x).val]) :=
    ⟨fun h => List.append_inj h hlen, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  rw [happ]
  simp only [List.cons.injEq, and_true, List.append_nil, Prod.mk.injEq, Fin.val_inj]
  have hphys := duplex_physical_left_iff L f₀ x z y
  have h1 : ∀ u : Record (xorCausalPair L f₀).M Bool k,
      (D.tree k []).physical u y = (D.flow (D.f u) (D.g y) k []).map (fun t => t.1.val) := by
    intro u; unfold Dialogue.physical; rw [D.sent_left u y k []]; simp [List.dropLast_append_of_ne_nil]
  rw [h1 z, h1 x] at hphys
  rw [hphys]; rfl

/-- Physical outgoing word of User 2 in mirror Duplex matches word₂ of xorFlow. -/
theorem duplex_physical_right_iff {k : ℕ} (L : LlloyLaw general k)
    (f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
    (y z : Record (xorCausalPair L f₀).N Bool k) (x : Record (xorCausalPair L f₀).M Bool k) :
    ((xorCausalPair L f₀).duplex.tree k []).mirror.physical z x =
      ((xorCausalPair L f₀).duplex.tree k []).mirror.physical y x ↔
    word₂ k (xorFlow L f₀ x.1 z.1 x.2.1 z.2.1) =
      word₂ k (xorFlow L f₀ x.1 y.1 x.2.1 y.2.1) := by
  let D := (xorCausalPair L f₀).duplex
  have h1 : ∀ u : Record (xorCausalPair L f₀).N Bool k,
      (D.tree k []).mirror.physical u x = (D.flow (D.f x) (D.g u) k []).map (fun t => t.2.val) := by
    intro u; unfold Dialogue.physical; rw [D.sent_right x u k []]; simp [List.dropLast_append_of_ne_nil]
  rw [h1 z, h1 y]
  have hlen : ∀ u : Record (xorCausalPair L f₀).N Bool k,
      (D.flow (D.f x) (D.g u) k []).length = k := fun u => D.size (D.f x) (D.g u) k []
  constructor
  · intro heq
    funext i
    have hget := congrArg (fun l => l.getD i.1 0) heq
    simp only [word₂, bitAt, xorFlow, List.reverse_reverse]
    have hg : ∀ u : Record (xorCausalPair L f₀).N Bool k,
        ((D.flow (D.f x) (D.g u) k []).getD i.1 (0, 0)).2.val =
        ((D.flow (D.f x) (D.g u) k []).map (fun t => t.2.val)).getD i.1 0 := by
      intro u
      have hu : i.1 < (D.flow (D.f x) (D.g u) k []).length := by rw [hlen u]; exact i.2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu,
        List.getElem?_eq_getElem (show i.1 < ((D.flow (D.f x) (D.g u) k []).map (fun t => t.2.val)).length by simp [hu]),
        Option.getD_some, List.getElem_map]
    change decide (((D.flow (D.f x) (D.g z) k []).getD i.1 (0, 0)).2.val = 1) =
           decide (((D.flow (D.f x) (D.g y) k []).getD i.1 (0, 0)).2.val = 1)
    rw [hg z, hg y, hget]
  · intro heq
    apply List.ext_getElem
    · simp [hlen z, hlen y]
    · intro i h1 h2
      have hik : i < k := by simpa [hlen z] using h1
      have hwi := congrFun heq ⟨i, hik⟩
      simp only [word₂, bitAt, xorFlow, List.reverse_reverse] at hwi
      have hg : ∀ u : Record (xorCausalPair L f₀).N Bool k,
          (D.flow (D.f x) (D.g u) k []).getD i (0, 0) =
          (D.flow (D.f x) (D.g u) k [])[i]'(by rw [hlen u]; exact hik) := by
        intro u; simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i < (D.flow (D.f x) (D.g u) k []).length by rw [hlen u]; exact hik),
          Option.getD_some]
      change decide (((D.flow (D.f x) (D.g z) k []).getD i (0, 0)).2.val = 1) =
             decide (((D.flow (D.f x) (D.g y) k []).getD i (0, 0)).2.val = 1) at hwi
      rw [hg z, hg y] at hwi
      have hfin : ((D.flow (D.f x) (D.g z) k [])[i]'(by rw [hlen z]; exact hik)).2 =
                  ((D.flow (D.f x) (D.g y) k [])[i]'(by rw [hlen y]; exact hik)).2 := by
        rw [← b2f_dec ((D.flow (D.f x) (D.g z) k [])[i]'(by rw [hlen z]; exact hik)).2,
            ← b2f_dec ((D.flow (D.f x) (D.g y) k [])[i]'(by rw [hlen y]; exact hik)).2, hwi]
      simp [List.getElem_map, hfin]

/-- Full outgoing word (physical + v₂c) of User 2 in mirror Duplex matches (word₂, v₂c). -/
theorem duplex_sent_right_iff {k : ℕ} (L : LlloyLaw general k)
    (f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
    (y z : Record (xorCausalPair L f₀).N Bool k) (x : Record (xorCausalPair L f₀).M Bool k) :
    ((xorCausalPair L f₀).duplex.tree k []).mirror.sent z x =
      ((xorCausalPair L f₀).duplex.tree k []).mirror.sent y x ↔
    (word₂ k (xorFlow L f₀ x.1 z.1 x.2.1 z.2.1),
      z.2.2 (z.2.1, echo₂ z.1 (xorFlow L f₀ x.1 z.1 x.2.1 z.2.1)) |>.1) =
    (word₂ k (xorFlow L f₀ x.1 y.1 x.2.1 y.2.1),
      y.2.2 (y.2.1, echo₂ y.1 (xorFlow L f₀ x.1 y.1 x.2.1 y.2.1)) |>.1) := by
  let D := (xorCausalPair L f₀).duplex
  rw [D.sent_right x z k [], D.sent_right x y k []]
  have hlen : ((D.flow (D.f x) (D.g z) k []).map (fun t => t.2.val)).length =
      ((D.flow (D.f x) (D.g y) k []).map (fun t => t.2.val)).length := by
    simp [D.size]
  have happ : (List.map (fun t => t.2.val) (D.flow (D.f x) (D.g z) k []) ++
        [(D.w ((D.flow (D.f x) (D.g z) k []).reverse ++ []) z).val] =
      List.map (fun t => t.2.val) (D.flow (D.f x) (D.g y) k []) ++
        [(D.w ((D.flow (D.f x) (D.g y) k []).reverse ++ []) y).val]) ↔
      (List.map (fun t => t.2.val) (D.flow (D.f x) (D.g z) k []) =
        List.map (fun t => t.2.val) (D.flow (D.f x) (D.g y) k []) ∧
      [(D.w ((D.flow (D.f x) (D.g z) k []).reverse ++ []) z).val] =
        [(D.w ((D.flow (D.f x) (D.g y) k []).reverse ++ []) y).val]) :=
    ⟨fun h => List.append_inj h hlen, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  rw [happ]
  simp only [List.cons.injEq, and_true, List.append_nil, Prod.mk.injEq, Fin.val_inj]
  have hphys := duplex_physical_right_iff L f₀ y z x
  have h1 : ∀ u : Record (xorCausalPair L f₀).N Bool k,
      (D.tree k []).mirror.physical u x = (D.flow (D.f x) (D.g u) k []).map (fun t => t.2.val) := by
    intro u; unfold Dialogue.physical; rw [D.sent_right x u k []]; simp [List.dropLast_append_of_ne_nil]
  rw [h1 z, h1 y] at hphys
  rw [hphys]; rfl

end Xor

open Lean in
run_cmd do
  for n in #[``Xor.llloy_map_f0_pmf, ``Xor.frame_expect_eq_cond, ``Xor.frame_map_eq_condFiber,
      ``Xor.llloy_pos_traj, ``Xor.duplex_physical_left_iff, ``Xor.duplex_sent_left_iff,
      ``Xor.duplex_physical_right_iff, ``Xor.duplex_sent_right_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
