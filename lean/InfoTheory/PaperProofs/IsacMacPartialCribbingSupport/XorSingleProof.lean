import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorSingleLlloy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Known.Operational EntropyChain CondDist GeneralChannel Strategy
open scoped Classical

namespace Xor

/-- Entropy is invariant under functions that agree on the support of P. -/
theorem map_congr_pmf {Ω α : Type} [Fintype Ω] [Fintype α]
    (P : ProbDist Ω) (f g : Ω → α) (h : ∀ ω, P.pmf ω ≠ 0 → f ω = g ω) :
    P.map f = P.map g := by
  apply probDist_eq_of_pmf; intro a
  simp only [ProbDist.map]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hp : P.pmf ω = 0
  · simp [hp]
  · rw [h ω hp]

/-- CMI is invariant under injective relabeling of X, Y, Z. -/
theorem cmi_map_inj {Ω α β γ α' β' γ' : Type}
    [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [Fintype α'] [Fintype β'] [Fintype γ']
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (f : α → α') (g : β → β') (h : γ → γ')
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h) :
    cmi P (f ∘ X) (g ∘ Y) (h ∘ Z) = cmi P X Y Z := by
  rw [cmi_unfold, cmi_unfold]
  dsimp only [Function.comp_def]
  have h1 : shannonEntropy (P.map (fun ω => (f (X ω), h (Z ω)))) =
      shannonEntropy (P.map (fun ω => (X ω, Z ω))) :=
    shannonEntropy_map_comp_inj P (fun ω => (X ω, Z ω)) (f := Prod.map f h) (hf.prodMap hh)
  have h2 : shannonEntropy (P.map (fun ω => (g (Y ω), h (Z ω)))) =
      shannonEntropy (P.map (fun ω => (Y ω, Z ω))) :=
    shannonEntropy_map_comp_inj P (fun ω => (Y ω, Z ω)) (f := Prod.map g h) (hg.prodMap hh)
  have h3 : shannonEntropy (P.map (fun ω => (f (X ω), g (Y ω), h (Z ω)))) =
      shannonEntropy (P.map (fun ω => (X ω, Y ω, Z ω))) :=
    shannonEntropy_map_comp_inj P (fun ω => (X ω, Y ω, Z ω)) (f := Prod.map f (Prod.map g h)) (hf.prodMap (hg.prodMap hh))
  have h4 : shannonEntropy (P.map (fun ω => h (Z ω))) = shannonEntropy (P.map Z) :=
    shannonEntropy_map_comp_inj P Z (f := h) hh
  rw [h1, h2, h3, h4]

/-- Dropping an independent conditioning variable W when (X, Z) ⊥ W preserves H(X | Z). -/
theorem condEnt_drop_indep {Ω α γ δ : Type}
    [Fintype Ω] [Fintype α] [Fintype γ] [Fintype δ]
    (P : ProbDist Ω) (X : Ω → α) (Z : Ω → γ) (W : Ω → δ)
    (hind : P.map (fun ω => ((X ω, Z ω), W ω)) =
      (P.map (fun ω => (X ω, Z ω))).prod (P.map W)) :
    condEnt P X (fun ω => (Z ω, W ω)) = condEnt P X Z := by
  have hindZ : P.map (fun ω => (Z ω, W ω)) = (P.map Z).prod (P.map W) := by
    have h1 : P.map (fun ω => (Z ω, W ω)) =
        (P.map (fun ω => ((X ω, Z ω), W ω))).map (fun t => (t.1.2, t.2)) := by
      rw [map_comp]; rfl
    rw [h1, hind]
    apply probDist_eq_of_pmf; rintro ⟨z, w⟩
    have hZ : (P.map Z).pmf z = ∑ a : α, (P.map (fun ω => (X ω, Z ω))).pmf (a, z) := by
      simp only [ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (X ω)]
      · simp
      · intro a _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ (X ω)) h
    dsimp only [ProbDist.prod]
    rw [hZ, sum_mul]
    simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single w]
      · simp
      · intro w' _ hne; simp [hne]
      · intro h; exact absurd (mem_univ w) h
    · intro z' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (mem_univ z) h
  unfold condEnt
  have hre : shannonEntropy (P.map (fun ω => (X ω, Z ω, W ω))) =
      shannonEntropy (P.map (fun ω => ((X ω, Z ω), W ω))) :=
    (shannonEntropy_map_comp_inj P (fun ω => (X ω, Z ω, W ω))
      (f := fun t => ((t.1, t.2.1), t.2.2))
      (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2))).symm
  rw [hre, hind, hindZ, Bridge.shannonEntropy_prod, Bridge.shannonEntropy_prod]
  ring

/-- Dropping a conditionally independent variable W when X ⊥ W | Z preserves H(X | Z). -/
theorem condEnt_drop_cond_indep {Ω α γ δ : Type}
    [Fintype Ω] [Fintype α] [Fintype γ] [Fintype δ]
    (P : ProbDist Ω) (X : Ω → α) (Z : Ω → γ) (W : Ω → δ)
    (hc : cmi P X W Z = 0) :
    condEnt P X (fun ω => (Z ω, W ω)) = condEnt P X Z := by
  have h1 : condEnt P X (fun ω => (Z ω, W ω)) = condEnt P X (fun ω => (W ω, Z ω)) := by
    unfold condEnt
    have ha : shannonEntropy (P.map (fun ω => (X ω, Z ω, W ω))) =
        shannonEntropy (P.map (fun ω => (X ω, W ω, Z ω))) :=
      shannonEntropy_map_comp_inj P (fun ω => (X ω, W ω, Z ω))
        (f := fun t => (t.1, t.2.2, t.2.1))
        (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1))
    have hb : shannonEntropy (P.map (fun ω => (Z ω, W ω))) =
        shannonEntropy (P.map (fun ω => (W ω, Z ω))) :=
      shannonEntropy_map_comp_inj P (fun ω => (W ω, Z ω))
        (f := Prod.swap)
        (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    rw [ha, hb]
  rw [h1]
  have hsub := cmi_eq_condEnt_sub P X W Z
  linarith

/-- Sum over Fin (card α) via equivFin reduces to sum over α. -/
theorem sum_map_equivFin {α : Type} [Fintype α] (P : ProbDist α) (f : α → ℝ) :
    ∑ i : Fin (Fintype.card α), (P.map (Fintype.equivFin α)).pmf i * f ((Fintype.equivFin α).symm i) =
    ∑ a : α, P.pmf a * f a := by
  let e := Fintype.equivFin α
  rw [Fintype.sum_equiv e.symm _ (fun a => P.pmf a * f a)]
  intro i
  congr 1
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single (e.symm i)]
  · simp [e]
  · intro a _ hne
    have : e a ≠ i := fun h => hne (e.injective (by simpa using h))
    simp [e, this]
  · intro h; exact absurd (mem_univ (e.symm i)) h

private theorem ite_congr_prop {α : Type*} {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    {a b : α} (h : p ↔ q) : @ite α p dp a b = @ite α q dq a b := by
  by_cases hp : p
  · have hq := h.mp hp; simp [hp, hq]
  · have hq : ¬q := fun hq => hp (h.mpr hq); simp [hp, hq]

private theorem llloy1_sample_nonempty (L : LlloyLaw general 1) : Nonempty L.Sample := by
  by_contra h
  have : IsEmpty L.Sample := not_nonempty_iff.mp h
  have h1 := L.joint.sum_one
  simp at h1

private theorem singleView₁_own (L : LlloyLaw general 1) :
    L.tests.own₁ = (singleView₁ L).own := by
  haveI : Nonempty L.Sample := llloy1_sample_nonempty L
  let ω₀ := Classical.arbitrary L.Sample
  let O₁ := Strat general.Z₂ general.X₂ 1 ×
    ((Fin 1 → general.Y) × (Fin 1 → general.S)) ×
    Fin L.nV₁c × Fin L.nV₂c × Fin L.nV₂p
  let obs₁ : L.Sample → O₁ := fun ω => (L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₂p ω)
  let eF₀ := Fintype.equivFin (Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
  let eO₁ := Fintype.equivFin O₁
  let fb₁ := diracDist (false, eO₁ (obs₁ ω₀))
  have hsum := sum_map_equivFin (L.joint.map L.f₀) (fun f₀ =>
    mutualInfo (condFiber L.joint (fun ω => ((L.k₁ ω 0 Fin.elim0 : Bool), eO₁ (obs₁ ω))) L.f₀ fb₁ f₀))
  have havg := cmi_eq_avg L.joint (fun ω => (L.k₁ ω 0 Fin.elim0 : Bool))
    (fun ω => eO₁ (obs₁ ω)) L.f₀ fb₁
  have hinj := cmi_map_inj L.joint L.k₁ obs₁ L.f₀
    (fun k => (k 0 Fin.elim0 : Bool)) eO₁ id
    strat1_eval_inj eO₁.injective Function.injective_id
  have h1 : cmi L.joint L.k₁ obs₁ L.f₀ =
      ∑ i, ((L.joint.map L.f₀).map eF₀).pmf i *
        mutualInfo (condFiber L.joint (fun ω => ((L.k₁ ω 0 Fin.elim0 : Bool), eO₁ (obs₁ ω)))
          L.f₀ fb₁ (eF₀.symm i)) :=
    hinj.symm.trans (havg.trans hsum.symm)
  exact congrArg (· - cmi L.joint L.v₁p L.z₁
    (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₂p ω))) h1

private theorem singleView₂_own (L : LlloyLaw general 1) :
    L.tests.own₂ = (singleView₂ L).own := by
  haveI : Nonempty L.Sample := llloy1_sample_nonempty L
  let ω₀ := Classical.arbitrary L.Sample
  let O₂ := Strat general.Z₁ general.X₁ 1 ×
    ((Fin 1 → general.Y) × (Fin 1 → general.S)) ×
    Fin L.nV₁c × Fin L.nV₂c × Fin L.nV₁p
  let obs₂ : L.Sample → O₂ := fun ω => (L.k₁ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₁p ω)
  let eF₀ := Fintype.equivFin (Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
  let eO₂ := Fintype.equivFin O₂
  let fb₂ := diracDist (false, eO₂ (obs₂ ω₀))
  have hsum := sum_map_equivFin (L.joint.map L.f₀) (fun f₀ =>
    mutualInfo (condFiber L.joint (fun ω => ((L.k₂ ω 0 Fin.elim0 : Bool), eO₂ (obs₂ ω))) L.f₀ fb₂ f₀))
  have havg := cmi_eq_avg L.joint (fun ω => (L.k₂ ω 0 Fin.elim0 : Bool))
    (fun ω => eO₂ (obs₂ ω)) L.f₀ fb₂
  have hinj := cmi_map_inj L.joint L.k₂ obs₂ L.f₀
    (fun k => (k 0 Fin.elim0 : Bool)) eO₂ id
    strat1_eval_inj eO₂.injective Function.injective_id
  have h1 : cmi L.joint L.k₂ obs₂ L.f₀ =
      ∑ i, ((L.joint.map L.f₀).map eF₀).pmf i *
        mutualInfo (condFiber L.joint (fun ω => ((L.k₂ ω 0 Fin.elim0 : Bool), eO₂ (obs₂ ω)))
          L.f₀ fb₂ (eF₀.symm i)) :=
    hinj.symm.trans (havg.trans hsum.symm)
  exact congrArg (· - cmi L.joint L.v₂p L.z₂
    (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₁p ω))) h1

private theorem singleView₁_loss (L : LlloyLaw general 1) :
    L.tests.loss₂ = (singleView₁ L).loss := by
  dsimp only [LlloyLaw.tests, SingleView.loss, activeRisk, singleView₁]
  refine Eq.trans ?_ (sum_map_equivFin (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))) (fun w₀ =>
    let K₁ := fun a₁ => (L.pV₁ (w₀.1.1, w₀.1.2.1, w₀.1.2.2, w₀.2.1, fun _ => (a₁, w₀.2.2 0 Fin.elim0))).fst
    ∑ j : Fin L.nV₁c, (splitOfKernel K₁).w.pmf j *
      risk fair ((splitOfKernel K₁).row j) andLoss
        (fun a₂ => L.est₂ w₀.2.2 w₀.1.2.1 (fun _ => (a₂, w₀.2.1 0 Fin.elim0)) j 0))).symm
  -- Expand RHS using description_splitOfKernel and llloy1_map_w0_a_v1c
  have hrhs : ∀ w₀ : (Fin L.nU × Fin L.nU₁ × Fin L.nU₂) × Strat general.Z₁ general.X₁ 1 × Strat general.Z₂ general.X₂ 1,
      let K₁ := fun a₁ => (L.pV₁ (w₀.1.1, w₀.1.2.1, w₀.1.2.2, w₀.2.1, fun _ => (a₁, w₀.2.2 0 Fin.elim0))).fst
      (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).pmf w₀ *
        ∑ j : Fin L.nV₁c, (splitOfKernel K₁).w.pmf j *
          risk fair ((splitOfKernel K₁).row j) andLoss
            (fun a₂ => L.est₂ w₀.2.2 w₀.1.2.1 (fun _ => (a₂, w₀.2.1 0 Fin.elim0)) j 0) =
      ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ j : Fin L.nV₁c,
        (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1, (L.s ω 0).2, L.v₁c ω))).pmf
          (w₀, a₁, a₂, j) *
        andLoss a₂ a₁ (L.est₂ w₀.2.2 w₀.1.2.1 (fun _ => (a₂, w₀.2.1 0 Fin.elim0)) j 0) := by
    intro w₀
    dsimp only
    let K₁ := fun a₁ => (L.pV₁ (w₀.1.1, w₀.1.2.1, w₀.1.2.2, w₀.2.1, fun _ => (a₁, w₀.2.2 0 Fin.elim0))).fst
    have hw₀ : (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).pmf w₀ =
        L.pU.pmf w₀.1.1 * (L.pU₁ w₀.1.1).pmf w₀.1.2.1 * (L.pU₂ w₀.1.1).pmf w₀.1.2.2 *
        (L.pK₁ (w₀.1.1, w₀.1.2.1)).pmf w₀.2.1 * (L.pK₂ (w₀.1.1, w₀.1.2.2)).pmf w₀.2.2 := by
      have hsum : (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).pmf w₀ =
          ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ j : Fin L.nV₁c,
            (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1, (L.s ω 0).2, L.v₁c ω))).pmf
              (w₀, a₁, a₂, j) := by
        simp only [ProbDist.map]
        symm
        refine (Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm).trans ?_
        refine (Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.s ω 0).1]
        · rw [Finset.sum_eq_single (L.s ω 0).2]
          · rw [Finset.sum_eq_single (L.v₁c ω)]
            · simp
            · intro j _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (mem_univ _) h
          · intro a₂ _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro h; exact absurd (mem_univ _) h
        · intro a₁ _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · intro h; exact absurd (mem_univ _) h
      rw [hsum]
      simp_rw [llloy1_map_w0_a_v1c L w₀.1 w₀.2.1 w₀.2.2, ← mul_sum, ProbDist.sum_one, mul_one]
      simp_rw [← mul_sum, ProbDist.sum_one, mul_one]
      rw [← mul_sum, ProbDist.sum_one, mul_one]
    have hsplit : ∀ j : Fin L.nV₁c, ∀ a₁ : Bool,
        (splitOfKernel K₁).w.pmf j * ((splitOfKernel K₁).row j).pmf a₁ =
        fair.pmf a₁ * (K₁ a₁).pmf j := by
      intro j a₁
      have hd := congrArg (fun p : ProbDist (Fin L.nV₁c × Bool) => p.pmf (j, a₁))
        (description_splitOfKernel K₁)
      have hlhs : (description (splitOfKernel K₁)).pmf (j, a₁) =
          (splitOfKernel K₁).w.pmf j * ((splitOfKernel K₁).row j).pmf a₁ := rfl
      have hrhs' : ((Packing.join fair K₁).map Prod.swap).pmf (j, a₁) = fair.pmf a₁ * (K₁ a₁).pmf j := by
        simp only [ProbDist.map, Packing.join, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hne; simp [hne]
          · intro h; exact absurd (mem_univ _) h
        · intro b _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (mem_univ _) h
      exact hlhs.symm.trans (hd.trans hrhs')
    simp_rw [risk, mul_sum, llloy1_map_w0_a_v1c L w₀.1 w₀.2.1 w₀.2.2, hw₀]
    -- Reorder sums: j, a₂, a₁ -> a₁, a₂, j
    have hswap : ∀ a₂ : Bool,
        ∑ j : Fin L.nV₁c, ∑ a₁ : Bool,
          (L.pU.pmf w₀.1.1 * (L.pU₁ w₀.1.1).pmf w₀.1.2.1 * (L.pU₂ w₀.1.1).pmf w₀.1.2.2 *
            (L.pK₁ (w₀.1.1, w₀.1.2.1)).pmf w₀.2.1 * (L.pK₂ (w₀.1.1, w₀.1.2.2)).pmf w₀.2.2) *
          ((splitOfKernel K₁).w.pmf j * (fair.pmf a₂ * ((splitOfKernel K₁).row j).pmf a₁ *
            andLoss a₂ a₁ (L.est₂ w₀.2.2 w₀.1.2.1 (fun _ => (a₂, w₀.2.1 0 Fin.elim0)) j 0))) =
        ∑ a₁ : Bool, ∑ j : Fin L.nV₁c,
          (L.pU.pmf w₀.1.1 * (L.pU₁ w₀.1.1).pmf w₀.1.2.1 * (L.pU₂ w₀.1.1).pmf w₀.1.2.2 *
            (L.pK₁ (w₀.1.1, w₀.1.2.1)).pmf w₀.2.1 * (L.pK₂ (w₀.1.1, w₀.1.2.2)).pmf w₀.2.2 *
            fair.pmf a₁ * fair.pmf a₂ * (K₁ a₁).pmf j) *
          andLoss a₂ a₁ (L.est₂ w₀.2.2 w₀.1.2.1 (fun _ => (a₂, w₀.2.1 0 Fin.elim0)) j 0) := by
      intro a₂
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun j _ => ?_
      have hs := hsplit j a₁
      calc
        _ = (L.pU.pmf w₀.1.1 * (L.pU₁ w₀.1.1).pmf w₀.1.2.1 * (L.pU₂ w₀.1.1).pmf w₀.1.2.2 *
              (L.pK₁ (w₀.1.1, w₀.1.2.1)).pmf w₀.2.1 * (L.pK₂ (w₀.1.1, w₀.1.2.2)).pmf w₀.2.2) *
            ((splitOfKernel K₁).w.pmf j * ((splitOfKernel K₁).row j).pmf a₁) *
            fair.pmf a₂ * andLoss a₂ a₁ (L.est₂ w₀.2.2 w₀.1.2.1 (fun _ => (a₂, w₀.2.1 0 Fin.elim0)) j 0) := by ring
        _ = _ := by rw [hs]; ring
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun a₂ _ => hswap a₂).trans ?_
    rw [Finset.sum_comm]
  simp_rw [hrhs]
  -- Collapse the mapped sum back to ∑ ω, L.joint.pmf ω * ...
  simp only [ProbDist.map, sum_mul]
  symm
  refine (Finset.sum_congr rfl fun w₀ _ => Finset.sum_congr rfl fun a₁ _ =>
    Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun w₀ _ => Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun w₀ _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (L.f₀ ω, L.k₁ ω, L.k₂ ω)]
  · rw [Finset.sum_eq_single (L.s ω 0).1]
    · rw [Finset.sum_eq_single (L.s ω 0).2]
      · rw [Finset.sum_eq_single (L.v₁c ω)]
        · simp only [↓reduceIte, Fin.sum_univ_one, Nat.cast_one, div_one]
          by_cases hp : L.joint.pmf ω = 0
          · simp [hp]
          · have hz2 : L.z₂ ω = fun _ => ((L.s ω 0).2, L.k₁ ω 0 Fin.elim0) := by
              funext i; fin_cases i; exact (llloy1_pmf_pos hp).2.2
            rw [hz2]; rfl
        · intro j _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (mem_univ _) h
      · intro a₂ _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ _) h
    · intro a₁ _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro h; exact absurd (mem_univ _) h
  · intro w₀ _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
  · intro h; exact absurd (mem_univ _) h

private theorem singleView₂_loss (L : LlloyLaw general 1) :
    L.tests.loss₁ = (singleView₂ L).loss := by
  dsimp only [LlloyLaw.tests, SingleView.loss, activeRisk, singleView₂]
  refine Eq.trans ?_ (sum_map_equivFin (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))) (fun w₀ =>
    let K₂ := fun a₂ => (L.pV₂ (w₀.1.1, w₀.1.2.1, w₀.1.2.2, w₀.2.2, fun _ => (a₂, w₀.2.1 0 Fin.elim0))).fst
    ∑ j : Fin L.nV₂c, (splitOfKernel K₂).w.pmf j *
      risk fair ((splitOfKernel K₂).row j) andLoss
        (fun a₁ => L.est₁ w₀.2.1 w₀.1.2.2 (fun _ => (a₁, w₀.2.2 0 Fin.elim0)) j 0))).symm
  have hrhs : ∀ w₀ : (Fin L.nU × Fin L.nU₁ × Fin L.nU₂) × Strat general.Z₁ general.X₁ 1 × Strat general.Z₂ general.X₂ 1,
      let K₂ := fun a₂ => (L.pV₂ (w₀.1.1, w₀.1.2.1, w₀.1.2.2, w₀.2.2, fun _ => (a₂, w₀.2.1 0 Fin.elim0))).fst
      (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).pmf w₀ *
        ∑ j : Fin L.nV₂c, (splitOfKernel K₂).w.pmf j *
          risk fair ((splitOfKernel K₂).row j) andLoss
            (fun a₁ => L.est₁ w₀.2.1 w₀.1.2.2 (fun _ => (a₁, w₀.2.2 0 Fin.elim0)) j 0) =
      ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ j : Fin L.nV₂c,
        (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1, (L.s ω 0).2, L.v₂c ω))).pmf
          (w₀, a₁, a₂, j) *
        andLoss a₁ a₂ (L.est₁ w₀.2.1 w₀.1.2.2 (fun _ => (a₁, w₀.2.2 0 Fin.elim0)) j 0) := by
    intro w₀
    dsimp only
    let K₂ := fun a₂ => (L.pV₂ (w₀.1.1, w₀.1.2.1, w₀.1.2.2, w₀.2.2, fun _ => (a₂, w₀.2.1 0 Fin.elim0))).fst
    have hw₀ : (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).pmf w₀ =
        L.pU.pmf w₀.1.1 * (L.pU₁ w₀.1.1).pmf w₀.1.2.1 * (L.pU₂ w₀.1.1).pmf w₀.1.2.2 *
        (L.pK₁ (w₀.1.1, w₀.1.2.1)).pmf w₀.2.1 * (L.pK₂ (w₀.1.1, w₀.1.2.2)).pmf w₀.2.2 := by
      have hsum : (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).pmf w₀ =
          ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ j : Fin L.nV₂c,
            (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1, (L.s ω 0).2, L.v₂c ω))).pmf
              (w₀, a₁, a₂, j) := by
        simp only [ProbDist.map]
        symm
        refine (Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm).trans ?_
        refine (Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.s ω 0).1]
        · rw [Finset.sum_eq_single (L.s ω 0).2]
          · rw [Finset.sum_eq_single (L.v₂c ω)]
            · simp
            · intro j _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (mem_univ _) h
          · intro a₂ _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro h; exact absurd (mem_univ _) h
        · intro a₁ _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · intro h; exact absurd (mem_univ _) h
      rw [hsum]
      simp_rw [llloy1_map_w0_a_v2c L w₀.1 w₀.2.1 w₀.2.2, ← mul_sum, ProbDist.sum_one, mul_one]
      simp_rw [← mul_sum, ProbDist.sum_one, mul_one]
      rw [← mul_sum, ProbDist.sum_one, mul_one]
    have hsplit : ∀ j : Fin L.nV₂c, ∀ a₂ : Bool,
        (splitOfKernel K₂).w.pmf j * ((splitOfKernel K₂).row j).pmf a₂ =
        fair.pmf a₂ * (K₂ a₂).pmf j := by
      intro j a₂
      have hd := congrArg (fun p : ProbDist (Fin L.nV₂c × Bool) => p.pmf (j, a₂))
        (description_splitOfKernel K₂)
      have hlhs : (description (splitOfKernel K₂)).pmf (j, a₂) =
          (splitOfKernel K₂).w.pmf j * ((splitOfKernel K₂).row j).pmf a₂ := rfl
      have hrhs' : ((Packing.join fair K₂).map Prod.swap).pmf (j, a₂) = fair.pmf a₂ * (K₂ a₂).pmf j := by
        simp only [ProbDist.map, Packing.join, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a₂]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hne; simp [hne]
          · intro h; exact absurd (mem_univ _) h
        · intro b _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (mem_univ _) h
      exact hlhs.symm.trans (hd.trans hrhs')
    simp_rw [risk, mul_sum, llloy1_map_w0_a_v2c L w₀.1 w₀.2.1 w₀.2.2, hw₀]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun j _ => ?_
    have hs := hsplit j a₂
    calc
      _ = (L.pU.pmf w₀.1.1 * (L.pU₁ w₀.1.1).pmf w₀.1.2.1 * (L.pU₂ w₀.1.1).pmf w₀.1.2.2 *
            (L.pK₁ (w₀.1.1, w₀.1.2.1)).pmf w₀.2.1 * (L.pK₂ (w₀.1.1, w₀.1.2.2)).pmf w₀.2.2) *
          fair.pmf a₁ * ((splitOfKernel K₂).w.pmf j * ((splitOfKernel K₂).row j).pmf a₂) *
          andLoss a₁ a₂ (L.est₁ w₀.2.1 w₀.1.2.2 (fun _ => (a₁, w₀.2.2 0 Fin.elim0)) j 0) := by ring
      _ = _ := by rw [hs]; ring
  simp_rw [hrhs]
  simp only [ProbDist.map, sum_mul]
  symm
  refine (Finset.sum_congr rfl fun w₀ _ => Finset.sum_congr rfl fun a₁ _ =>
    Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun w₀ _ => Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun w₀ _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (L.f₀ ω, L.k₁ ω, L.k₂ ω)]
  · rw [Finset.sum_eq_single (L.s ω 0).1]
    · rw [Finset.sum_eq_single (L.s ω 0).2]
      · rw [Finset.sum_eq_single (L.v₂c ω)]
        · simp only [↓reduceIte, Fin.sum_univ_one, Nat.cast_one, div_one]
          by_cases hp : L.joint.pmf ω = 0
          · simp [hp]
          · have hz1 : L.z₁ ω = fun _ => ((L.s ω 0).1, L.k₂ ω 0 Fin.elim0) := by
              funext i; fin_cases i; exact (llloy1_pmf_pos hp).2.1
            rw [hz1]; rfl
        · intro j _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (mem_univ _) h
      · intro a₂ _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ _) h
    · intro a₁ _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro h; exact absurd (mem_univ _) h
  · intro w₀ _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
  · intro h; exact absurd (mem_univ _) h

private theorem llloy1_map_w0_a2 (L : LlloyLaw general 1)
    (u : Fin L.nU) (u₁ : Fin L.nU₁) (u₂ : Fin L.nU₂)
    (k₁ : Strat general.Z₁ general.X₁ 1) (k₂ : Strat general.Z₂ general.X₂ 1) (a₂ : Bool) :
    (L.joint.map (fun ω => (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).2))).pmf
      (((u, u₁, u₂), k₁, k₂), a₂) =
    L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
    (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₂ := by
  have hsum : (L.joint.map (fun ω => (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).2))).pmf
      (((u, u₁, u₂), k₁, k₂), a₂) =
      ∑ a₁ : Bool, ∑ j : Fin L.nV₁c,
        (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1, (L.s ω 0).2, L.v₁c ω))).pmf
          (((u, u₁, u₂), k₁, k₂), a₁, a₂, j) := by
    simp only [ProbDist.map, LlloyLaw.f₀]
    symm
    refine (Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (L.s ω 0).1]
    · rw [Finset.sum_eq_single (L.v₁c ω)]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ _) h
    · intro a₁ _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro h; exact absurd (mem_univ _) h
  rw [hsum]
  simp_rw [llloy1_map_w0_a_v1c L (u, u₁, u₂) k₁ k₂, ← mul_sum, ProbDist.sum_one, mul_one]
  calc
    ∑ a₁ : Bool, L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
        (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₁ * fair.pmf a₂
      = (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
        (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₂) * ∑ a₁ : Bool, fair.pmf a₁ := by
        rw [mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [ProbDist.sum_one, mul_one]

private theorem llloy1_map_w0_a1 (L : LlloyLaw general 1)
    (u : Fin L.nU) (u₁ : Fin L.nU₁) (u₂ : Fin L.nU₂)
    (k₁ : Strat general.Z₁ general.X₁ 1) (k₂ : Strat general.Z₂ general.X₂ 1) (a₁ : Bool) :
    (L.joint.map (fun ω => (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).1))).pmf
      (((u, u₁, u₂), k₁, k₂), a₁) =
    L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
    (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₁ := by
  have hsum : (L.joint.map (fun ω => (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).1))).pmf
      (((u, u₁, u₂), k₁, k₂), a₁) =
      ∑ a₂ : Bool, ∑ j : Fin L.nV₁c,
        (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1, (L.s ω 0).2, L.v₁c ω))).pmf
          (((u, u₁, u₂), k₁, k₂), a₁, a₂, j) := by
    simp only [ProbDist.map, LlloyLaw.f₀]
    symm
    refine (Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (L.s ω 0).2]
    · rw [Finset.sum_eq_single (L.v₁c ω)]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ _) h
    · intro a₂ _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro h; exact absurd (mem_univ _) h
  rw [hsum]
  simp_rw [llloy1_map_w0_a_v1c L (u, u₁, u₂) k₁ k₂, ← mul_sum, ProbDist.sum_one, mul_one]
  rw [← mul_sum, ProbDist.sum_one, mul_one]

/-- Helper: CMI I(X; Y | Z) vanishes when P(x, y, z) = f(x, z) * g(y, z) with ∑ x, f(x, z) = P(z). -/
theorem cmi_zero_of_factor {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hfac : ∀ x y z, (P.map (fun ω => (X ω, Y ω, Z ω))).pmf (x, y, z) * (P.map Z).pmf z =
      (P.map (fun ω => (X ω, Z ω))).pmf (x, z) * (P.map (fun ω => (Y ω, Z ω))).pmf (y, z)) :
    cmi P X Y Z = 0 := by
  unfold cmi
  rw [Bridge.condMutualInfo_eq_zero_iff]
  apply probDist_eq_of_pmf
  rintro ⟨x, y, z⟩
  dsimp only [Bridge.condIndepDist]
  have hPz : ((P.map (fun ω => (X ω, Y ω, Z ω))).map (fun t => t.2.2)).pmf z = (P.map Z).pmf z := by
    rw [map_comp]; rfl
  have hPxz : ((P.map (fun ω => (X ω, Y ω, Z ω))).map (fun t => (t.1, t.2.2))).pmf (x, z) =
      (P.map (fun ω => (X ω, Z ω))).pmf (x, z) := by
    rw [map_comp]; rfl
  have hPyz : ((P.map (fun ω => (X ω, Y ω, Z ω))).map (fun t => (t.2.1, t.2.2))).pmf (y, z) =
      (P.map (fun ω => (Y ω, Z ω))).pmf (y, z) := by
    rw [map_comp]; rfl
  rw [hPz, hPxz, hPyz]
  by_cases hz : (P.map Z).pmf z = 0
  · rw [if_pos hz]
    simp only [ProbDist.map] at hz ⊢
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases hxyz : (X ω, Y ω, Z ω) = (x, y, z)
    · rw [if_pos hxyz]
      have hzw : Z ω = z := (Prod.mk.inj (Prod.mk.inj hxyz).2).2
      have hle := Finset.single_le_sum (f := fun u => if Z u = z then P.pmf u else 0)
        (fun u _ => by split <;> [exact P.nonneg u; exact le_rfl]) (mem_univ ω)
      rw [if_pos hzw, hz] at hle
      exact le_antisymm hle (P.nonneg ω)
    · rw [if_neg hxyz]
  · rw [if_neg hz]
    exact (eq_div_iff hz).mpr (hfac x y z)

private theorem singleView₁_crib (L : LlloyLaw general 1) :
    L.tests.crib₁ = (singleView₁ L).crib := by
  haveI : Nonempty L.Sample := llloy1_sample_nonempty L
  let ω₀ := Classical.arbitrary L.Sample
  let O₁ := Strat general.Z₂ general.X₂ 1 ×
    ((Fin 1 → general.Y) × (Fin 1 → general.S)) ×
    Fin L.nV₁c × Fin L.nV₂c × Fin L.nV₂p
  let obs₁ : L.Sample → O₁ := fun ω => (L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₂p ω)
  let eF₀ := Fintype.equivFin (Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
  let eO₁ := Fintype.equivFin O₁
  let fb₁ := diracDist (false, eO₁ (obs₁ ω₀))
  dsimp only [LlloyLaw.tests, SingleView.crib, SingleView.fine, singleView₁]
  have hbits : (wordLaw L.joint (fun ω (_ : Fin 1) => (L.k₁ ω 0 Fin.elim0 : Bool))
      (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω, (L.s ω 0).2))).bits =
      condEnt L.joint (fun ω (_ : Fin 1) => (L.k₁ ω 0 Fin.elim0 : Bool))
        (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω, (L.s ω 0).2)) :=
    wordLaw_bits L.joint (fun ω (_ : Fin 1) => (L.k₁ ω 0 Fin.elim0 : Bool))
      (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω, (L.s ω 0).2))
  have hfine_sum := sum_map_equivFin (L.joint.map L.f₀) (fun f₀ =>
    shannonEntropy (condFiber L.joint (fun ω => ((L.k₁ ω 0 Fin.elim0 : Bool), eO₁ (obs₁ ω)))
      L.f₀ fb₁ f₀).fst)
  -- Part A: cmi u₁ z₂ (u, u₂, k₂) = coarse.bits - fine
  have hfine : (∑ f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂,
      (L.joint.map L.f₀).pmf f₀ *
        shannonEntropy (condFiber L.joint (fun ω => ((L.k₁ ω 0 Fin.elim0 : Bool), eO₁ (obs₁ ω)))
          L.f₀ fb₁ f₀).fst) =
      condEnt L.joint L.k₁ L.f₀ := by
    have h1 : ∀ f₀, (L.joint.map L.f₀).pmf f₀ *
        shannonEntropy (condFiber L.joint (fun ω => ((L.k₁ ω 0 Fin.elim0 : Bool), eO₁ (obs₁ ω)))
          L.f₀ fb₁ f₀).fst =
        (L.joint.map L.f₀).pmf f₀ *
          shannonEntropy (condFiber L.joint (fun ω => (L.k₁ ω 0 Fin.elim0 : Bool)) L.f₀ (diracDist false) f₀) := by
      intro f₀
      by_cases hf : (L.joint.map L.f₀).pmf f₀ = 0
      · simp [hf]
      · congr 2
        apply probDist_eq_of_pmf; intro b
        simp only [ProbDist.fst, condFiber, hf, ↓reduceIte, ← sum_div]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (eO₁ (obs₁ ω))]
        · simp
        · intro c _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (mem_univ _) h
    simp_rw [h1, ← condEnt_eq_avg]
    unfold condEnt
    have hinj : Function.Injective (fun p : Strat general.Z₁ general.X₁ 1 × (Fin L.nU × Fin L.nU₁ × Fin L.nU₂) =>
        (p.1 0 Fin.elim0, p.2)) := strat1_eval_inj.prodMap Function.injective_id
    rw [← shannonEntropy_map_comp_inj L.joint (fun ω => (L.k₁ ω, L.f₀ ω)) hinj]
    rfl
  have hcoarse : condEnt L.joint (fun ω (_ : Fin 1) => (L.k₁ ω 0 Fin.elim0 : Bool))
      (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω, (L.s ω 0).2)) =
      condEnt L.joint L.k₁ (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω, (L.s ω 0).2)) := by
    unfold condEnt
    have hinj : Function.Injective (fun p : Strat general.Z₁ general.X₁ 1 × (Fin L.nU × Fin L.nU₂ × Strat general.Z₂ general.X₂ 1 × Bool) =>
        ((fun _ : Fin 1 => p.1 0 Fin.elim0), p.2)) := by
      rintro ⟨k1, r1⟩ ⟨k2, r2⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (strat1_eval_inj (congrFun h.1 0)) h.2
    rw [← shannonEntropy_map_comp_inj L.joint
      (fun ω => (L.k₁ ω, (L.u ω, L.u₂ ω, L.k₂ ω, (L.s ω 0).2))) hinj]
    rfl
  have hk1_indep : cmi L.joint L.k₁ (fun ω => (L.k₂ ω, (L.s ω 0).2)) L.f₀ = 0 := by
    apply cmi_zero_of_factor
    intro k₁ ⟨k₂, a₂⟩ ⟨u, u₁, u₂⟩
    have h12 : (L.joint.map (fun ω => (L.k₁ ω, (L.k₂ ω, (L.s ω 0).2), L.f₀ ω))).pmf (k₁, (k₂, a₂), (u, u₁, u₂)) =
        L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
        (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₂ := by
      have := llloy1_map_w0_a2 L u u₁ u₂ k₁ k₂ a₂
      rw [← this]
      simp only [ProbDist.map, LlloyLaw.f₀]
      refine Finset.sum_congr rfl fun ω _ => by
        by_cases h : (L.k₁ ω, (L.k₂ ω, (L.s ω 0).2), L.u ω, L.u₁ ω, L.u₂ ω) = (k₁, (k₂, a₂), u, u₁, u₂)
        · simp only [Prod.mk.injEq] at h; simp [h]
        · have h' : (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).2) ≠ (((u, u₁, u₂), k₁, k₂), a₂) := by
            intro heq; apply h; simp only [Prod.mk.injEq] at heq; simp [heq]
          simp [h, h']
    have hf0 : (L.joint.map L.f₀).pmf (u, u₁, u₂) =
        L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ := by
      have hsum : (L.joint.map L.f₀).pmf (u, u₁, u₂) =
          ∑ k₁', ∑ k₂', ∑ a₂', (L.joint.map (fun ω => (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).2))).pmf
            (((u, u₁, u₂), k₁', k₂'), a₂') := by
        simp only [ProbDist.map, LlloyLaw.f₀]
        symm
        refine (Finset.sum_congr rfl fun k₁' _ => Finset.sum_congr rfl fun k₂' _ => Finset.sum_comm).trans ?_
        refine (Finset.sum_congr rfl fun k₁' _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.k₁ ω)]
        · rw [Finset.sum_eq_single (L.k₂ ω)]
          · rw [Finset.sum_eq_single (L.s ω 0).2]
            · simp
            · intro a₂' _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (mem_univ _) h
          · intro k₂' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro h; exact absurd (mem_univ _) h
        · intro k₁' _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · intro h; exact absurd (mem_univ _) h
      rw [hsum]
      simp_rw [llloy1_map_w0_a2 L u u₁ u₂, ← mul_sum, ProbDist.sum_one, mul_one]
      simp_rw [← mul_sum, ProbDist.sum_one, mul_one]
      rw [← mul_sum, ProbDist.sum_one, mul_one]
    have hk1f : (L.joint.map (fun ω => (L.k₁ ω, L.f₀ ω))).pmf (k₁, (u, u₁, u₂)) =
        L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ * (L.pK₁ (u, u₁)).pmf k₁ := by
      have hsum : (L.joint.map (fun ω => (L.k₁ ω, L.f₀ ω))).pmf (k₁, (u, u₁, u₂)) =
          ∑ k₂', ∑ a₂', (L.joint.map (fun ω => (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).2))).pmf
            (((u, u₁, u₂), k₁, k₂'), a₂') := by
        simp only [ProbDist.map, LlloyLaw.f₀]
        symm
        refine (Finset.sum_congr rfl fun k₂' _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.k₂ ω)]
        · rw [Finset.sum_eq_single (L.s ω 0).2]
          · exact ite_congr_prop (by simp [Prod.mk.injEq]; tauto)
          · intro a₂' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (mem_univ _) h
        · intro k₂' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · intro h; exact absurd (mem_univ _) h
      rw [hsum]
      simp_rw [llloy1_map_w0_a2 L u u₁ u₂, ← mul_sum, ProbDist.sum_one, mul_one]
      rw [← mul_sum, ProbDist.sum_one, mul_one]
    have hk2a2f : (L.joint.map (fun ω => ((L.k₂ ω, (L.s ω 0).2), L.f₀ ω))).pmf ((k₂, a₂), (u, u₁, u₂)) =
        L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₂ := by
      have hsum : (L.joint.map (fun ω => ((L.k₂ ω, (L.s ω 0).2), L.f₀ ω))).pmf ((k₂, a₂), (u, u₁, u₂)) =
          ∑ k₁', (L.joint.map (fun ω => (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).2))).pmf
            (((u, u₁, u₂), k₁', k₂), a₂) := by
        simp only [ProbDist.map, LlloyLaw.f₀]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.k₁ ω)]
        · exact ite_congr_prop (by simp [Prod.mk.injEq]; tauto)
        · intro k₁' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h =>
            absurd (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).1 (Ne.symm hne)
        · intro h; exact absurd (mem_univ _) h
      rw [hsum]
      simp_rw [llloy1_map_w0_a2 L u u₁ u₂]
      calc
        ∑ k₁', L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
            (L.pK₁ (u, u₁)).pmf k₁' * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₂
          = (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
            (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₂) * ∑ k₁', (L.pK₁ (u, u₁)).pmf k₁' := by
            rw [mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [ProbDist.sum_one, mul_one]
    rw [h12, hf0, hk1f, hk2a2f]; ring
  have ha2_indep : cmi L.joint L.u₁ (fun ω => (L.s ω 0).2) (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω)) = 0 := by
    apply cmi_zero_of_factor
    intro u₁ a₂ ⟨u, u₂, k₂⟩
    have hsum1 : ∀ u₁' a₂', (L.joint.map (fun ω => (L.u₁ ω, (L.s ω 0).2, L.u ω, L.u₂ ω, L.k₂ ω))).pmf (u₁', a₂', u, u₂, k₂) =
        L.pU.pmf u * (L.pU₁ u).pmf u₁' * (L.pU₂ u).pmf u₂ * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₂' := by
      intro u₁' a₂'
      have hs : (L.joint.map (fun ω => (L.u₁ ω, (L.s ω 0).2, L.u ω, L.u₂ ω, L.k₂ ω))).pmf (u₁', a₂', u, u₂, k₂) =
          ∑ k₁', (L.joint.map (fun ω => (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).2))).pmf
            (((u, u₁', u₂), k₁', k₂), a₂') := by
        simp only [ProbDist.map]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.k₁ ω)]
        · exact ite_congr_prop (by simp [Prod.mk.injEq]; tauto)
        · intro k₁' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h =>
            absurd (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).1 (Ne.symm hne)
        · intro h; exact absurd (mem_univ _) h
      rw [hs]
      simp_rw [llloy1_map_w0_a2 L u u₁' u₂]
      calc
        ∑ k₁', L.pU.pmf u * (L.pU₁ u).pmf u₁' * (L.pU₂ u).pmf u₂ *
            (L.pK₁ (u, u₁')).pmf k₁' * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₂'
          = (L.pU.pmf u * (L.pU₁ u).pmf u₁' * (L.pU₂ u).pmf u₂ *
            (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₂') * ∑ k₁', (L.pK₁ (u, u₁')).pmf k₁' := by
            rw [mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [ProbDist.sum_one, mul_one]
    have hsum2 : (L.joint.map (fun ω => (L.u₁ ω, L.u ω, L.u₂ ω, L.k₂ ω))).pmf (u₁, u, u₂, k₂) =
        L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ * (L.pK₂ (u, u₂)).pmf k₂ := by
      have hs : (L.joint.map (fun ω => (L.u₁ ω, L.u ω, L.u₂ ω, L.k₂ ω))).pmf (u₁, u, u₂, k₂) =
          ∑ a₂', (L.joint.map (fun ω => (L.u₁ ω, (L.s ω 0).2, L.u ω, L.u₂ ω, L.k₂ ω))).pmf (u₁, a₂', u, u₂, k₂) := by
        simp only [ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.s ω 0).2]
        · exact ite_congr_prop ⟨fun h => Prod.ext (Prod.mk.inj h).1 (Prod.ext rfl (Prod.mk.inj h).2),
            fun h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2⟩
        · intro a₂' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h =>
            absurd (Prod.mk.inj (Prod.mk.inj h).2).1 (Ne.symm hne)
        · intro h; exact absurd (mem_univ _) h
      rw [hs]
      simp_rw [hsum1, ← mul_sum, ProbDist.sum_one, mul_one]
    have hsum3 : ∀ a₂', (L.joint.map (fun ω => ((L.s ω 0).2, L.u ω, L.u₂ ω, L.k₂ ω))).pmf (a₂', u, u₂, k₂) =
        L.pU.pmf u * (L.pU₂ u).pmf u₂ * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₂' := by
      intro a₂'
      have hs : (L.joint.map (fun ω => ((L.s ω 0).2, L.u ω, L.u₂ ω, L.k₂ ω))).pmf (a₂', u, u₂, k₂) =
          ∑ u₁', (L.joint.map (fun ω => (L.u₁ ω, (L.s ω 0).2, L.u ω, L.u₂ ω, L.k₂ ω))).pmf (u₁', a₂', u, u₂, k₂) := by
        simp only [ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.u₁ ω)]
        · exact ite_congr_prop ⟨fun h => Prod.ext rfl h, fun h => (Prod.mk.inj h).2⟩
        · intro u₁' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h =>
            absurd (Prod.mk.inj h).1 (Ne.symm hne)
        · intro h; exact absurd (mem_univ _) h
      rw [hs]
      simp_rw [hsum1]
      calc
        ∑ u₁', L.pU.pmf u * (L.pU₁ u).pmf u₁' * (L.pU₂ u).pmf u₂ * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₂'
          = (L.pU.pmf u * (L.pU₂ u).pmf u₂ * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₂') *
            ∑ u₁', (L.pU₁ u).pmf u₁' := by
            rw [mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [ProbDist.sum_one, mul_one]
    have hsum4 : (L.joint.map (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω))).pmf (u, u₂, k₂) =
        L.pU.pmf u * (L.pU₂ u).pmf u₂ * (L.pK₂ (u, u₂)).pmf k₂ := by
      have hs : (L.joint.map (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω))).pmf (u, u₂, k₂) =
          ∑ a₂', (L.joint.map (fun ω => ((L.s ω 0).2, L.u ω, L.u₂ ω, L.k₂ ω))).pmf (a₂', u, u₂, k₂) := by
        simp only [ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.s ω 0).2]
        · exact ite_congr_prop ⟨fun h => Prod.ext rfl h, fun h => (Prod.mk.inj h).2⟩
        · intro a₂' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h =>
            absurd (Prod.mk.inj h).1 (Ne.symm hne)
        · intro h; exact absurd (mem_univ _) h
      rw [hs]
      simp_rw [hsum3, ← mul_sum, ProbDist.sum_one, mul_one]
    rw [hsum1 u₁ a₂, hsum2, hsum3 a₂, hsum4]; ring
  have hpartA : cmi L.joint L.u₁ L.z₂ (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω)) =
      condEnt L.joint L.k₁ (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω, (L.s ω 0).2)) -
      condEnt L.joint L.k₁ L.f₀ := by
    have hz2_eq : cmi L.joint L.u₁ L.z₂ (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω)) =
        cmi L.joint L.u₁ (fun ω => ((L.s ω 0).2, L.k₁ ω)) (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω)) := by
      have hsupp : L.joint.map (fun ω => (L.u₁ ω, L.z₂ ω, (L.u ω, L.u₂ ω, L.k₂ ω))) =
          L.joint.map (fun ω => (L.u₁ ω, (fun _ : Fin 1 => ((L.s ω 0).2, L.k₁ ω 0 Fin.elim0)), (L.u ω, L.u₂ ω, L.k₂ ω))) :=
        map_congr_pmf _ _ _ fun ω hp => by
          refine Prod.ext rfl (Prod.ext ?_ rfl)
          funext i; fin_cases i; exact (llloy1_pmf_pos hp).2.2
      unfold cmi
      rw [hsupp]
      exact cmi_map_inj L.joint L.u₁ (fun ω => ((L.s ω 0).2, L.k₁ ω))
        (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω))
        id (fun p _ => (p.1, p.2 0 Fin.elim0)) id
        Function.injective_id
        (fun a b h => by
          have h0 := congrFun h 0; simp only [Prod.mk.injEq] at h0
          exact Prod.ext h0.1 (strat1_eval_inj h0.2))
        Function.injective_id
    rw [hz2_eq, cmi_chain, ha2_indep, zero_add, cmi_symm, cmi_eq_condEnt_sub]
    have hre1 : condEnt L.joint L.k₁ (fun ω => ((L.s ω 0).2, L.u ω, L.u₂ ω, L.k₂ ω)) =
        condEnt L.joint L.k₁ (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω, (L.s ω 0).2)) := by
      unfold condEnt
      have h1 := shannonEntropy_map_comp_inj L.joint (fun ω => (L.k₁ ω, (L.u ω, L.u₂ ω, L.k₂ ω, (L.s ω 0).2)))
        (f := fun t => (t.1, t.2.2.2.2, t.2.1, t.2.2.1, t.2.2.2.1))
        (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2.1 (Prod.ext h.2.2.2.1 (Prod.ext h.2.2.2.2 h.2.1))))
      have h2 := shannonEntropy_map_comp_inj L.joint (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω, (L.s ω 0).2))
        (f := fun t => (t.2.2.2, t.1, t.2.1, t.2.2.1))
        (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.2.2.1 (Prod.ext h.2.2.2 h.1)))
      rw [← h1, ← h2]; rfl
    have hre2 : condEnt L.joint L.k₁ (fun ω => (L.u₁ ω, (L.s ω 0).2, L.u ω, L.u₂ ω, L.k₂ ω)) =
        condEnt L.joint L.k₁ (fun ω => (L.f₀ ω, (L.k₂ ω, (L.s ω 0).2))) := by
      unfold condEnt
      have h1 := shannonEntropy_map_comp_inj L.joint (fun ω => (L.k₁ ω, (L.f₀ ω, (L.k₂ ω, (L.s ω 0).2))))
        (f := fun t => (t.1, t.2.1.2.1, t.2.2.2, t.2.1.1, t.2.1.2.2, t.2.2.1))
        (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext (Prod.ext h.2.2.2.1 (Prod.ext h.2.1 h.2.2.2.2.1)) (Prod.ext h.2.2.2.2.2 h.2.2.1)))
      have h2 := shannonEntropy_map_comp_inj L.joint (fun ω => (L.f₀ ω, (L.k₂ ω, (L.s ω 0).2)))
        (f := fun t => (t.1.2.1, t.2.2, t.1.1, t.1.2.2, t.2.1))
        (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.2.2.1 (Prod.ext h.1 h.2.2.2.1)) (Prod.ext h.2.2.2.2 h.2.1))
      rw [← h1, ← h2]; rfl
    rw [hre1, hre2, condEnt_drop_cond_indep L.joint L.k₁ L.f₀ (fun ω => (L.k₂ ω, (L.s ω 0).2)) hk1_indep]
  -- Part B: cmi v₁c (k₁, z₁) (f₀, k₂, z₂) = commonDebit w s
  have hpartB : cmi L.joint L.v₁c (fun ω => (L.k₁ ω, L.z₁ ω)) (fun ω => (L.f₀ ω, L.k₂ ω, L.z₂ ω)) =
      commonDebit ((L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).map (Fintype.equivFin _))
        (fun i =>
          let p := (Fintype.equivFin _).symm i
          splitOfKernel (fun a₁ => (L.pV₁ (p.1.1, p.1.2.1, p.1.2.2, p.2.1, fun _ => (a₁, p.2.2 0 Fin.elim0))).fst)) := by
    unfold commonDebit
    refine Eq.trans ?_ (sum_map_equivFin (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))) (fun p =>
      mutualInfo (description (splitOfKernel (fun a₁ =>
        (L.pV₁ (p.1.1, p.1.2.1, p.1.2.2, p.2.1, fun _ => (a₁, p.2.2 0 Fin.elim0))).fst))))).symm
    -- Relate cmi to cmi v₁c a₁ (w₀, a₂)
    have hre : cmi L.joint L.v₁c (fun ω => (L.k₁ ω, L.z₁ ω)) (fun ω => (L.f₀ ω, L.k₂ ω, L.z₂ ω)) =
        cmi L.joint L.v₁c (fun ω => (L.s ω 0).1) (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2)) := by
      have hsupp : L.joint.map (fun ω => (L.v₁c ω, (L.k₁ ω, L.z₁ ω), (L.f₀ ω, L.k₂ ω, L.z₂ ω))) =
          L.joint.map (fun ω => (L.v₁c ω, (L.k₁ ω, fun _ : Fin 1 => ((L.s ω 0).1, L.k₂ ω 0 Fin.elim0)),
            (L.f₀ ω, L.k₂ ω, fun _ : Fin 1 => ((L.s ω 0).2, L.k₁ ω 0 Fin.elim0)))) :=
        map_congr_pmf _ _ _ fun ω hp => by
          obtain ⟨_, hz1, hz2⟩ := llloy1_pmf_pos hp
          refine Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (Prod.ext rfl ?_))) <;>
            (funext i; fin_cases i)
          · exact hz1
          · exact hz2
      rw [cmi_unfold, cmi_unfold]
      have h1 : shannonEntropy (L.joint.map (fun ω => (L.v₁c ω, L.f₀ ω, L.k₂ ω, L.z₂ ω))) =
          shannonEntropy (L.joint.map (fun ω => (L.v₁c ω, (L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2))) := by
        have hm := map_congr_pmf L.joint (fun ω => (L.v₁c ω, L.f₀ ω, L.k₂ ω, L.z₂ ω))
          (fun ω => (L.v₁c ω, L.f₀ ω, L.k₂ ω, fun _ : Fin 1 => (((L.s ω 0).2, L.k₁ ω 0 Fin.elim0) : general.Z₂)))
          (fun ω hp => by refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)); funext i; fin_cases i; exact (llloy1_pmf_pos hp).2.2)
        rw [hm]
        exact shannonEntropy_map_comp_inj L.joint (fun ω => (L.v₁c ω, (L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2))
          (f := fun t => (t.1, t.2.1.1, t.2.1.2.2, fun _ : Fin 1 => ((t.2.2, t.2.1.2.1 0 Fin.elim0) : general.Z₂)))
          (fun a b h => by
            simp only [Prod.mk.injEq] at h
            have h0 := congrFun h.2.2.2 0; rcases Prod.mk.inj h0 with ⟨h0a, h0b⟩
            exact Prod.ext h.1 (Prod.ext (Prod.ext h.2.1 (Prod.ext (strat1_eval_inj h0b) h.2.2.1)) h0a))
      have h2 : shannonEntropy (L.joint.map (fun ω => ((L.k₁ ω, L.z₁ ω), L.f₀ ω, L.k₂ ω, L.z₂ ω))) =
          shannonEntropy (L.joint.map (fun ω => ((L.s ω 0).1, (L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2))) := by
        have hm := map_congr_pmf L.joint (fun ω => ((L.k₁ ω, L.z₁ ω), L.f₀ ω, L.k₂ ω, L.z₂ ω))
          (fun ω => ((L.k₁ ω, fun _ : Fin 1 => (((L.s ω 0).1, L.k₂ ω 0 Fin.elim0) : general.Z₁)),
            L.f₀ ω, L.k₂ ω, fun _ : Fin 1 => (((L.s ω 0).2, L.k₁ ω 0 Fin.elim0) : general.Z₂)))
          (fun ω hp => by
            obtain ⟨_, hz1, hz2⟩ := llloy1_pmf_pos hp
            refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (Prod.ext rfl ?_)) <;> (funext i; fin_cases i)
            · exact hz1
            · exact hz2)
        rw [hm]
        exact shannonEntropy_map_comp_inj L.joint (fun ω => ((L.s ω 0).1, (L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2))
          (f := fun t => ((t.2.1.2.1, fun _ : Fin 1 => ((t.1, t.2.1.2.2 0 Fin.elim0) : general.Z₁)),
            t.2.1.1, t.2.1.2.2, fun _ : Fin 1 => ((t.2.2, t.2.1.2.1 0 Fin.elim0) : general.Z₂)))
          (fun a b h => by
            simp only [Prod.mk.injEq] at h
            have hz1 := congrFun h.1.2 0; have hz2 := congrFun h.2.2.2 0
            rcases Prod.mk.inj hz1 with ⟨hz1a, _⟩; rcases Prod.mk.inj hz2 with ⟨hz2a, _⟩
            exact Prod.ext hz1a (Prod.ext (Prod.ext h.2.1 (Prod.ext h.1.1 h.2.2.1)) hz2a))
      have h3 : shannonEntropy (L.joint.map (fun ω => (L.v₁c ω, (L.k₁ ω, L.z₁ ω), L.f₀ ω, L.k₂ ω, L.z₂ ω))) =
          shannonEntropy (L.joint.map (fun ω => (L.v₁c ω, (L.s ω 0).1, (L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2))) := by
        rw [hsupp]
        exact shannonEntropy_map_comp_inj L.joint (fun ω => (L.v₁c ω, (L.s ω 0).1, (L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2))
          (f := fun t => (t.1, (t.2.2.1.2.1, fun _ : Fin 1 => ((t.2.1, t.2.2.1.2.2 0 Fin.elim0) : general.Z₁)),
            t.2.2.1.1, t.2.2.1.2.2, fun _ : Fin 1 => ((t.2.2.2, t.2.2.1.2.1 0 Fin.elim0) : general.Z₂)))
          (fun a b h => by
            simp only [Prod.mk.injEq] at h
            have hz1 := congrFun h.2.1.2 0; have hz2 := congrFun h.2.2.2.2 0
            rcases Prod.mk.inj hz1 with ⟨hz1a, _⟩; rcases Prod.mk.inj hz2 with ⟨hz2a, _⟩
            exact Prod.ext h.1 (Prod.ext hz1a (Prod.ext (Prod.ext h.2.2.1 (Prod.ext h.2.1.1 h.2.2.2.1)) hz2a)))
      have h4 : shannonEntropy (L.joint.map (fun ω => (L.f₀ ω, L.k₂ ω, L.z₂ ω))) =
          shannonEntropy (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2))) := by
        have hm := map_congr_pmf L.joint (fun ω => (L.f₀ ω, L.k₂ ω, L.z₂ ω))
          (fun ω => (L.f₀ ω, L.k₂ ω, fun _ : Fin 1 => (((L.s ω 0).2, L.k₁ ω 0 Fin.elim0) : general.Z₂)))
          (fun ω hp => by refine Prod.ext rfl (Prod.ext rfl ?_); funext i; fin_cases i; exact (llloy1_pmf_pos hp).2.2)
        rw [hm]
        exact shannonEntropy_map_comp_inj L.joint (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2))
          (f := fun t => (t.1.1, t.1.2.2, fun _ : Fin 1 => ((t.2, t.1.2.1 0 Fin.elim0) : general.Z₂)))
          (fun a b h => by
            simp only [Prod.mk.injEq] at h
            have hz2 := congrFun h.2.2 0; rcases Prod.mk.inj hz2 with ⟨hz2a, hz2b⟩
            exact Prod.ext (Prod.ext h.1 (Prod.ext (strat1_eval_inj hz2b) h.2.1)) hz2a)
      rw [h1, h2, h3, h4]
    rw [hre]
    letI : Nonempty L.Sample := llloy1_sample_nonempty L
    let ω₀ := Classical.arbitrary L.Sample
    rw [cmi_eq_avg L.joint L.v₁c (fun ω => (L.s ω 0).1)
      (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2)) (diracDist (L.v₁c ω₀, false))]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w₀ _ => ?_
    rcases w₀ with ⟨⟨u, u₁, u₂⟩, k₁, k₂⟩
    let K₁ := fun a₁ => (L.pV₁ (u, u₁, u₂, k₁, fun _ => (a₁, k₂ 0 Fin.elim0))).fst
    have hwa2 : ∀ a₂ : Bool,
        (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2))).pmf (((u, u₁, u₂), k₁, k₂), a₂) =
        (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).pmf ((u, u₁, u₂), k₁, k₂) * fair.pmf a₂ := by
      intro a₂
      have hw : (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).pmf ((u, u₁, u₂), k₁, k₂) =
          ∑ a₂' : Bool, (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2))).pmf (((u, u₁, u₂), k₁, k₂), a₂') := by
        simp only [ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.s ω 0).2]
        · exact ite_congr_prop ⟨fun h => Prod.ext h rfl, fun h => (Prod.mk.inj h).1⟩
        · intro a₂' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h =>
            absurd (Prod.mk.inj h).2 (Ne.symm hne)
        · intro h; exact absurd (mem_univ _) h
      rw [hw]; symm
      change (∑ a₂', (L.joint.map (fun ω => (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).2))).pmf (((u, u₁, u₂), k₁, k₂), a₂')) * fair.pmf a₂ = _
      simp_rw [llloy1_map_w0_a2 L u u₁ u₂ k₁ k₂, ← mul_sum, ProbDist.sum_one, mul_one]
      exact (llloy1_map_w0_a2 L u u₁ u₂ k₁ k₂ a₂).symm
    have hfib : ∀ a₂ : Bool,
        (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2))).pmf (((u, u₁, u₂), k₁, k₂), a₂) ≠ 0 →
        condFiber L.joint (fun ω => (L.v₁c ω, (L.s ω 0).1))
          (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2)) (diracDist (L.v₁c ω₀, false)) (((u, u₁, u₂), k₁, k₂), a₂) =
        description (splitOfKernel K₁) := by
      intro a₂ hne
      rw [description_splitOfKernel]
      apply probDist_eq_of_pmf; rintro ⟨v₁c, a₁⟩
      rw [condFiber_pmf_eq _ _ _ _ _ _ hne]
      have hnum : (L.joint.map (fun ω => ((L.v₁c ω, (L.s ω 0).1), (L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2))).pmf
          ((v₁c, a₁), ((u, u₁, u₂), k₁, k₂), a₂) =
          (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1, (L.s ω 0).2, L.v₁c ω))).pmf
            (((u, u₁, u₂), k₁, k₂), a₁, a₂, v₁c) := by
        simp only [ProbDist.map]
        refine Finset.sum_congr rfl fun ω _ =>
          ite_congr_prop (by simp [Prod.mk.injEq]; tauto)
      rw [hnum, llloy1_map_w0_a_v1c L (u, u₁, u₂) k₁ k₂ a₁ a₂ v₁c]
      have hden := llloy1_map_w0_a2 L u u₁ u₂ k₁ k₂ a₂
      have hne' : L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
          (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₂ ≠ 0 := by
        rw [← hden]; exact hne
      change _ / (L.joint.map (fun ω => (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).2))).pmf (((u, u₁, u₂), k₁, k₂), a₂) = _
      rw [hden]
      have hrhs : ((Packing.join fair K₁).map Prod.swap).pmf (v₁c, a₁) = fair.pmf a₁ * (K₁ a₁).pmf v₁c := by
        simp only [ProbDist.map, Packing.join, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single v₁c]
          · simp
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (mem_univ _) h
        · intro b _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (mem_univ _) h
      rw [hrhs]
      calc
        _ = (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
            (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₂) *
            (fair.pmf a₁ * (K₁ a₁).pmf v₁c) /
            (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
            (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₂) := by dsimp only [K₁]; ring
        _ = fair.pmf a₁ * (K₁ a₁).pmf v₁c := mul_div_cancel_left₀ _ hne'
    have hterm : ∀ a₂ : Bool,
        (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2))).pmf (((u, u₁, u₂), k₁, k₂), a₂) *
          mutualInfo (condFiber L.joint (fun ω => (L.v₁c ω, (L.s ω 0).1))
            (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2)) (diracDist (L.v₁c ω₀, false)) (((u, u₁, u₂), k₁, k₂), a₂)) =
        (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).pmf ((u, u₁, u₂), k₁, k₂) *
          mutualInfo (description (splitOfKernel K₁)) * fair.pmf a₂ := by
      intro a₂
      by_cases hz : (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).2))).pmf (((u, u₁, u₂), k₁, k₂), a₂) = 0
      · rw [hz, zero_mul]
        have hwa := hwa2 a₂; rw [hz] at hwa
        have hfair_ne : fair.pmf a₂ ≠ 0 := by cases a₂ <;> norm_num [fair, ProbDist.bernoulli]
        have hw0 : (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).pmf ((u, u₁, u₂), k₁, k₂) = 0 :=
          (mul_eq_zero.mp hwa.symm).resolve_right hfair_ne
        simp [hw0]
      · rw [hfib a₂ hz, hwa2 a₂, mul_right_comm]; rfl
    simp_rw [hterm, ← mul_sum, ProbDist.sum_one, mul_one]
    rfl
  have hrhs_eq : (wordLaw L.joint (fun ω (_ : Fin 1) => (L.k₁ ω 0 Fin.elim0 : Bool))
      (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω, (L.s ω 0).2))).bits -
      (∑ i, ((L.joint.map L.f₀).map eF₀).pmf i *
        shannonEntropy (condFiber L.joint (fun ω => ((L.k₁ ω 0 Fin.elim0 : Bool), eO₁ (obs₁ ω)))
          L.f₀ fb₁ (eF₀.symm i)).fst) -
      commonDebit ((L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).map (Fintype.equivFin _))
        (fun i =>
          let p := (Fintype.equivFin _).symm i
          splitOfKernel (fun a₁ => (L.pV₁ (p.1.1, p.1.2.1, p.1.2.2, p.2.1, fun _ => (a₁, p.2.2 0 Fin.elim0))).fst)) =
      cmi L.joint L.u₁ L.z₂ (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω)) -
      cmi L.joint L.v₁c (fun ω => (L.k₁ ω, L.z₁ ω)) (fun ω => (L.f₀ ω, L.k₂ ω, L.z₂ ω)) := by
    linarith [hbits, hfine_sum, hfine, hcoarse, hpartA, hpartB]
  exact hrhs_eq.symm

private theorem singleView₂_crib (L : LlloyLaw general 1) :
    L.tests.crib₂ = (singleView₂ L).crib := by
  haveI : Nonempty L.Sample := llloy1_sample_nonempty L
  let ω₀ := Classical.arbitrary L.Sample
  let O₂ := Strat general.Z₁ general.X₁ 1 ×
    ((Fin 1 → general.Y) × (Fin 1 → general.S)) ×
    Fin L.nV₁c × Fin L.nV₂c × Fin L.nV₁p
  let obs₂ : L.Sample → O₂ := fun ω => (L.k₁ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₁p ω)
  let eF₀ := Fintype.equivFin (Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
  let eO₂ := Fintype.equivFin O₂
  let fb₂ := diracDist (false, eO₂ (obs₂ ω₀))
  dsimp only [LlloyLaw.tests, SingleView.crib, SingleView.fine, singleView₂]
  have hbits : (wordLaw L.joint (fun ω (_ : Fin 1) => (L.k₂ ω 0 Fin.elim0 : Bool))
      (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω, (L.s ω 0).1))).bits =
      condEnt L.joint (fun ω (_ : Fin 1) => (L.k₂ ω 0 Fin.elim0 : Bool))
        (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω, (L.s ω 0).1)) :=
    wordLaw_bits L.joint (fun ω (_ : Fin 1) => (L.k₂ ω 0 Fin.elim0 : Bool))
      (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω, (L.s ω 0).1))
  have hfine_sum := sum_map_equivFin (L.joint.map L.f₀) (fun f₀ =>
    shannonEntropy (condFiber L.joint (fun ω => ((L.k₂ ω 0 Fin.elim0 : Bool), eO₂ (obs₂ ω)))
      L.f₀ fb₂ f₀).fst)
  have hfine : (∑ f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂,
      (L.joint.map L.f₀).pmf f₀ *
        shannonEntropy (condFiber L.joint (fun ω => ((L.k₂ ω 0 Fin.elim0 : Bool), eO₂ (obs₂ ω)))
          L.f₀ fb₂ f₀).fst) =
      condEnt L.joint L.k₂ L.f₀ := by
    have h1 : ∀ f₀, (L.joint.map L.f₀).pmf f₀ *
        shannonEntropy (condFiber L.joint (fun ω => ((L.k₂ ω 0 Fin.elim0 : Bool), eO₂ (obs₂ ω)))
          L.f₀ fb₂ f₀).fst =
        (L.joint.map L.f₀).pmf f₀ *
          shannonEntropy (condFiber L.joint (fun ω => (L.k₂ ω 0 Fin.elim0 : Bool)) L.f₀ (diracDist false) f₀) := by
      intro f₀
      by_cases hf : (L.joint.map L.f₀).pmf f₀ = 0
      · simp [hf]
      · congr 2
        apply probDist_eq_of_pmf; intro b
        simp only [ProbDist.fst, condFiber, hf, ↓reduceIte, ← sum_div]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (eO₂ (obs₂ ω))]
        · simp
        · intro c _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (mem_univ _) h
    simp_rw [h1, ← condEnt_eq_avg]
    unfold condEnt
    have hinj : Function.Injective (fun p : Strat general.Z₂ general.X₂ 1 × (Fin L.nU × Fin L.nU₁ × Fin L.nU₂) =>
        (p.1 0 Fin.elim0, p.2)) := strat1_eval_inj.prodMap Function.injective_id
    rw [← shannonEntropy_map_comp_inj L.joint (fun ω => (L.k₂ ω, L.f₀ ω)) hinj]
    rfl
  have hcoarse : condEnt L.joint (fun ω (_ : Fin 1) => (L.k₂ ω 0 Fin.elim0 : Bool))
      (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω, (L.s ω 0).1)) =
      condEnt L.joint L.k₂ (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω, (L.s ω 0).1)) := by
    unfold condEnt
    have hinj : Function.Injective (fun p : Strat general.Z₂ general.X₂ 1 × (Fin L.nU × Fin L.nU₁ × Strat general.Z₁ general.X₁ 1 × Bool) =>
        ((fun _ : Fin 1 => p.1 0 Fin.elim0), p.2)) := by
      rintro ⟨k1, r1⟩ ⟨k2, r2⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (strat1_eval_inj (congrFun h.1 0)) h.2
    rw [← shannonEntropy_map_comp_inj L.joint
      (fun ω => (L.k₂ ω, (L.u ω, L.u₁ ω, L.k₁ ω, (L.s ω 0).1))) hinj]
    rfl
  have hk2_indep : cmi L.joint L.k₂ (fun ω => (L.k₁ ω, (L.s ω 0).1)) L.f₀ = 0 := by
    apply cmi_zero_of_factor
    intro k₂ ⟨k₁, a₁⟩ ⟨u, u₁, u₂⟩
    have h12 : (L.joint.map (fun ω => (L.k₂ ω, (L.k₁ ω, (L.s ω 0).1), L.f₀ ω))).pmf (k₂, (k₁, a₁), (u, u₁, u₂)) =
        L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
        (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₁ := by
      have := llloy1_map_w0_a1 L u u₁ u₂ k₁ k₂ a₁
      rw [← this]
      simp only [ProbDist.map, LlloyLaw.f₀]
      refine Finset.sum_congr rfl fun ω _ => by
        by_cases h : (L.k₂ ω, (L.k₁ ω, (L.s ω 0).1), L.u ω, L.u₁ ω, L.u₂ ω) = (k₂, (k₁, a₁), u, u₁, u₂)
        · simp only [Prod.mk.injEq] at h; simp [h]
        · have h' : (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).1) ≠ (((u, u₁, u₂), k₁, k₂), a₁) := by
            intro heq; apply h; simp only [Prod.mk.injEq] at heq; simp [heq]
          simp [h, h']
    have hf0 : (L.joint.map L.f₀).pmf (u, u₁, u₂) =
        L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ := by
      have hsum : (L.joint.map L.f₀).pmf (u, u₁, u₂) =
          ∑ k₁', ∑ k₂', ∑ a₁', (L.joint.map (fun ω => (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).1))).pmf
            (((u, u₁, u₂), k₁', k₂'), a₁') := by
        simp only [ProbDist.map, LlloyLaw.f₀]
        symm
        refine (Finset.sum_congr rfl fun k₁' _ => Finset.sum_congr rfl fun k₂' _ => Finset.sum_comm).trans ?_
        refine (Finset.sum_congr rfl fun k₁' _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.k₁ ω)]
        · rw [Finset.sum_eq_single (L.k₂ ω)]
          · rw [Finset.sum_eq_single (L.s ω 0).1]
            · simp
            · intro a₁' _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (mem_univ _) h
          · intro k₂' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro h; exact absurd (mem_univ _) h
        · intro k₁' _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · intro h; exact absurd (mem_univ _) h
      rw [hsum]
      simp_rw [llloy1_map_w0_a1 L u u₁ u₂, ← mul_sum, ProbDist.sum_one, mul_one]
      simp_rw [← mul_sum, ProbDist.sum_one, mul_one]
      rw [← mul_sum, ProbDist.sum_one, mul_one]
    have hk2f : (L.joint.map (fun ω => (L.k₂ ω, L.f₀ ω))).pmf (k₂, (u, u₁, u₂)) =
        L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ * (L.pK₂ (u, u₂)).pmf k₂ := by
      have hsum : (L.joint.map (fun ω => (L.k₂ ω, L.f₀ ω))).pmf (k₂, (u, u₁, u₂)) =
          ∑ k₁', ∑ a₁', (L.joint.map (fun ω => (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).1))).pmf
            (((u, u₁, u₂), k₁', k₂), a₁') := by
        simp only [ProbDist.map, LlloyLaw.f₀]
        symm
        refine (Finset.sum_congr rfl fun k₁' _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.k₁ ω)]
        · rw [Finset.sum_eq_single (L.s ω 0).1]
          · exact ite_congr_prop (by simp [Prod.mk.injEq]; tauto)
          · intro a₁' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (mem_univ _) h
        · intro k₁' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · intro h; exact absurd (mem_univ _) h
      rw [hsum]
      simp_rw [llloy1_map_w0_a1 L u u₁ u₂, ← mul_sum, ProbDist.sum_one, mul_one]
      calc
        ∑ k₁', L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ * (L.pK₁ (u, u₁)).pmf k₁' * (L.pK₂ (u, u₂)).pmf k₂
          = (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ * (L.pK₂ (u, u₂)).pmf k₂) *
            ∑ k₁', (L.pK₁ (u, u₁)).pmf k₁' := by
            rw [mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [ProbDist.sum_one, mul_one]
    have hk1a1f : (L.joint.map (fun ω => ((L.k₁ ω, (L.s ω 0).1), L.f₀ ω))).pmf ((k₁, a₁), (u, u₁, u₂)) =
        L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ * (L.pK₁ (u, u₁)).pmf k₁ * fair.pmf a₁ := by
      have hsum : (L.joint.map (fun ω => ((L.k₁ ω, (L.s ω 0).1), L.f₀ ω))).pmf ((k₁, a₁), (u, u₁, u₂)) =
          ∑ k₂', (L.joint.map (fun ω => (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).1))).pmf
            (((u, u₁, u₂), k₁, k₂'), a₁) := by
        simp only [ProbDist.map, LlloyLaw.f₀]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.k₂ ω)]
        · exact ite_congr_prop (by simp [Prod.mk.injEq]; tauto)
        · intro k₂' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h =>
            absurd (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).2 (Ne.symm hne)
        · intro h; exact absurd (mem_univ _) h
      rw [hsum]
      simp_rw [llloy1_map_w0_a1 L u u₁ u₂]
      calc
        ∑ k₂', L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
            (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂' * fair.pmf a₁
          = (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
            (L.pK₁ (u, u₁)).pmf k₁ * fair.pmf a₁) * ∑ k₂', (L.pK₂ (u, u₂)).pmf k₂' := by
            rw [mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [ProbDist.sum_one, mul_one]
    rw [h12, hf0, hk2f, hk1a1f]; ring
  have ha1_indep : cmi L.joint L.u₂ (fun ω => (L.s ω 0).1) (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω)) = 0 := by
    apply cmi_zero_of_factor
    intro u₂ a₁ ⟨u, u₁, k₁⟩
    have hsum1 : ∀ u₂' a₁', (L.joint.map (fun ω => (L.u₂ ω, (L.s ω 0).1, L.u ω, L.u₁ ω, L.k₁ ω))).pmf (u₂', a₁', u, u₁, k₁) =
        L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂' * (L.pK₁ (u, u₁)).pmf k₁ * fair.pmf a₁' := by
      intro u₂' a₁'
      have hs : (L.joint.map (fun ω => (L.u₂ ω, (L.s ω 0).1, L.u ω, L.u₁ ω, L.k₁ ω))).pmf (u₂', a₁', u, u₁, k₁) =
          ∑ k₂', (L.joint.map (fun ω => (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).1))).pmf
            (((u, u₁, u₂'), k₁, k₂'), a₁') := by
        simp only [ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.k₂ ω)]
        · exact ite_congr_prop (by simp [Prod.mk.injEq]; tauto)
        · intro k₂' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h =>
            absurd (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).2 (Ne.symm hne)
        · intro h; exact absurd (mem_univ _) h
      rw [hs]
      simp_rw [llloy1_map_w0_a1 L u u₁ u₂']
      calc
        ∑ k₂', L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂' *
            (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂')).pmf k₂' * fair.pmf a₁'
          = (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂' *
            (L.pK₁ (u, u₁)).pmf k₁ * fair.pmf a₁') * ∑ k₂', (L.pK₂ (u, u₂')).pmf k₂' := by
            rw [mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [ProbDist.sum_one, mul_one]
    have hsum2 : (L.joint.map (fun ω => (L.u₂ ω, L.u ω, L.u₁ ω, L.k₁ ω))).pmf (u₂, u, u₁, k₁) =
        L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ * (L.pK₁ (u, u₁)).pmf k₁ := by
      have hs : (L.joint.map (fun ω => (L.u₂ ω, L.u ω, L.u₁ ω, L.k₁ ω))).pmf (u₂, u, u₁, k₁) =
          ∑ a₁', (L.joint.map (fun ω => (L.u₂ ω, (L.s ω 0).1, L.u ω, L.u₁ ω, L.k₁ ω))).pmf (u₂, a₁', u, u₁, k₁) := by
        simp only [ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.s ω 0).1]
        · exact ite_congr_prop ⟨fun h => Prod.ext (Prod.mk.inj h).1 (Prod.ext rfl (Prod.mk.inj h).2),
            fun h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2⟩
        · intro a₁' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h =>
            absurd (Prod.mk.inj (Prod.mk.inj h).2).1 (Ne.symm hne)
        · intro h; exact absurd (mem_univ _) h
      rw [hs]; simp_rw [hsum1, ← mul_sum, ProbDist.sum_one, mul_one]
    have hsum3 : ∀ a₁', (L.joint.map (fun ω => ((L.s ω 0).1, L.u ω, L.u₁ ω, L.k₁ ω))).pmf (a₁', u, u₁, k₁) =
        L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pK₁ (u, u₁)).pmf k₁ * fair.pmf a₁' := by
      intro a₁'
      have hs : (L.joint.map (fun ω => ((L.s ω 0).1, L.u ω, L.u₁ ω, L.k₁ ω))).pmf (a₁', u, u₁, k₁) =
          ∑ u₂', (L.joint.map (fun ω => (L.u₂ ω, (L.s ω 0).1, L.u ω, L.u₁ ω, L.k₁ ω))).pmf (u₂', a₁', u, u₁, k₁) := by
        simp only [ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.u₂ ω)]
        · exact ite_congr_prop ⟨fun h => Prod.ext rfl h, fun h => (Prod.mk.inj h).2⟩
        · intro u₂' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h =>
            absurd (Prod.mk.inj h).1 (Ne.symm hne)
        · intro h; exact absurd (mem_univ _) h
      rw [hs]; simp_rw [hsum1]
      calc
        ∑ u₂', L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂' * (L.pK₁ (u, u₁)).pmf k₁ * fair.pmf a₁'
          = (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pK₁ (u, u₁)).pmf k₁ * fair.pmf a₁') *
            ∑ u₂', (L.pU₂ u).pmf u₂' := by
            rw [mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [ProbDist.sum_one, mul_one]
    have hsum4 : (L.joint.map (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω))).pmf (u, u₁, k₁) =
        L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pK₁ (u, u₁)).pmf k₁ := by
      have hs : (L.joint.map (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω))).pmf (u, u₁, k₁) =
          ∑ a₁', (L.joint.map (fun ω => ((L.s ω 0).1, L.u ω, L.u₁ ω, L.k₁ ω))).pmf (a₁', u, u₁, k₁) := by
        simp only [ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.s ω 0).1]
        · exact ite_congr_prop ⟨fun h => Prod.ext rfl h, fun h => (Prod.mk.inj h).2⟩
        · intro a₁' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h =>
            absurd (Prod.mk.inj h).1 (Ne.symm hne)
        · intro h; exact absurd (mem_univ _) h
      rw [hs]; simp_rw [hsum3, ← mul_sum, ProbDist.sum_one, mul_one]
    rw [hsum1 u₂ a₁, hsum2, hsum3 a₁, hsum4]; ring
  have hpartA : cmi L.joint L.u₂ L.z₁ (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω)) =
      condEnt L.joint L.k₂ (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω, (L.s ω 0).1)) -
      condEnt L.joint L.k₂ L.f₀ := by
    have hz1_eq : cmi L.joint L.u₂ L.z₁ (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω)) =
        cmi L.joint L.u₂ (fun ω => ((L.s ω 0).1, L.k₂ ω)) (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω)) := by
      have hsupp : L.joint.map (fun ω => (L.u₂ ω, L.z₁ ω, (L.u ω, L.u₁ ω, L.k₁ ω))) =
          L.joint.map (fun ω => (L.u₂ ω, (fun _ : Fin 1 => ((L.s ω 0).1, L.k₂ ω 0 Fin.elim0)), (L.u ω, L.u₁ ω, L.k₁ ω))) :=
        map_congr_pmf _ _ _ fun ω hp => by
          refine Prod.ext rfl (Prod.ext ?_ rfl)
          funext i; fin_cases i; exact (llloy1_pmf_pos hp).2.1
      unfold cmi; rw [hsupp]
      exact cmi_map_inj L.joint L.u₂ (fun ω => ((L.s ω 0).1, L.k₂ ω))
        (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω))
        id (fun p _ => (p.1, p.2 0 Fin.elim0)) id
        Function.injective_id
        (fun a b h => by
          have h0 := congrFun h 0; simp only [Prod.mk.injEq] at h0
          exact Prod.ext h0.1 (strat1_eval_inj h0.2))
        Function.injective_id
    rw [hz1_eq, cmi_chain, ha1_indep, zero_add, cmi_symm, cmi_eq_condEnt_sub]
    have hre1 : condEnt L.joint L.k₂ (fun ω => ((L.s ω 0).1, L.u ω, L.u₁ ω, L.k₁ ω)) =
        condEnt L.joint L.k₂ (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω, (L.s ω 0).1)) := by
      unfold condEnt
      have h1 := shannonEntropy_map_comp_inj L.joint (fun ω => (L.k₂ ω, (L.u ω, L.u₁ ω, L.k₁ ω, (L.s ω 0).1)))
        (f := fun t => (t.1, t.2.2.2.2, t.2.1, t.2.2.1, t.2.2.2.1))
        (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2.1 (Prod.ext h.2.2.2.1 (Prod.ext h.2.2.2.2 h.2.1))))
      have h2 := shannonEntropy_map_comp_inj L.joint (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω, (L.s ω 0).1))
        (f := fun t => (t.2.2.2, t.1, t.2.1, t.2.2.1))
        (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.2.2.1 (Prod.ext h.2.2.2 h.1)))
      rw [← h1, ← h2]; rfl
    have hre2 : condEnt L.joint L.k₂ (fun ω => (L.u₂ ω, (L.s ω 0).1, L.u ω, L.u₁ ω, L.k₁ ω)) =
        condEnt L.joint L.k₂ (fun ω => (L.f₀ ω, (L.k₁ ω, (L.s ω 0).1))) := by
      unfold condEnt
      have h1 := shannonEntropy_map_comp_inj L.joint (fun ω => (L.k₂ ω, (L.f₀ ω, (L.k₁ ω, (L.s ω 0).1))))
        (f := fun t => (t.1, t.2.1.2.2, t.2.2.2, t.2.1.1, t.2.1.2.1, t.2.2.1))
        (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext (Prod.ext h.2.2.2.1 (Prod.ext h.2.2.2.2.1 h.2.1)) (Prod.ext h.2.2.2.2.2 h.2.2.1)))
      have h2 := shannonEntropy_map_comp_inj L.joint (fun ω => (L.f₀ ω, (L.k₁ ω, (L.s ω 0).1)))
        (f := fun t => (t.1.2.2, t.2.2, t.1.1, t.1.2.1, t.2.1))
        (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.2.2.1 (Prod.ext h.2.2.2.1 h.1)) (Prod.ext h.2.2.2.2 h.2.1))
      rw [← h1, ← h2]; rfl
    rw [hre1, hre2, condEnt_drop_cond_indep L.joint L.k₂ L.f₀ (fun ω => (L.k₁ ω, (L.s ω 0).1)) hk2_indep]
  have hpartB : cmi L.joint L.v₂c (fun ω => (L.k₂ ω, L.z₂ ω)) (fun ω => (L.f₀ ω, L.k₁ ω, L.z₁ ω)) =
      commonDebit ((L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).map (Fintype.equivFin _))
        (fun i =>
          let p := (Fintype.equivFin _).symm i
          splitOfKernel (fun a₂ => (L.pV₂ (p.1.1, p.1.2.1, p.1.2.2, p.2.2, fun _ => (a₂, p.2.1 0 Fin.elim0))).fst)) := by
    unfold commonDebit
    refine Eq.trans ?_ (sum_map_equivFin (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))) (fun p =>
      mutualInfo (description (splitOfKernel (fun a₂ =>
        (L.pV₂ (p.1.1, p.1.2.1, p.1.2.2, p.2.2, fun _ => (a₂, p.2.1 0 Fin.elim0))).fst))))).symm
    have hre : cmi L.joint L.v₂c (fun ω => (L.k₂ ω, L.z₂ ω)) (fun ω => (L.f₀ ω, L.k₁ ω, L.z₁ ω)) =
        cmi L.joint L.v₂c (fun ω => (L.s ω 0).2) (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1)) := by
      have hsupp : L.joint.map (fun ω => (L.v₂c ω, (L.k₂ ω, L.z₂ ω), (L.f₀ ω, L.k₁ ω, L.z₁ ω))) =
          L.joint.map (fun ω => (L.v₂c ω, (L.k₂ ω, fun _ : Fin 1 => ((L.s ω 0).2, L.k₁ ω 0 Fin.elim0)),
            (L.f₀ ω, L.k₁ ω, fun _ : Fin 1 => ((L.s ω 0).1, L.k₂ ω 0 Fin.elim0)))) :=
        map_congr_pmf _ _ _ fun ω hp => by
          obtain ⟨_, hz1, hz2⟩ := llloy1_pmf_pos hp
          refine Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (Prod.ext rfl ?_))) <;>
            (funext i; fin_cases i)
          · exact hz2
          · exact hz1
      rw [cmi_unfold, cmi_unfold]
      have h1 : shannonEntropy (L.joint.map (fun ω => (L.v₂c ω, L.f₀ ω, L.k₁ ω, L.z₁ ω))) =
          shannonEntropy (L.joint.map (fun ω => (L.v₂c ω, (L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1))) := by
        have hm := map_congr_pmf L.joint (fun ω => (L.v₂c ω, L.f₀ ω, L.k₁ ω, L.z₁ ω))
          (fun ω => (L.v₂c ω, L.f₀ ω, L.k₁ ω, fun _ : Fin 1 => (((L.s ω 0).1, L.k₂ ω 0 Fin.elim0) : general.Z₁)))
          (fun ω hp => by refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)); funext i; fin_cases i; exact (llloy1_pmf_pos hp).2.1)
        rw [hm]
        exact shannonEntropy_map_comp_inj L.joint (fun ω => (L.v₂c ω, (L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1))
          (f := fun t => (t.1, t.2.1.1, t.2.1.2.1, fun _ : Fin 1 => ((t.2.2, t.2.1.2.2 0 Fin.elim0) : general.Z₁)))
          (fun a b h => by
            simp only [Prod.mk.injEq] at h
            have h0 := congrFun h.2.2.2 0; rcases Prod.mk.inj h0 with ⟨h0a, h0b⟩
            exact Prod.ext h.1 (Prod.ext (Prod.ext h.2.1 (Prod.ext h.2.2.1 (strat1_eval_inj h0b))) h0a))
      have h2 : shannonEntropy (L.joint.map (fun ω => ((L.k₂ ω, L.z₂ ω), L.f₀ ω, L.k₁ ω, L.z₁ ω))) =
          shannonEntropy (L.joint.map (fun ω => ((L.s ω 0).2, (L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1))) := by
        have hm := map_congr_pmf L.joint (fun ω => ((L.k₂ ω, L.z₂ ω), L.f₀ ω, L.k₁ ω, L.z₁ ω))
          (fun ω => ((L.k₂ ω, fun _ : Fin 1 => (((L.s ω 0).2, L.k₁ ω 0 Fin.elim0) : general.Z₂)),
            L.f₀ ω, L.k₁ ω, fun _ : Fin 1 => (((L.s ω 0).1, L.k₂ ω 0 Fin.elim0) : general.Z₁)))
          (fun ω hp => by
            obtain ⟨_, hz1, hz2⟩ := llloy1_pmf_pos hp
            refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (Prod.ext rfl ?_)) <;> (funext i; fin_cases i)
            · exact hz2
            · exact hz1)
        rw [hm]
        exact shannonEntropy_map_comp_inj L.joint (fun ω => ((L.s ω 0).2, (L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1))
          (f := fun t => ((t.2.1.2.2, fun _ : Fin 1 => ((t.1, t.2.1.2.1 0 Fin.elim0) : general.Z₂)),
            t.2.1.1, t.2.1.2.1, fun _ : Fin 1 => ((t.2.2, t.2.1.2.2 0 Fin.elim0) : general.Z₁)))
          (fun a b h => by
            simp only [Prod.mk.injEq] at h
            have hz2 := congrFun h.1.2 0; have hz1 := congrFun h.2.2.2 0
            rcases Prod.mk.inj hz1 with ⟨hz1a, _⟩; rcases Prod.mk.inj hz2 with ⟨hz2a, _⟩
            exact Prod.ext hz2a (Prod.ext (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.1.1)) hz1a))
      have h3 : shannonEntropy (L.joint.map (fun ω => (L.v₂c ω, (L.k₂ ω, L.z₂ ω), L.f₀ ω, L.k₁ ω, L.z₁ ω))) =
          shannonEntropy (L.joint.map (fun ω => (L.v₂c ω, (L.s ω 0).2, (L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1))) := by
        rw [hsupp]
        exact shannonEntropy_map_comp_inj L.joint (fun ω => (L.v₂c ω, (L.s ω 0).2, (L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1))
          (f := fun t => (t.1, (t.2.2.1.2.2, fun _ : Fin 1 => ((t.2.1, t.2.2.1.2.1 0 Fin.elim0) : general.Z₂)),
            t.2.2.1.1, t.2.2.1.2.1, fun _ : Fin 1 => ((t.2.2.2, t.2.2.1.2.2 0 Fin.elim0) : general.Z₁)))
          (fun a b h => by
            simp only [Prod.mk.injEq] at h
            have hz2 := congrFun h.2.1.2 0; have hz1 := congrFun h.2.2.2.2 0
            rcases Prod.mk.inj hz1 with ⟨hz1a, _⟩; rcases Prod.mk.inj hz2 with ⟨hz2a, _⟩
            exact Prod.ext h.1 (Prod.ext hz2a (Prod.ext (Prod.ext h.2.2.1 (Prod.ext h.2.2.2.1 h.2.1.1)) hz1a)))
      have h4 : shannonEntropy (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.z₁ ω))) =
          shannonEntropy (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1))) := by
        have hm := map_congr_pmf L.joint (fun ω => (L.f₀ ω, L.k₁ ω, L.z₁ ω))
          (fun ω => (L.f₀ ω, L.k₁ ω, fun _ : Fin 1 => (((L.s ω 0).1, L.k₂ ω 0 Fin.elim0) : general.Z₁)))
          (fun ω hp => by refine Prod.ext rfl (Prod.ext rfl ?_); funext i; fin_cases i; exact (llloy1_pmf_pos hp).2.1)
        rw [hm]
        exact shannonEntropy_map_comp_inj L.joint (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1))
          (f := fun t => (t.1.1, t.1.2.1, fun _ : Fin 1 => ((t.2, t.1.2.2 0 Fin.elim0) : general.Z₁)))
          (fun a b h => by
            simp only [Prod.mk.injEq] at h
            have hz1 := congrFun h.2.2 0; rcases Prod.mk.inj hz1 with ⟨hz1a, hz1b⟩
            exact Prod.ext (Prod.ext h.1 (Prod.ext h.2.1 (strat1_eval_inj hz1b))) hz1a)
      rw [h1, h2, h3, h4]
    rw [hre]
    letI : Nonempty L.Sample := llloy1_sample_nonempty L
    let ω₀ := Classical.arbitrary L.Sample
    rw [cmi_eq_avg L.joint L.v₂c (fun ω => (L.s ω 0).2)
      (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1)) (diracDist (L.v₂c ω₀, false))]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w₀ _ => ?_
    rcases w₀ with ⟨⟨u, u₁, u₂⟩, k₁, k₂⟩
    let K₂ := fun a₂ => (L.pV₂ (u, u₁, u₂, k₂, fun _ => (a₂, k₁ 0 Fin.elim0))).fst
    have hwa1 : ∀ a₁ : Bool,
        (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1))).pmf (((u, u₁, u₂), k₁, k₂), a₁) =
        (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).pmf ((u, u₁, u₂), k₁, k₂) * fair.pmf a₁ := by
      intro a₁
      have hw : (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).pmf ((u, u₁, u₂), k₁, k₂) =
          ∑ a₁' : Bool, (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1))).pmf (((u, u₁, u₂), k₁, k₂), a₁') := by
        simp only [ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_eq_single (L.s ω 0).1]
        · exact ite_congr_prop ⟨fun h => Prod.ext h rfl, fun h => (Prod.mk.inj h).1⟩
        · intro a₁' _ hne; exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h =>
            absurd (Prod.mk.inj h).2 (Ne.symm hne)
        · intro h; exact absurd (mem_univ _) h
      rw [hw]; symm
      change (∑ a₁', (L.joint.map (fun ω => (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).1))).pmf (((u, u₁, u₂), k₁, k₂), a₁')) * fair.pmf a₁ = _
      simp_rw [llloy1_map_w0_a1 L u u₁ u₂ k₁ k₂, ← mul_sum, ProbDist.sum_one, mul_one]
      exact (llloy1_map_w0_a1 L u u₁ u₂ k₁ k₂ a₁).symm
    have hfib : ∀ a₁ : Bool,
        (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1))).pmf (((u, u₁, u₂), k₁, k₂), a₁) ≠ 0 →
        condFiber L.joint (fun ω => (L.v₂c ω, (L.s ω 0).2))
          (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1)) (diracDist (L.v₂c ω₀, false)) (((u, u₁, u₂), k₁, k₂), a₁) =
        description (splitOfKernel K₂) := by
      intro a₁ hne
      rw [description_splitOfKernel]
      apply probDist_eq_of_pmf; rintro ⟨v₂c, a₂⟩
      rw [condFiber_pmf_eq _ _ _ _ _ _ hne]
      have hnum : (L.joint.map (fun ω => ((L.v₂c ω, (L.s ω 0).2), (L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1))).pmf
          ((v₂c, a₂), ((u, u₁, u₂), k₁, k₂), a₁) =
          (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1, (L.s ω 0).2, L.v₂c ω))).pmf
            (((u, u₁, u₂), k₁, k₂), a₁, a₂, v₂c) := by
        simp only [ProbDist.map]
        refine Finset.sum_congr rfl fun ω _ =>
          ite_congr_prop (by simp [Prod.mk.injEq]; tauto)
      rw [hnum, llloy1_map_w0_a_v2c L (u, u₁, u₂) k₁ k₂ a₁ a₂ v₂c]
      have hden := llloy1_map_w0_a1 L u u₁ u₂ k₁ k₂ a₁
      have hne' : L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
          (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₁ ≠ 0 := by
        rw [← hden]; exact hne
      change _ / (L.joint.map (fun ω => (((L.u ω, L.u₁ ω, L.u₂ ω), L.k₁ ω, L.k₂ ω), (L.s ω 0).1))).pmf (((u, u₁, u₂), k₁, k₂), a₁) = _
      rw [hden]
      have hrhs : ((Packing.join fair K₂).map Prod.swap).pmf (v₂c, a₂) = fair.pmf a₂ * (K₂ a₂).pmf v₂c := by
        simp only [ProbDist.map, Packing.join, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a₂]
        · rw [Finset.sum_eq_single v₂c]
          · simp
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (mem_univ _) h
        · intro b _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (mem_univ _) h
      rw [hrhs]
      calc
        _ = (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
            (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₁) *
            (fair.pmf a₂ * (K₂ a₂).pmf v₂c) /
            (L.pU.pmf u * (L.pU₁ u).pmf u₁ * (L.pU₂ u).pmf u₂ *
            (L.pK₁ (u, u₁)).pmf k₁ * (L.pK₂ (u, u₂)).pmf k₂ * fair.pmf a₁) := by dsimp only [K₂]; ring
        _ = fair.pmf a₂ * (K₂ a₂).pmf v₂c := mul_div_cancel_left₀ _ hne'
    have hterm : ∀ a₁ : Bool,
        (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1))).pmf (((u, u₁, u₂), k₁, k₂), a₁) *
          mutualInfo (condFiber L.joint (fun ω => (L.v₂c ω, (L.s ω 0).2))
            (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1)) (diracDist (L.v₂c ω₀, false)) (((u, u₁, u₂), k₁, k₂), a₁)) =
        (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).pmf ((u, u₁, u₂), k₁, k₂) *
          mutualInfo (description (splitOfKernel K₂)) * fair.pmf a₁ := by
      intro a₁
      by_cases hz : (L.joint.map (fun ω => ((L.f₀ ω, L.k₁ ω, L.k₂ ω), (L.s ω 0).1))).pmf (((u, u₁, u₂), k₁, k₂), a₁) = 0
      · rw [hz, zero_mul]
        have hwa := hwa1 a₁; rw [hz] at hwa
        have hfair_ne : fair.pmf a₁ ≠ 0 := by cases a₁ <;> norm_num [fair, ProbDist.bernoulli]
        have hw0 : (L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).pmf ((u, u₁, u₂), k₁, k₂) = 0 :=
          (mul_eq_zero.mp hwa.symm).resolve_right hfair_ne
        simp [hw0]
      · rw [hfib a₁ hz, hwa1 a₁, mul_right_comm]; rfl
    simp_rw [hterm, ← mul_sum, ProbDist.sum_one, mul_one]
    rfl
  have hrhs_eq : (wordLaw L.joint (fun ω (_ : Fin 1) => (L.k₂ ω 0 Fin.elim0 : Bool))
      (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω, (L.s ω 0).1))).bits -
      (∑ i, ((L.joint.map L.f₀).map eF₀).pmf i *
        shannonEntropy (condFiber L.joint (fun ω => ((L.k₂ ω 0 Fin.elim0 : Bool), eO₂ (obs₂ ω)))
          L.f₀ fb₂ (eF₀.symm i)).fst) -
      commonDebit ((L.joint.map (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω))).map (Fintype.equivFin _))
        (fun i =>
          let p := (Fintype.equivFin _).symm i
          splitOfKernel (fun a₂ => (L.pV₂ (p.1.1, p.1.2.1, p.1.2.2, p.2.2, fun _ => (a₂, p.2.1 0 Fin.elim0))).fst)) =
      cmi L.joint L.u₂ L.z₁ (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω)) -
      cmi L.joint L.v₂c (fun ω => (L.k₂ ω, L.z₂ ω)) (fun ω => (L.f₀ ω, L.k₁ ω, L.z₁ ω)) := by
    linarith [hbits, hfine_sum, hfine, hcoarse, hpartA, hpartB]
  exact hrhs_eq.symm

theorem llloy1_single (L : LlloyLaw general 1) : L.tests.single :=
  ⟨singleView₁ L, singleView₂ L,
    singleView₁_crib L, singleView₁_own L, singleView₁_loss L,
    singleView₂_crib L, singleView₂_own L, singleView₂_loss L⟩

/-- Theorem 3(a), inner Fano bound: every tuple (R₁, R₂, D₁, D₂) in L₁ on the binary
XOR-AND ISAC MAC satisfies R₁ ≤ h₂(min(1/2, 2 D₂)) and R₂ ≤ h₂(min(1/2, 2 D₁)). -/
theorem llloy_one_fano {x : Point} (hx : x ∈ llloyLevel general 1) :
    x.1 ≤ fano x.2.2.2 ∧ x.2.1 ≤ fano x.2.2.1 :=
  single_fano (llloyTests general) (by rintro _ ⟨L, rfl⟩; exact llloy1_single L) hx

/-- Theorem 3(a), inner maximum: (0, 0, 0, 0) ∈ L₁ and the maximum zero-distortion
sum rate in L₁ on the binary XOR-AND ISAC MAC is 0. -/
theorem llloy_one_max :
    IsGreatest { s : ℝ | ∃ r t, (r, t, 0, 0) ∈ llloyLevel general 1 ∧ s = r + t } 0 :=
  single_max (llloyTests general) (by rintro _ ⟨L, rfl⟩; exact llloy1_single L)
    echo_origin_mem_llloy

end Xor

open Lean in
run_cmd do
  for n in #[``Xor.llloy1_single, ``Xor.llloy_one_fano, ``Xor.llloy_one_max] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
