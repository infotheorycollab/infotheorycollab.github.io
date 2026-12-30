import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorPublicAux
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Known.Operational EntropyChain CondDist DialogueEnt GeneralChannel Dialogue Record Packing Strategy
open scoped Classical

namespace Xor

/-- In a nested product distribution `p × (q × (r × s))`, the last coordinate is independent
of any function of the first three coordinates. -/
theorem prod_right4_indep {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (p : ProbDist α) (q : ProbDist β) (r : ProbDist γ) (s : ProbDist δ)
    {ε : Type} [Fintype ε] (f : α × β × γ → ε) :
    (p.prod (q.prod (r.prod s))).map (fun w => (f (w.1, w.2.1, w.2.2.1), w.2.2.2)) =
      ((p.prod (q.prod (r.prod s))).map (fun w => f (w.1, w.2.1, w.2.2.1))).prod
        ((p.prod (q.prod (r.prod s))).map (fun w => w.2.2.2)) := by
  apply probDist_eq_of_pmf; rintro ⟨e, d⟩
  simp only [ProbDist.map, ProbDist.prod]
  have hs_marg : (∑ w : α × β × γ × δ,
      if w.2.2.2 = d then p.pmf w.1 * (q.pmf w.2.1 * (r.pmf w.2.2.1 * s.pmf w.2.2.2)) else 0) =
      s.pmf d := by
    rw [Fintype.sum_prod_type (α₁ := α)]
    simp_rw [Fintype.sum_prod_type (α₁ := β), Fintype.sum_prod_type (α₁ := γ)]
    have h1 : ∀ (a : α) (b : β) (c : γ),
        (∑ d' : δ, if d' = d then p.pmf a * (q.pmf b * (r.pmf c * s.pmf d')) else 0) =
        p.pmf a * (q.pmf b * (r.pmf c * s.pmf d)) := fun a b c => by
      rw [Finset.sum_eq_single d]
      · simp
      · intro d' _ hne; simp [hne]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [h1]
    have h2 : ∀ a b, ∑ c : γ, p.pmf a * (q.pmf b * (r.pmf c * s.pmf d)) =
        p.pmf a * (q.pmf b * ((∑ c : γ, r.pmf c) * s.pmf d)) := fun a b => by
      rw [sum_mul, mul_sum, mul_sum]
    simp_rw [h2, r.sum_one, one_mul]
    have h3 : ∀ a, ∑ b : β, p.pmf a * (q.pmf b * s.pmf d) =
        p.pmf a * ((∑ b : β, q.pmf b) * s.pmf d) := fun a => by
      rw [sum_mul, mul_sum]
    simp_rw [h3, q.sum_one, one_mul, ← sum_mul, p.sum_one, one_mul]
  rw [hs_marg]
  rw [Fintype.sum_prod_type (α₁ := α), Fintype.sum_prod_type (α₁ := α)]
  simp_rw [Fintype.sum_prod_type (α₁ := β), Fintype.sum_prod_type (α₁ := γ)]
  have hL : ∀ (a : α) (b : β) (c : γ),
      (∑ d' : δ, if (f (a, b, c), d') = (e, d) then
        p.pmf a * (q.pmf b * (r.pmf c * s.pmf d')) else 0) =
      (if f (a, b, c) = e then p.pmf a * (q.pmf b * r.pmf c) else 0) * s.pmf d := fun a b c => by
    rw [Finset.sum_eq_single d]
    · by_cases he : f (a, b, c) = e
      · simp only [he, ↓reduceIte]; ring
      · simp only [he, Prod.mk.injEq, false_and, ↓reduceIte, zero_mul]
    · intro d' _ hne; simp [hne]
    · intro h; exact absurd (mem_univ _) h
  have hR : ∀ (a : α) (b : β) (c : γ),
      (∑ d' : δ, if f (a, b, c) = e then
        p.pmf a * (q.pmf b * (r.pmf c * s.pmf d')) else 0) =
      if f (a, b, c) = e then p.pmf a * (q.pmf b * r.pmf c) else 0 := fun a b c => by
    by_cases he : f (a, b, c) = e
    · simp only [he, ↓reduceIte]
      calc
        _ = (p.pmf a * (q.pmf b * r.pmf c)) * ∑ d' : δ, s.pmf d' := by
          rw [mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [s.sum_one, mul_one]
    · simp [he]
  simp_rw [hL, hR, ← sum_mul]

/-- Dropping the independent last coordinate of `p × (q × (r × s))` from `condEnt`. -/
theorem condEnt_drop_prod_right4 {α β γ δ ε ζ : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    (p : ProbDist α) (q : ProbDist β) (r : ProbDist γ) (s : ProbDist δ)
    (g : α × β × γ → ε) (h : α × β × γ → ζ) :
    condEnt (p.prod (q.prod (r.prod s)))
      (fun w => g (w.1, w.2.1, w.2.2.1))
      (fun w => (h (w.1, w.2.1, w.2.2.1), w.2)) =
    condEnt (p.prod (q.prod (r.prod s)))
      (fun w => g (w.1, w.2.1, w.2.2.1))
      (fun w => (h (w.1, w.2.1, w.2.2.1), (w.2.1, w.2.2.1))) := by
  have hre : condEnt (p.prod (q.prod (r.prod s)))
      (fun w => g (w.1, w.2.1, w.2.2.1))
      (fun w => (h (w.1, w.2.1, w.2.2.1), w.2)) =
    condEnt (p.prod (q.prod (r.prod s)))
      (fun w => g (w.1, w.2.1, w.2.2.1))
      (fun w => ((h (w.1, w.2.1, w.2.2.1), (w.2.1, w.2.2.1)), w.2.2.2)) := by
    unfold condEnt
    have h1 := shannonEntropy_map_comp_inj (p.prod (q.prod (r.prod s)))
      (fun w => (g (w.1, w.2.1, w.2.2.1), (h (w.1, w.2.1, w.2.2.1), w.2)))
      (f := fun t => (t.1, ((t.2.1, (t.2.2.1, t.2.2.2.1)), t.2.2.2.2)))
      (fun a b heq => by
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.1 (Prod.ext heq.2.1.1 (Prod.ext heq.2.1.2.1 (Prod.ext heq.2.1.2.2 heq.2.2))))
    have h2 := shannonEntropy_map_comp_inj (p.prod (q.prod (r.prod s)))
      (fun w => (h (w.1, w.2.1, w.2.2.1), w.2))
      (f := fun t => ((t.1, (t.2.1, t.2.2.1)), t.2.2.2))
      (fun a b heq => by
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.1.1 (Prod.ext heq.1.2.1 (Prod.ext heq.1.2.2 heq.2)))
    rw [← h1, ← h2]; rfl
  rw [hre]
  apply condEnt_drop_indep
  exact prod_right4_indep p q r s (fun w => (g w, (h w, (w.2.1, w.2.2))))

/-- Dropping independent private table `tbl₂` from `condEnt` in the forward frame. -/
theorem frame_drop_tbl₂ {k : ℕ} (L : LlloyLaw general k)
    (f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
    {α : Type} [Fintype α]
    (g : Record (Strat general.Z₁ general.X₁ k) Bool k →
         Record (Strat general.Z₂ general.X₂ k) Bool k →
         Fin L.nV₁c × Fin L.nV₁p → α)
    {β : Type} [Fintype β]
    (h : Record (Strat general.Z₁ general.X₁ k) Bool k →
         Record (Strat general.Z₂ general.X₂ k) Bool k →
         Fin L.nV₁c × Fin L.nV₁p → β) :
    let P := xorCausalPair L f₀
    condEnt ((source fair k P.p).prod (source fair k P.q))
      (fun xy => g (xy.1.1, xy.1.2.1) (xy.2.1, xy.2.2.1)
        (xy.1.2.2 (xy.1.2.1, echo₁ xy.1.1 (xorFlow L f₀ xy.1.1 xy.2.1 xy.1.2.1 xy.2.2.1))))
      (fun xy => (h (xy.1.1, xy.1.2.1) (xy.2.1, xy.2.2.1)
        (xy.1.2.2 (xy.1.2.1, echo₁ xy.1.1 (xorFlow L f₀ xy.1.1 xy.2.1 xy.1.2.1 xy.2.2.1))),
        xy.2)) =
    condEnt ((source fair k P.p).prod (source fair k P.q))
      (fun xy => g (xy.1.1, xy.1.2.1) (xy.2.1, xy.2.2.1)
        (xy.1.2.2 (xy.1.2.1, echo₁ xy.1.1 (xorFlow L f₀ xy.1.1 xy.2.1 xy.1.2.1 xy.2.2.1))))
      (fun xy => (h (xy.1.1, xy.1.2.1) (xy.2.1, xy.2.2.1)
        (xy.1.2.2 (xy.1.2.1, echo₁ xy.1.1 (xorFlow L f₀ xy.1.1 xy.2.1 xy.1.2.1 xy.2.2.1))),
        (xy.2.1, xy.2.2.1))) := by
  intro P
  letI : DecidableEq (Strat general.Z₂ general.X₂ k × (Fin k → general.Z₂)) := Classical.decEq _
  exact condEnt_drop_prod_right4 (source fair k P.p) (Bridge.iidDist fair k) (L.pK₂ (f₀.1, f₀.2.2))
    (table (fun iy : Strat general.Z₂ general.X₂ k × (Fin k → general.Z₂) =>
      L.pV₂ (f₀.1, f₀.2.1, f₀.2.2, iy.1, iy.2)))
    (fun w => g (w.1.1, w.1.2.1) (w.2.1, w.2.2)
      (w.1.2.2 (w.1.2.1, echo₁ w.1.1 (xorFlow L f₀ w.1.1 w.2.1 w.1.2.1 w.2.2))))
    (fun w => h (w.1.1, w.1.2.1) (w.2.1, w.2.2)
      (w.1.2.2 (w.1.2.1, echo₁ w.1.1 (xorFlow L f₀ w.1.1 w.2.1 w.1.2.1 w.2.2))))

/-- Dropping independent private table `tbl₁` from `condEnt` in the mirror frame. -/
theorem frame_drop_tbl₁ {k : ℕ} (L : LlloyLaw general k)
    (f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
    {α : Type} [Fintype α]
    (g : Record (Strat general.Z₁ general.X₁ k) Bool k →
         Record (Strat general.Z₂ general.X₂ k) Bool k →
         Fin L.nV₂c × Fin L.nV₂p → α)
    {β : Type} [Fintype β]
    (h : Record (Strat general.Z₁ general.X₁ k) Bool k →
         Record (Strat general.Z₂ general.X₂ k) Bool k →
         Fin L.nV₂c × Fin L.nV₂p → β) :
    let P := xorCausalPair L f₀
    condEnt ((source fair k P.q).prod (source fair k P.p))
      (fun yx => g (yx.2.1, yx.2.2.1) (yx.1.1, yx.1.2.1)
        (yx.1.2.2 (yx.1.2.1, echo₂ yx.1.1 (xorFlow L f₀ yx.2.1 yx.1.1 yx.2.2.1 yx.1.2.1))))
      (fun yx => (h (yx.2.1, yx.2.2.1) (yx.1.1, yx.1.2.1)
        (yx.1.2.2 (yx.1.2.1, echo₂ yx.1.1 (xorFlow L f₀ yx.2.1 yx.1.1 yx.2.2.1 yx.1.2.1))),
        yx.2)) =
    condEnt ((source fair k P.q).prod (source fair k P.p))
      (fun yx => g (yx.2.1, yx.2.2.1) (yx.1.1, yx.1.2.1)
        (yx.1.2.2 (yx.1.2.1, echo₂ yx.1.1 (xorFlow L f₀ yx.2.1 yx.1.1 yx.2.2.1 yx.1.2.1))))
      (fun yx => (h (yx.2.1, yx.2.2.1) (yx.1.1, yx.1.2.1)
        (yx.1.2.2 (yx.1.2.1, echo₂ yx.1.1 (xorFlow L f₀ yx.2.1 yx.1.1 yx.2.2.1 yx.1.2.1))),
        (yx.2.1, yx.2.2.1))) := by
  intro P
  letI : DecidableEq (Strat general.Z₁ general.X₁ k × (Fin k → general.Z₁)) := Classical.decEq _
  exact condEnt_drop_prod_right4 (source fair k P.q) (Bridge.iidDist fair k) (L.pK₁ (f₀.1, f₀.2.1))
    (table (fun ix : Strat general.Z₁ general.X₁ k × (Fin k → general.Z₁) =>
      L.pV₁ (f₀.1, f₀.2.1, f₀.2.2, ix.1, ix.2)))
    (fun w => g (w.2.1, w.2.2) (w.1.1, w.1.2.1)
      (w.1.2.2 (w.1.2.1, echo₂ w.1.1 (xorFlow L f₀ w.2.1 w.1.1 w.2.2 w.1.2.1))))
    (fun w => h (w.2.1, w.2.2) (w.1.1, w.1.2.1)
      (w.1.2.2 (w.1.2.1, echo₂ w.1.1 (xorFlow L f₀ w.2.1 w.1.1 w.2.2 w.1.2.1))))

private theorem xorCausalPair_tree_label {k : ℕ} (L : LlloyLaw general k)
    (f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
    (x : Record (xorCausalPair L f₀).M Bool k) (y : Record (xorCausalPair L f₀).N Bool k) :
    ((xorCausalPair L f₀).duplex.tree k []).label x y =
      let h := xorFlow L f₀ x.1 y.1 x.2.1 y.2.1
      (h, (x.2.2 (x.2.1, echo₁ x.1 h)).1, (y.2.2 (y.2.1, echo₂ y.1 h)).1) := by
  rw [Duplex.transcript]
  simp only [List.append_nil, CausalPair.duplex, xorCausalPair, xorFlow, Prod.map, id]

theorem publicTestsOfLlloy_own₁ {k : ℕ} (L : LlloyLaw general k) :
    (publicTestsOfLlloy L).test.own₁ = L.tests.own₁ := by
  letI : Nonempty L.Sample := llloy_sample_nonempty L
  let ω₀ := Classical.arbitrary L.Sample
  dsimp only [PublicTests.test, publicTestsOfLlloy, LlloyLaw.tests]
  congr 1
  refine (sum_map_equivFin (L.joint.map L.f₀) (fun f₀ =>
    let F := (xorCausalPair L f₀).frame
      (fun r out rec => L.est₁ rec.2.1 f₀.2.2 (echo₁ rec.1 out.1) out.2.2 r)
      (fun r out rec => L.est₂ rec.2.1 f₀.2.1 (echo₂ rec.1 out.1) out.2.1 r)
    let proj := (xorCausalPair L f₀).project
      (fun r out rec => L.est₁ rec.2.1 f₀.2.2 (echo₁ rec.1 out.1) out.2.2 r)
      (fun r out rec => L.est₂ rec.2.1 f₀.2.1 (echo₂ rec.1 out.1) out.2.1 r)
      (fun out rec₂ a₁ => (rec₂.2.1, (outY k out.1, fun r => (a₁ r, rec₂.1 r)), out.2.1, out.2.2,
        (rec₂.2.2 (rec₂.2.1, echo₂ rec₂.1 out.1)).2))
      (fun out rec₁ a₂ => (rec₁.2.1, (outY k out.1, fun r => (rec₁.1 r, a₂ r)), out.2.1, out.2.2,
        (rec₁.2.2 (rec₁.2.1, echo₁ rec₁.1 out.1)).2))
    mutualInfo (F.law₁ proj.f proj.v))).trans ?_
  rw [cmi_eq_avg L.joint L.k₁ (fun ω => (L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₂p ω)) L.f₀
    (diracDist (L.k₁ ω₀, (L.k₂ ω₀, L.yCSI ω₀, L.v₁c ω₀, L.v₂c ω₀, L.v₂p ω₀)))]
  refine Finset.sum_congr rfl fun f₀ _ => ?_
  by_cases hpf : (L.joint.map L.f₀).pmf f₀ = 0
  · simp [hpf]
  · congr 2
    have hfm := frame_map_eq_condFiber L f₀ hpf
      (diracDist (L.k₁ ω₀, (L.k₂ ω₀, L.yCSI ω₀, L.v₁c ω₀, L.v₂c ω₀, L.v₂p ω₀)))
      (fun x y v =>
        let h := xorFlow L f₀ x.1 y.1 x.2 y.2
        (x.2, (y.2, (outY k h, fun r => (x.1 r, y.1 r)), v.1.1, v.2.1, v.2.2)))
      (fun ω => (L.k₁ ω, (L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₂p ω)))
      (fun ω hp hf => by
        subst hf
        obtain ⟨hy, _, _⟩ := llloy_pos_traj hp
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Prod.ext hy ?_) rfl))
        funext r; exact Prod.ext rfl rfl)
    dsimp only [Frame.law₁, Frame.recv₁, Frame.left, Frame.right, CausalPair.frame,
      CausalPair.project]
    simp_rw [xorCausalPair_tree_label]
    exact congrArg mutualInfo hfm

theorem publicTestsOfLlloy_own₂ {k : ℕ} (L : LlloyLaw general k) :
    (publicTestsOfLlloy L).test.own₂ = L.tests.own₂ := by
  letI : Nonempty L.Sample := llloy_sample_nonempty L
  let ω₀ := Classical.arbitrary L.Sample
  dsimp only [PublicTests.test, publicTestsOfLlloy, LlloyLaw.tests]
  congr 1
  refine (sum_map_equivFin (L.joint.map L.f₀) (fun f₀ =>
    let F := (xorCausalPair L f₀).frame
      (fun r out rec => L.est₁ rec.2.1 f₀.2.2 (echo₁ rec.1 out.1) out.2.2 r)
      (fun r out rec => L.est₂ rec.2.1 f₀.2.1 (echo₂ rec.1 out.1) out.2.1 r)
    let proj := (xorCausalPair L f₀).project
      (fun r out rec => L.est₁ rec.2.1 f₀.2.2 (echo₁ rec.1 out.1) out.2.2 r)
      (fun r out rec => L.est₂ rec.2.1 f₀.2.1 (echo₂ rec.1 out.1) out.2.1 r)
      (fun out rec₂ a₁ => (rec₂.2.1, (outY k out.1, fun r => (a₁ r, rec₂.1 r)), out.2.1, out.2.2,
        (rec₂.2.2 (rec₂.2.1, echo₂ rec₂.1 out.1)).2))
      (fun out rec₁ a₂ => (rec₁.2.1, (outY k out.1, fun r => (rec₁.1 r, a₂ r)), out.2.1, out.2.2,
        (rec₁.2.2 (rec₁.2.1, echo₁ rec₁.1 out.1)).2))
    mutualInfo (F.law₂ proj.g proj.w))).trans ?_
  rw [cmi_eq_avg L.joint L.k₂ (fun ω => (L.k₁ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₁p ω)) L.f₀
    (diracDist (L.k₂ ω₀, (L.k₁ ω₀, L.yCSI ω₀, L.v₁c ω₀, L.v₂c ω₀, L.v₁p ω₀)))]
  refine Finset.sum_congr rfl fun f₀ _ => ?_
  by_cases hpf : (L.joint.map L.f₀).pmf f₀ = 0
  · simp [hpf]
  · congr 2
    have hfm := frame_map_eq_condFiber L f₀ hpf
      (diracDist (L.k₂ ω₀, (L.k₁ ω₀, L.yCSI ω₀, L.v₁c ω₀, L.v₂c ω₀, L.v₁p ω₀)))
      (fun x y v =>
        let h := xorFlow L f₀ x.1 y.1 x.2 y.2
        (y.2, (x.2, (outY k h, fun r => (x.1 r, y.1 r)), v.1.1, v.2.1, v.1.2)))
      (fun ω => (L.k₂ ω, (L.k₁ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₁p ω)))
      (fun ω hp hf => by
        subst hf
        obtain ⟨hy, _, _⟩ := llloy_pos_traj hp
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Prod.ext hy ?_) rfl))
        funext r; exact Prod.ext rfl rfl)
    dsimp only [Frame.law₂, Frame.recv₂, Frame.left, Frame.right, CausalPair.frame,
      CausalPair.project]
    simp_rw [xorCausalPair_tree_label]
    exact congrArg mutualInfo hfm

private theorem div_sum_average {α β : Type} [Fintype α] [Fintype β] {k : ℕ}
    (p : ProbDist α) (q : ProbDist β) (f : Fin k → α → β → ℝ) :
    (∑ r : Fin k, average p q (f r)) / (k : ℝ) =
      average p q (fun x y => (∑ r : Fin k, f r x y) / (k : ℝ)) := by
  unfold average
  symm
  have h1 : ∀ x y, p.pmf x * (q.pmf y * ((∑ r : Fin k, f r x y) / (k : ℝ))) =
      (∑ r : Fin k, p.pmf x * (q.pmf y * f r x y)) / (k : ℝ) := by
    intro x y; rw [← mul_div_assoc, ← mul_div_assoc, Finset.mul_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum, h1, ← Finset.sum_div]
  congr 1
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]

theorem publicTestsOfLlloy_loss₁ {k : ℕ} (L : LlloyLaw general k) :
    (publicTestsOfLlloy L).test.loss₁ = L.tests.loss₁ := by
  dsimp only [PublicTests.test, publicTestsOfLlloy, LlloyLaw.tests]
  refine (sum_map_equivFin (L.joint.map L.f₀) (fun f₀ =>
    ((xorCausalPair L f₀).frame
      (fun r out rec => L.est₁ rec.2.1 f₀.2.2 (echo₁ rec.1 out.1) out.2.2 r)
      (fun r out rec => L.est₂ rec.2.1 f₀.2.1 (echo₂ rec.1 out.1) out.2.1 r)).loss₁)).trans ?_
  have hterm : ∀ f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂,
      (L.joint.map L.f₀).pmf f₀ * ((xorCausalPair L f₀).frame
        (fun r out rec => L.est₁ rec.2.1 f₀.2.2 (echo₁ rec.1 out.1) out.2.2 r)
        (fun r out rec => L.est₂ rec.2.1 f₀.2.1 (echo₂ rec.1 out.1) out.2.1 r)).loss₁ =
      ∑ ω : L.Sample, if L.f₀ ω = f₀ then
        L.joint.pmf ω * ((∑ i : Fin k, general.d₁ (L.s ω i) (L.est₁ (L.k₁ ω) (L.u₂ ω) (L.z₁ ω) (L.v₂c ω) i)) / (k : ℝ))
      else 0 := by
    intro f₀
    have hfe := frame_expect_eq_cond L f₀ (fun x y v =>
      (∑ r : Fin k, andLoss (x.1 r) (y.1 r)
        (L.est₁ x.2 f₀.2.2 (echo₁ x.1 (xorFlow L f₀ x.1 y.1 x.2 y.2)) v.2.1 r)) / (k : ℝ))
    have hlhs : ((xorCausalPair L f₀).frame
        (fun r out rec => L.est₁ rec.2.1 f₀.2.2 (echo₁ rec.1 out.1) out.2.2 r)
        (fun r out rec => L.est₂ rec.2.1 f₀.2.1 (echo₂ rec.1 out.1) out.2.1 r)).loss₁ =
        average (source fair k (xorCausalPair L f₀).p) (source fair k (xorCausalPair L f₀).q) (fun x y =>
          let h := xorFlow L f₀ x.1 y.1 x.2.1 y.2.1
          (∑ r : Fin k, andLoss (x.1 r) (y.1 r)
            (L.est₁ x.2.1 f₀.2.2 (echo₁ x.1 h) (y.2.2 (y.2.1, echo₂ y.1 h)).1 r)) / (k : ℝ)) := by
      dsimp only [Frame.loss₁, Frame.left, Frame.right, CausalPair.frame]
      simp_rw [xorCausalPair_tree_label]
      apply div_sum_average
    rw [hlhs, hfe]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hf : L.f₀ ω = f₀
    · rw [ite_eq_left_iff.mpr (fun h => absurd hf h), ite_eq_left_iff.mpr (fun h => absurd hf h)]
      by_cases hp : L.joint.pmf ω = 0
      · simp [hp]
      · have hz1 := (llloy_pos_traj hp).2.1
        rw [hf] at hz1
        have hu2 : L.u₂ ω = f₀.2.2 := by rw [← hf]; rfl
        rw [hz1, hu2]; rfl
    · simp [hf]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (L.f₀ ω)]
  · simp
  · intro f₀ _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (mem_univ _) h

theorem publicTestsOfLlloy_loss₂ {k : ℕ} (L : LlloyLaw general k) :
    (publicTestsOfLlloy L).test.loss₂ = L.tests.loss₂ := by
  dsimp only [PublicTests.test, publicTestsOfLlloy, LlloyLaw.tests]
  refine (sum_map_equivFin (L.joint.map L.f₀) (fun f₀ =>
    ((xorCausalPair L f₀).frame
      (fun r out rec => L.est₁ rec.2.1 f₀.2.2 (echo₁ rec.1 out.1) out.2.2 r)
      (fun r out rec => L.est₂ rec.2.1 f₀.2.1 (echo₂ rec.1 out.1) out.2.1 r)).loss₂)).trans ?_
  have hterm : ∀ f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂,
      (L.joint.map L.f₀).pmf f₀ * ((xorCausalPair L f₀).frame
        (fun r out rec => L.est₁ rec.2.1 f₀.2.2 (echo₁ rec.1 out.1) out.2.2 r)
        (fun r out rec => L.est₂ rec.2.1 f₀.2.1 (echo₂ rec.1 out.1) out.2.1 r)).loss₂ =
      ∑ ω : L.Sample, if L.f₀ ω = f₀ then
        L.joint.pmf ω * ((∑ i : Fin k, general.d₂ (L.s ω i) (L.est₂ (L.k₂ ω) (L.u₁ ω) (L.z₂ ω) (L.v₁c ω) i)) / (k : ℝ))
      else 0 := by
    intro f₀
    have hfe := frame_expect_eq_cond L f₀ (fun x y v =>
      (∑ r : Fin k, andLoss (y.1 r) (x.1 r)
        (L.est₂ y.2 f₀.2.1 (echo₂ y.1 (xorFlow L f₀ x.1 y.1 x.2 y.2)) v.1.1 r)) / (k : ℝ))
    have hlhs : ((xorCausalPair L f₀).frame
        (fun r out rec => L.est₁ rec.2.1 f₀.2.2 (echo₁ rec.1 out.1) out.2.2 r)
        (fun r out rec => L.est₂ rec.2.1 f₀.2.1 (echo₂ rec.1 out.1) out.2.1 r)).loss₂ =
        average (source fair k (xorCausalPair L f₀).p) (source fair k (xorCausalPair L f₀).q) (fun x y =>
          let h := xorFlow L f₀ x.1 y.1 x.2.1 y.2.1
          (∑ r : Fin k, andLoss (y.1 r) (x.1 r)
            (L.est₂ y.2.1 f₀.2.1 (echo₂ y.1 h) (x.2.2 (x.2.1, echo₁ x.1 h)).1 r)) / (k : ℝ)) := by
      dsimp only [Frame.loss₂, Frame.left, Frame.right, CausalPair.frame]
      simp_rw [xorCausalPair_tree_label]
      apply div_sum_average
    rw [hlhs, hfe]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hf : L.f₀ ω = f₀
    · rw [ite_eq_left_iff.mpr (fun h => absurd hf h), ite_eq_left_iff.mpr (fun h => absurd hf h)]
      by_cases hp : L.joint.pmf ω = 0
      · simp [hp]
      · have hz2 := (llloy_pos_traj hp).2.2
        rw [hf] at hz2
        have hu1 : L.u₁ ω = f₀.2.1 := by rw [← hf]; rfl
        rw [hz2, hu1]; rfl
    · simp [hf]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (L.f₀ ω)]
  · simp
  · intro f₀ _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (mem_univ _) h

theorem publicTestsOfLlloy_outputRoom {k : ℕ} (L : LlloyLaw general k) :
    (publicTestsOfLlloy L).test.outputRoom = L.tests.outputRoom := by
  dsimp only [PublicTests.test, publicTestsOfLlloy, LlloyLaw.tests]
  have hwb : (wordLaw L.joint L.y L.s).bits = condEnt L.joint L.y L.s := wordLaw_bits L.joint L.y L.s
  have hmi : mi L.joint (fun ω => (L.k₁ ω, L.k₂ ω)) L.yCSI = condEnt L.joint L.y L.s :=
    llloy_mi_output_eq_condEnt L
  linarith

end Xor

-- Standard-axiom guard
open Lean in
run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for decl in [
    `InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor.prod_right4_indep,
    `InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor.frame_drop_tbl₂,
    `InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor.frame_drop_tbl₁,
    `InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor.publicTestsOfLlloy_own₁,
    `InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor.publicTestsOfLlloy_own₂,
    `InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor.publicTestsOfLlloy_loss₁,
    `InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor.publicTestsOfLlloy_loss₂,
    `InfoTheory.PaperProofs.IsacMacPartialCribbing.Xor.publicTestsOfLlloy_outputRoom
  ] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      if ax ∉ allowed then
        throwError "{decl} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
