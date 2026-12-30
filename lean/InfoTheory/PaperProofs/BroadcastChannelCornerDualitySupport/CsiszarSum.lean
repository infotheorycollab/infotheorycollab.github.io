import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.MartonCornerHelpers
import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.Secrecy
import InfoTheory.Bridge.MethodOfTypes

/-!
# Csiszár-Sum Difference Identity

Helper module for Theorem 5(a) (`k_degraded_outer_bound`), proving the Csiszár-sum difference
identity:
`I(M; Y^n) - I(M; J^n) = ∑_i [I(M; Y_i | Y_{>i}, J_{<i}) - I(M; J_i | Y_{>i}, J_{<i})]`.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.BroadcastChannel

/-- Map-equiv invariance without unfolding `ProbDist.map` or `Fintype` instances. -/
private lemma shannonEntropy_map_equiv_comp {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (P : ProbDist Ω) (e : A ≃ B) (f : Ω → A) (g : Ω → B) (h : ∀ ω, e (f ω) = g ω) :
    shannonEntropy (P.map f) = shannonEntropy (P.map g) := by
  have hfg : (⇑e ∘ f) = g := funext h
  rw [← shannonEntropy_map_equiv e, map_comp_eq, hfg]

private lemma condDist_map_snd {M Z γ : Type*} [Fintype M] [Fintype Z] [Fintype γ]
    (P : ProbDist (M × Z)) (f : Z → γ) (Q : ProbDist (M × γ))
    (hQ : Q = P.map fun t => (t.1, f t.2)) (m : M)
    (hm : 0 < P.fst.pmf m) (hmf : 0 < Q.fst.pmf m) :
    condDist Q m hmf = (condDist P m hm).map f := by
  subst hQ
  have hff : (P.map fun t => (t.1, f t.2)).fst = P.fst := by
    rw [probDist_fst_eq_map, probDist_fst_eq_map, map_comp_eq]; rfl
  refine probDist_eq_of_toVec ?_; funext c
  simp only [toVec, condDist, hff]
  simp only [ProbDist.map]
  rw [Finset.sum_div, Fintype.sum_prod_type, Finset.sum_eq_single m]
  · refine Finset.sum_congr rfl fun z _ => by by_cases hc : f z = c <;> simp [hc]
  · intro m' _ hm'; refine Finset.sum_eq_zero fun z _ => by simp [hm']
  · simp

/-- Conditioning a conditional mutual information on the first coordinate `M`:
`I(fA(Z); fB(Z) | M, fC(Z)) = ∑ m, P(m) * I(fA(Z); fB(Z) | fC(Z))_{P|m}`. -/
private lemma cmi_cond_on_fst {M Z A B C : Type*}
    [Fintype M] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]
    (P : ProbDist (M × Z)) (fA : Z → A) (fB : Z → B) (fC : Z → C) :
    condMutualInfo (P.map fun t => (fA t.2, fB t.2, (t.1, fC t.2))) =
      ∑ m : M, if hm : 0 < P.fst.pmf m then
        P.fst.pmf m * condMutualInfo ((condDist P m hm).map fun z => (fA z, fB z, fC z))
      else 0 := by
  classical
  let Q1 := P.map fun t => (t.1, (fA t.2, fC t.2))
  let Q2 := P.map fun t => (t.1, (fB t.2, fC t.2))
  let Q3 := P.map fun t => (t.1, (fA t.2, fB t.2, fC t.2))
  let Q4 := P.map fun t => (t.1, fC t.2)
  have hf1 : Q1.fst = P.fst := by rw [probDist_fst_eq_map, probDist_fst_eq_map]; dsimp only [Q1]; rw [map_comp_eq]; rfl
  have hf2 : Q2.fst = P.fst := by rw [probDist_fst_eq_map, probDist_fst_eq_map]; dsimp only [Q2]; rw [map_comp_eq]; rfl
  have hf3 : Q3.fst = P.fst := by rw [probDist_fst_eq_map, probDist_fst_eq_map]; dsimp only [Q3]; rw [map_comp_eq]; rfl
  have hf4 : Q4.fst = P.fst := by rw [probDist_fst_eq_map, probDist_fst_eq_map]; dsimp only [Q4]; rw [map_comp_eq]; rfl
  have hlhs : condMutualInfo (P.map fun t => (fA t.2, fB t.2, (t.1, fC t.2))) =
      condEntropy (Q1.map Prod.swap) + condEntropy (Q2.map Prod.swap) -
      condEntropy (Q3.map Prod.swap) - condEntropy (Q4.map Prod.swap) := by
    unfold condMutualInfo condEntropy Q1 Q2 Q3 Q4
    simp only [probDist_snd_eq_map, map_comp_eq, Function.comp_def, Prod.swap]
    have e1 : shannonEntropy (P.map fun t => (fA t.2, t.1, fC t.2)) =
        shannonEntropy (P.map fun t => ((fA t.2, fC t.2), t.1)) := by
      let e : A × M × C ≃ (A × C) × M :=
        { toFun := fun s => ((s.1, s.2.2), s.2.1), invFun := fun s => (s.1.1, s.2, s.1.2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    have e2 : shannonEntropy (P.map fun t => (fB t.2, t.1, fC t.2)) =
        shannonEntropy (P.map fun t => ((fB t.2, fC t.2), t.1)) := by
      let e : B × M × C ≃ (B × C) × M :=
        { toFun := fun s => ((s.1, s.2.2), s.2.1), invFun := fun s => (s.1.1, s.2, s.1.2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    have e3 : shannonEntropy (P.map fun t => (fA t.2, fB t.2, t.1, fC t.2)) =
        shannonEntropy (P.map fun t => ((fA t.2, fB t.2, fC t.2), t.1)) := by
      let e : A × B × M × C ≃ (A × B × C) × M :=
        { toFun := fun s => ((s.1, s.2.1, s.2.2.2), s.2.2.1), invFun := fun s => (s.1.1, s.1.2.1, s.2, s.1.2.2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
    have e4 : shannonEntropy (P.map fun t => (t.1, fC t.2)) =
        shannonEntropy (P.map fun t => (fC t.2, t.1)) := by
      rw [← shannonEntropy_swap, map_comp_eq]; rfl
    rw [e1, e2, e3, e4]; ring
  rw [hlhs, condEntropy_eq_sum_condDist Q1, condEntropy_eq_sum_condDist Q2,
      condEntropy_eq_sum_condDist Q3, condEntropy_eq_sum_condDist Q4,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : 0 < P.fst.pmf m
  · have hm1 : 0 < Q1.fst.pmf m := hf1 ▸ hm
    have hm2 : 0 < Q2.fst.pmf m := hf2 ▸ hm
    have hm3 : 0 < Q3.fst.pmf m := hf3 ▸ hm
    have hm4 : 0 < Q4.fst.pmf m := hf4 ▸ hm
    rw [dite_eq_left hm, dite_eq_left hm1, dite_eq_left hm2, dite_eq_left hm3, dite_eq_left hm4,
        hf1, hf2, hf3, hf4]
    have hcd1 : condDist Q1 m hm1 = (condDist P m hm).map (fun z => (fA z, fC z)) :=
      condDist_map_snd P (fun z => (fA z, fC z)) Q1 rfl m hm hm1
    have hcd2 : condDist Q2 m hm2 = (condDist P m hm).map (fun z => (fB z, fC z)) :=
      condDist_map_snd P (fun z => (fB z, fC z)) Q2 rfl m hm hm2
    have hcd3 : condDist Q3 m hm3 = (condDist P m hm).map (fun z => (fA z, fB z, fC z)) :=
      condDist_map_snd P (fun z => (fA z, fB z, fC z)) Q3 rfl m hm hm3
    have hcd4 : condDist Q4 m hm4 = (condDist P m hm).map fC :=
      condDist_map_snd P fC Q4 rfl m hm hm4
    rw [hcd1, hcd2, hcd3, hcd4]
    unfold condMutualInfo; simp only [map_comp_eq, Function.comp_def]; ring
  · have hm1 : ¬ 0 < Q1.fst.pmf m := fun h => hm (hf1 ▸ h)
    have hm2 : ¬ 0 < Q2.fst.pmf m := fun h => hm (hf2 ▸ h)
    have hm3 : ¬ 0 < Q3.fst.pmf m := fun h => hm (hf3 ▸ h)
    have hm4 : ¬ 0 < Q4.fst.pmf m := fun h => hm (hf4 ▸ h)
    rw [dite_eq_right hm, dite_eq_right hm1, dite_eq_right hm2, dite_eq_right hm3, dite_eq_right hm4]
    ring

/-- Forward chain rule for mutual information: `I(M; J^n) = ∑_i I(M; J_i | J_{<i})`. -/
private lemma mi_pi_fwd_chain {M β : Type*} [Fintype M] [Fintype β] {n : ℕ}
    (Q : ProbDist (M × (Fin n → β))) :
    mutualInfo Q = ∑ i : Fin n, condMutualInfo (Q.map fun t => (t.1, t.2 i, prefixVec i t.2)) := by
  have h1 : mutualInfo Q = shannonEntropy (Q.map fun t => t.2) - condEntropy (Q.map fun t => (t.2, t.1)) := by
    unfold mutualInfo condEntropy
    have hs : Q.snd = Q.map fun t => t.2 := probDist_snd_eq_map Q
    have hsw : shannonEntropy (Q.map fun t => (t.2, t.1)) = shannonEntropy Q := by
      have h : Q.map (fun t => (t.2, t.1)) = Q.map Prod.swap := rfl
      rw [h, shannonEntropy_swap]
    have hf : (Q.map fun t => (t.2, t.1)).snd = Q.fst := by
      rw [probDist_snd_eq_map, probDist_fst_eq_map, map_comp_eq]; rfl
    rw [hs, hsw, hf]; ring
  rw [h1]
  have hH1 := condEntropy_pi_chain_rule Q (fun t => t.2) (fun _ => ())
  have hH2 := condEntropy_pi_chain_rule Q (fun t => t.2) (fun t => t.1)
  have hH1_lhs : condEntropy (Q.map fun t => (t.2, ())) = shannonEntropy (Q.map fun t => t.2) := by
    unfold condEntropy
    have h1' : shannonEntropy (Q.map fun t => (t.2, ())) = shannonEntropy (Q.map fun t => t.2) := by
      have hmap : Q.map (fun t => (t.2, ())) = (Q.map fun t => t.2).map (fun x => (x, ())) := by
        rw [map_comp_eq]; rfl
      rw [hmap, shannonEntropy_map_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    have h2' : shannonEntropy ((Q.map fun t => (t.2, ())).snd) = 0 := by
      unfold shannonEntropy
      have h1u : ((Q.map fun t => (t.2, ())).snd).pmf () = 1 := by
        have hs := ((Q.map fun t => (t.2, ())).snd).sum_one; simpa using hs
      simp [h1u, negPLogP, log2]
    linarith
  rw [← hH1_lhs, hH1, hH2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold condEntropy condMutualInfo
  simp only [probDist_snd_eq_map, map_comp_eq, Function.comp_def]
  have hv_eq : ∀ t : M × (Fin n → β), vecTake i.1 i.2.le t.2 = prefixVec i t.2 := fun _ => rfl
  simp_rw [hv_eq]
  have e1 : shannonEntropy (Q.map fun t => (t.2 i, (), prefixVec i t.2)) =
      shannonEntropy (Q.map fun t => (t.2 i, prefixVec i t.2)) := by
    have hm : Q.map (fun t => (t.2 i, (), prefixVec i t.2)) =
        (Q.map fun t => (t.2 i, prefixVec i t.2)).map (fun s => (s.1, (), s.2)) := by rw [map_comp_eq]; rfl
    rw [hm, shannonEntropy_map_of_injective _ (fun a b h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)]
  have e2 : shannonEntropy (Q.map fun t => ((), prefixVec i t.2)) =
      shannonEntropy (Q.map fun t => prefixVec i t.2) := by
    have hm : Q.map (fun t => ((), prefixVec i t.2)) =
        (Q.map fun t => prefixVec i t.2).map (fun s => ((), s)) := by rw [map_comp_eq]; rfl
    rw [hm, shannonEntropy_map_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
  have e3 : shannonEntropy (Q.map fun t => (t.2 i, t.1, prefixVec i t.2)) =
      shannonEntropy (Q.map fun t => (t.1, t.2 i, prefixVec i t.2)) := by
    let e : β × M × (Fin i.1 → β) ≃ M × β × (Fin i.1 → β) :=
      { toFun := fun s => (s.2.1, s.1, s.2.2), invFun := fun s => (s.2.1, s.1, s.2.2),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← shannonEntropy_map_equiv e, map_comp_eq]; rfl
  rw [e1, e2, e3]; ring

/-- Backward chain rule for mutual information: `I(M; Y^n) = ∑_i I(M; Y_i | Y_{>i})`. -/
private lemma mi_pi_bwd_chain {M α : Type*} [Fintype M] [Fintype α] {n : ℕ}
    (Q : ProbDist (M × (Fin n → α))) :
    mutualInfo Q = ∑ i : Fin n, condMutualInfo (Q.map fun t => (t.1, t.2 i, suffixVec i t.2)) := by
  let rev : (Fin n → α) ≃ (Fin n → α) :=
    { toFun := fun y j => y j.rev, invFun := fun y j => y j.rev,
      left_inv := fun y => funext fun j => by simp,
      right_inv := fun y => funext fun j => by simp }
  let Qrev : ProbDist (M × (Fin n → α)) := Q.map fun t => (t.1, rev t.2)
  have hmi_rev : mutualInfo Q = mutualInfo Qrev := by
    unfold mutualInfo
    have h1 : Qrev.fst = Q.fst := by rw [probDist_fst_eq_map, probDist_fst_eq_map]; dsimp only [Qrev]; rw [map_comp_eq]; rfl
    have h2 : shannonEntropy Qrev.snd = shannonEntropy Q.snd := by
      have hm : Qrev.snd = Q.snd.map rev := by
        rw [probDist_snd_eq_map, probDist_snd_eq_map]; dsimp only [Qrev]; rw [map_comp_eq, map_comp_eq]; rfl
      rw [hm, shannonEntropy_map_equiv rev]
    have h3 : shannonEntropy Qrev = shannonEntropy Q := by
      let e : M × (Fin n → α) ≃ M × (Fin n → α) := Equiv.prodCongr (Equiv.refl M) rev
      have hm : Qrev = Q.map e := rfl
      rw [hm, shannonEntropy_map_equiv e]
    rw [h1, h2, h3]
  rw [hmi_rev, mi_pi_fwd_chain Qrev]
  refine Finset.sum_nbij Fin.rev (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.rev_injective h) (fun i _ => ⟨i.rev, Finset.mem_univ _, Fin.rev_rev i⟩) fun j _ => ?_
  let i := j.rev
  have hlen : j.1 = n - 1 - i.1 := by simp [i, Fin.rev]; omega
  let esuf : (Fin j.1 → α) ≃ (Fin (n - 1 - i.1) → α) :=
    { toFun := fun v k => v ⟨j.1 - 1 - k.1, by omega⟩
      invFun := fun v k => v ⟨j.1 - 1 - k.1, by omega⟩
      left_inv := fun v => funext fun k => by dsimp only; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun v => funext fun k => by dsimp only; congr 1; apply Fin.ext; dsimp only; omega }
  have hesuf : ∀ y : Fin n → α, esuf (prefixVec j (rev y)) = suffixVec i y := fun y => by
    funext k; simp only [esuf, prefixVec, rev, suffixVec, Equiv.coe_fn_mk]
    congr 1; apply Fin.ext; simp only [Fin.val_rev, i]; omega
  dsimp only [Qrev]; rw [map_comp_eq]
  unfold condMutualInfo
  simp only [map_comp_eq, Function.comp_def]
  have hyi : ∀ t : M × (Fin n → α), rev t.2 j = t.2 i := fun _ => rfl
  simp_rw [hyi]
  have e1 : shannonEntropy (Q.map fun t => (t.1, prefixVec j (rev t.2))) =
      shannonEntropy (Q.map fun t => (t.1, suffixVec i t.2)) := by
    let e := Equiv.prodCongr (Equiv.refl M) esuf
    have hm : Q.map (fun t => (t.1, suffixVec i t.2)) = (Q.map fun t => (t.1, prefixVec j (rev t.2))).map e := by
      rw [map_comp_eq]; congr 1; funext t; simp [e, hesuf]
    rw [hm, shannonEntropy_map_equiv e]
  have e2 : shannonEntropy (Q.map fun t => (t.2 i, prefixVec j (rev t.2))) =
      shannonEntropy (Q.map fun t => (t.2 i, suffixVec i t.2)) := by
    let e := Equiv.prodCongr (Equiv.refl α) esuf
    have hm : Q.map (fun t => (t.2 i, suffixVec i t.2)) = (Q.map fun t => (t.2 i, prefixVec j (rev t.2))).map e := by
      rw [map_comp_eq]; congr 1; funext t; simp [e, hesuf]
    rw [hm, shannonEntropy_map_equiv e]
  have e3 : shannonEntropy (Q.map fun t => (t.1, t.2 i, prefixVec j (rev t.2))) =
      shannonEntropy (Q.map fun t => (t.1, t.2 i, suffixVec i t.2)) := by
    let e := Equiv.prodCongr (Equiv.refl M) (Equiv.prodCongr (Equiv.refl α) esuf)
    have hm : Q.map (fun t => (t.1, t.2 i, suffixVec i t.2)) = (Q.map fun t => (t.1, t.2 i, prefixVec j (rev t.2))).map e := by
      rw [map_comp_eq]; congr 1; funext t; simp [e, hesuf]
    rw [hm, shannonEntropy_map_equiv e]
  have e4 : shannonEntropy (Q.map fun t => prefixVec j (rev t.2)) =
      shannonEntropy (Q.map fun t => suffixVec i t.2) := by
    have hm : Q.map (fun t => suffixVec i t.2) = (Q.map fun t => prefixVec j (rev t.2)).map esuf := by
      rw [map_comp_eq]; congr 1; funext t; exact (hesuf t.2).symm
    rw [hm, shannonEntropy_map_equiv esuf]
  rw [e1, e2, e3, e4]

/-- Csiszár-sum difference identity for any joint distribution on `M × (Fin n → α) × (Fin n → β)`:
`I(M; Y^n) - I(M; J^n) = ∑_i [I(M; Y_i | Y_{>i}, J_{<i}) - I(M; J_i | Y_{>i}, J_{<i})]`. -/
lemma csiszar_diff_identity {M α β : Type*} [Fintype M] [Fintype α] [Fintype β] {n : ℕ}
    (P : ProbDist (M × (Fin n → α) × (Fin n → β))) :
    mutualInfo (P.map fun t => (t.1, t.2.1)) - mutualInfo (P.map fun t => (t.1, t.2.2)) =
      ∑ i : Fin n,
        (condMutualInfo (P.map fun t => (t.1, t.2.1 i, (suffixVec i t.2.1, prefixVec i t.2.2))) -
         condMutualInfo (P.map fun t => (t.1, t.2.2 i, (suffixVec i t.2.1, prefixVec i t.2.2)))) := by
  classical
  have hcs_uncond := csiszar_sum_identity (P.map fun t => (t.2.2, t.2.1))
  simp only [map_comp_eq, Function.comp_def] at hcs_uncond
  have hcs_cond :
      ∑ i : Fin n, condMutualInfo (P.map fun t => (t.2.2 i, suffixVec i t.2.1, (t.1, prefixVec i t.2.2))) =
      ∑ i : Fin n, condMutualInfo (P.map fun t => (prefixVec i t.2.2, t.2.1 i, (t.1, suffixVec i t.2.1))) := by
    have hs1 : ∀ i : Fin n,
        condMutualInfo (P.map fun t => (t.2.2 i, suffixVec i t.2.1, (t.1, prefixVec i t.2.2))) =
        ∑ m : M, if hm : 0 < P.fst.pmf m then
          P.fst.pmf m * condMutualInfo ((condDist P m hm).map fun yj => (yj.2 i, suffixVec i yj.1, prefixVec i yj.2))
        else 0 := fun i =>
      cmi_cond_on_fst P (fun yj => yj.2 i) (fun yj => suffixVec i yj.1) (fun yj => prefixVec i yj.2)
    have hs2 : ∀ i : Fin n,
        condMutualInfo (P.map fun t => (prefixVec i t.2.2, t.2.1 i, (t.1, suffixVec i t.2.1))) =
        ∑ m : M, if hm : 0 < P.fst.pmf m then
          P.fst.pmf m * condMutualInfo ((condDist P m hm).map fun yj => (prefixVec i yj.2, yj.1 i, suffixVec i yj.1))
        else 0 := fun i =>
      cmi_cond_on_fst P (fun yj => prefixVec i yj.2) (fun yj => yj.1 i) (fun yj => suffixVec i yj.1)
    rw [Finset.sum_congr rfl fun i _ => hs1 i, Finset.sum_congr rfl fun i _ => hs2 i]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : 0 < P.fst.pmf m
    · rw [Finset.sum_congr rfl fun i _ => dite_eq_left hm,
          Finset.sum_congr rfl fun i _ => dite_eq_left hm, ← Finset.mul_sum, ← Finset.mul_sum]
      refine congr_arg (P.fst.pmf m * ·) ?_
      have hcs := csiszar_sum_identity ((condDist P m hm).map Prod.swap)
      simp only [map_comp_eq, Function.comp_def, Prod.swap] at hcs; exact hcs
    · rw [Finset.sum_congr rfl fun i _ => dite_eq_right hm,
          Finset.sum_congr rfl fun i _ => dite_eq_right hm]
  have hfwd := mi_pi_fwd_chain (P.map fun t => (t.1, t.2.2))
  have hbwd := mi_pi_bwd_chain (P.map fun t => (t.1, t.2.1))
  simp only [map_comp_eq, Function.comp_def] at hfwd hbwd
  rw [hbwd, hfwd, ← Finset.sum_sub_distrib]
  have hpt : ∀ i : Fin n,
      (condMutualInfo (P.map fun t => (t.1, t.2.1 i, suffixVec i t.2.1)) -
       condMutualInfo (P.map fun t => (t.1, t.2.2 i, prefixVec i t.2.2))) -
      (condMutualInfo (P.map fun t => (t.1, t.2.1 i, (suffixVec i t.2.1, prefixVec i t.2.2))) -
       condMutualInfo (P.map fun t => (t.1, t.2.2 i, (suffixVec i t.2.1, prefixVec i t.2.2)))) =
      (condMutualInfo (P.map fun t => (prefixVec i t.2.2, t.2.1 i, suffixVec i t.2.1)) -
       condMutualInfo (P.map fun t => (t.2.2 i, suffixVec i t.2.1, prefixVec i t.2.2))) -
      (condMutualInfo (P.map fun t => (prefixVec i t.2.2, t.2.1 i, (t.1, suffixVec i t.2.1))) -
       condMutualInfo (P.map fun t => (t.2.2 i, suffixVec i t.2.1, (t.1, prefixVec i t.2.2)))) := fun i => by
    unfold condMutualInfo
    simp only [map_comp_eq, Function.comp_def]
    have e1 := shannonEntropy_map_equiv_comp P
      { toFun := fun s : M × α × (Fin (n - 1 - i.1) → α) × (Fin i.1 → β) => (s.2.2.2, s.2.1, s.1, s.2.2.1)
        invFun := fun s => (s.2.2.1, s.2.1, s.2.2.2, s.1)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      (fun t => (t.1, t.2.1 i, suffixVec i t.2.1, prefixVec i t.2.2))
      (fun t => (prefixVec i t.2.2, t.2.1 i, t.1, suffixVec i t.2.1)) (fun _ => rfl)
    have e2 := shannonEntropy_map_equiv_comp P
      { toFun := fun s : M × β × (Fin (n - 1 - i.1) → α) × (Fin i.1 → β) => (s.2.1, s.2.2.1, s.1, s.2.2.2)
        invFun := fun s => (s.2.2.1, s.1, s.2.1, s.2.2.2)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      (fun t => (t.1, t.2.2 i, suffixVec i t.2.1, prefixVec i t.2.2))
      (fun t => (t.2.2 i, suffixVec i t.2.1, t.1, prefixVec i t.2.2)) (fun _ => rfl)
    have e3 := shannonEntropy_map_equiv_comp P
      { toFun := fun s : M × (Fin (n - 1 - i.1) → α) × (Fin i.1 → β) => (s.2.2, s.1, s.2.1)
        invFun := fun s => (s.2.1, s.2.2, s.1)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      (fun t => (t.1, suffixVec i t.2.1, prefixVec i t.2.2))
      (fun t => (prefixVec i t.2.2, t.1, suffixVec i t.2.1)) (fun _ => rfl)
    have e4 := shannonEntropy_map_equiv_comp P
      { toFun := fun s : M × (Fin (n - 1 - i.1) → α) × (Fin i.1 → β) => (s.2.1, s.1, s.2.2)
        invFun := fun s => (s.2.1, s.1, s.2.2)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      (fun t => (t.1, suffixVec i t.2.1, prefixVec i t.2.2))
      (fun t => (suffixVec i t.2.1, t.1, prefixVec i t.2.2)) (fun _ => rfl)
    have e5 := shannonEntropy_map_equiv_comp P
      { toFun := fun s : α × (Fin (n - 1 - i.1) → α) × (Fin i.1 → β) => (s.2.2, s.1, s.2.1)
        invFun := fun s => (s.2.1, s.2.2, s.1)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      (fun t => (t.2.1 i, suffixVec i t.2.1, prefixVec i t.2.2))
      (fun t => (prefixVec i t.2.2, t.2.1 i, suffixVec i t.2.1)) (fun _ => rfl)
    have e6 := shannonEntropy_map_equiv_comp P
      { toFun := fun s : α × M × (Fin (n - 1 - i.1) → α) => (s.2.1, s.1, s.2.2)
        invFun := fun s => (s.2.1, s.1, s.2.2)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      (fun t => (t.2.1 i, t.1, suffixVec i t.2.1))
      (fun t => (t.1, t.2.1 i, suffixVec i t.2.1)) (fun _ => rfl)
    have e7 := shannonEntropy_map_equiv_comp P
      { toFun := fun s : β × M × (Fin i.1 → β) => (s.2.1, s.1, s.2.2)
        invFun := fun s => (s.2.1, s.1, s.2.2)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      (fun t => (t.2.2 i, t.1, prefixVec i t.2.2))
      (fun t => (t.1, t.2.2 i, prefixVec i t.2.2)) (fun _ => rfl)
    have e8 := shannonEntropy_map_equiv_comp P (Equiv.prodComm _ _)
      (fun t => (prefixVec i t.2.2, suffixVec i t.2.1))
      (fun t => (suffixVec i t.2.1, prefixVec i t.2.2)) (fun _ => rfl)
    linarith
  have hsum_diff :
      (∑ i : Fin n, (condMutualInfo (P.map fun t => (t.1, t.2.1 i, suffixVec i t.2.1)) -
        condMutualInfo (P.map fun t => (t.1, t.2.2 i, prefixVec i t.2.2)))) -
      (∑ i : Fin n, (condMutualInfo (P.map fun t => (t.1, t.2.1 i, (suffixVec i t.2.1, prefixVec i t.2.2))) -
        condMutualInfo (P.map fun t => (t.1, t.2.2 i, (suffixVec i t.2.1, prefixVec i t.2.2))))) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hpt, Finset.sum_sub_distrib]
    linarith
  linarith

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
