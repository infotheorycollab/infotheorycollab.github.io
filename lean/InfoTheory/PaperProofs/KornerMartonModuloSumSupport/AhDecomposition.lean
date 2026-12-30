import InfoTheory.PaperProofs.KornerMartonModuloSumSupport.Basic

/-!
# Decomposition of the excess of the Ahlswede–Han sum rate over `2 H(Z)`

`I(XY;UV) + 2 H(Z|UV) - 2 H(Z) = I(X;U|VZ) + I(Y;V|UZ) + I(U;V) - I(U;Z) - I(V;Z)`.
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.KornerMartonModuloSum

variable {G U V : Type*} [Fintype G] [Fintype U] [Fintype V] [AddCommGroup G]

/-- Exchange of the two sources. -/
def pswap (p : ProbDist (G × G)) : ProbDist (G × G) where
  pmf := fun t => p.pmf (t.2, t.1)
  nonneg := fun _ => p.nonneg _
  sum_one := by
    rw [← p.sum_one]
    exact Fintype.sum_equiv (Equiv.prodComm G G) _ _ fun _ => rfl

omit [AddCommGroup G] in
lemma coreJoint_swap (p : ProbDist (G × G)) (L : G → ProbDist U) (M : G → ProbDist V) :
    coreJoint (pswap p) M L =
      (coreJoint p L M).map (fun t => ((t.1.2, t.1.1), (t.2.2, t.2.1))) := by
  refine (map_eq_of_expect fun φ => ?_).symm
  refine Fintype.sum_equiv ((Equiv.prodComm G G).prodCongr (Equiv.prodComm U V)) _ _ fun t => ?_
  obtain ⟨⟨x, y⟩, u, v⟩ := t
  simp only [coreJoint, kprod, pswap, ProbDist.prod, Equiv.prodCongr_apply, Prod.map,
    Equiv.prodComm_apply, Prod.swap]
  ring

/-- Law of `(X, U, (V, Z))`. -/
noncomputable def lawA (p : ProbDist (G × G)) (L : G → ProbDist U) (M : G → ProbDist V) :
    ProbDist (G × U × (V × G)) :=
  (coreJoint p L M).map (fun t => (t.1.1, t.2.1, (t.2.2, t.1.1 + t.1.2)))

/-- Law of `(U, V)`. -/
noncomputable def lawUV (p : ProbDist (G × G)) (L : G → ProbDist U) (M : G → ProbDist V) :
    ProbDist (U × V) := (coreJoint p L M).map (fun t => t.2)

/-- Law of `(U, Z)`. -/
noncomputable def lawUZ (p : ProbDist (G × G)) (L : G → ProbDist U) (M : G → ProbDist V) :
    ProbDist (U × G) := (coreJoint p L M).map (fun t => (t.2.1, t.1.1 + t.1.2))

omit [AddCommGroup G] in
lemma shannonEntropy_core (p : ProbDist (G × G)) (L : G → ProbDist U) (M : G → ProbDist V) :
    shannonEntropy (coreJoint p L M) = shannonEntropy p +
      ∑ t, p.pmf t * shannonEntropy (L t.1) + ∑ t, p.pmf t * shannonEntropy (M t.2) := by
  unfold coreJoint
  rw [shannonEntropy_kprod]
  simp_rw [shannonEntropy_prod, mul_add]
  rw [Finset.sum_add_distrib]; ring

omit [AddCommGroup G] in
lemma ent_core_xyv (p : ProbDist (G × G)) (L : G → ProbDist U) (M : G → ProbDist V) :
    ent (coreJoint p L M) (fun t => (t.1, t.2.2)) = shannonEntropy p +
      ∑ t, p.pmf t * shannonEntropy (M t.2) := by
  rw [← shannonEntropy_kprod p (fun t => M t.2)]
  unfold ent
  congr 1
  refine map_eq_of_expect fun φ => ?_
  simp only [coreJoint, kprod, ProbDist.prod, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have : ∀ u, p.pmf (x, y) * ((L x).pmf u * (M y).pmf v) * φ ((x, y), v)
      = (L x).pmf u * (p.pmf (x, y) * (M y).pmf v * φ ((x, y), v)) := fun u => by ring
  simp_rw [this]
  rw [← Finset.sum_mul, (L x).sum_one, one_mul]

omit [AddCommGroup G] in
lemma ent_core_fst (p : ProbDist (G × G)) (L : G → ProbDist U) (M : G → ProbDist V) :
    ent (coreJoint p L M) (fun t => t.1) = shannonEntropy p := by
  unfold ent
  congr 1
  refine map_eq_of_expect fun φ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [coreJoint, kprod]
  have : ∀ w, p.pmf t * ((L t.1).prod (M t.2)).pmf w * φ t
      = ((L t.1).prod (M t.2)).pmf w * (p.pmf t * φ t) := fun w => by ring
  simp_rw [this]
  rw [← Finset.sum_mul, ProbDist.sum_one, one_mul]

omit [AddCommGroup G] in
lemma mutualInfo_map {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] (P : ProbDist Ω)
    (A : Ω → α) (B : Ω → β) : mutualInfo (P.map (fun ω => (A ω, B ω))) =
      ent P A + ent P B - ent P (fun ω => (A ω, B ω)) := by
  unfold mutualInfo ent
  rw [fst_eq_map, snd_eq_map, map_comp_eq, map_comp_eq]; rfl

omit [AddCommGroup G] in
lemma condMutualInfo_map {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    condMutualInfo (P.map (fun ω => (A ω, B ω, C ω))) =
      ent P (fun ω => (A ω, C ω)) + ent P (fun ω => (B ω, C ω))
        - ent P (fun ω => (A ω, B ω, C ω)) - ent P C := by
  unfold condMutualInfo ent
  simp only [map_comp_eq]; rfl

/-- The conditional information `I(X; U | V Z)` in terms of entropies of the joint law. -/
lemma condMutualInfo_lawA (h2 : ∀ x : G, x + x = 0) (p : ProbDist (G × G)) (L : G → ProbDist U)
    (M : G → ProbDist V) :
    condMutualInfo (lawA p L M) =
      ent (coreJoint p L M) (fun t => (t.1.1 + t.1.2, t.2))
        - ent (coreJoint p L M) (fun t => (t.2.2, t.1.1 + t.1.2))
        - ∑ t, p.pmf t * shannonEntropy (L t.1) := by
  have hxz : ∀ x y : G, x + (x + y) = y := fun x y => by rw [← add_assoc, h2, zero_add]
  unfold lawA
  rw [condMutualInfo_map]
  have e1 : ent (coreJoint p L M) (fun t => (t.1.1, (t.2.2, t.1.1 + t.1.2)))
      = ent (coreJoint p L M) (fun t => (t.1, t.2.2)) :=
    ent_eq_of_fun _ _ _ (fun a => ((a.1, a.1 + a.2.2), a.2.1)) (fun a => (a.1.1, (a.2, a.1.1 + a.1.2)))
      (fun t => by simp [hxz]) (fun t => rfl)
  have e2 : ent (coreJoint p L M) (fun t => (t.2.1, (t.2.2, t.1.1 + t.1.2)))
      = ent (coreJoint p L M) (fun t => (t.1.1 + t.1.2, t.2)) :=
    ent_eq_of_fun _ _ _ (fun a => (a.2.2, (a.1, a.2.1))) (fun a => (a.2.1, (a.2.2, a.1)))
      (fun t => rfl) (fun t => rfl)
  have e3 : ent (coreJoint p L M) (fun t => (t.1.1, t.2.1, (t.2.2, t.1.1 + t.1.2)))
      = ent (coreJoint p L M) (fun t => t) :=
    ent_eq_of_fun _ _ _ (fun a => ((a.1, a.1 + a.2.2.2), (a.2.1, a.2.2.1)))
      (fun a => (a.1.1, a.2.1, (a.2.2, a.1.1 + a.1.2)))
      (fun t => by simp [hxz]) (fun t => rfl)
  rw [e1, e2, e3, ent_id, ent_core_xyv, shannonEntropy_core]; ring

/-- **Excess decomposition.** -/
theorem ahObj_excess (h2 : ∀ x : G, x + x = 0) (p : ProbDist (G × G)) (L : G → ProbDist U)
    (M : G → ProbDist V) :
    ahObj (· + ·) p L M - 2 * shannonEntropy (p.map (fun t => t.1 + t.2)) =
      condMutualInfo (lawA p L M) + condMutualInfo (lawA (pswap p) M L)
        + mutualInfo (lawUV p L M) - mutualInfo (lawUZ p L M)
        - mutualInfo (lawUZ (pswap p) M L) := by
  set J := coreJoint p L M with hJ
  have hz : shannonEntropy (p.map (fun t => t.1 + t.2)) = ent J (fun t => t.1.1 + t.1.2) := by
    have h1 : p = J.map (fun t => t.1) := by
      refine (map_eq_of_expect fun φ => ?_).symm
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [hJ, coreJoint, kprod]
      have : ∀ w, p.pmf t * ((L t.1).prod (M t.2)).pmf w * φ t
          = ((L t.1).prod (M t.2)).pmf w * (p.pmf t * φ t) := fun w => by ring
      simp_rw [this]
      rw [← Finset.sum_mul, ProbDist.sum_one, one_mul]
    conv_lhs => rw [h1, map_comp_eq]
    rfl
  have hobj : ahObj (· + ·) p L M = ent J (fun t => t.2)
      - ∑ t, p.pmf t * shannonEntropy (L t.1) - ∑ t, p.pmf t * shannonEntropy (M t.2)
      + 2 * (ent J (fun t => (t.1.1 + t.1.2, t.2)) - ent J (fun t => t.2)) := by
    unfold ahObj condEntropy mutualInfo
    rw [snd_eq_map (J.map _), map_comp_eq, fst_eq_map, snd_eq_map]
    have e1 : shannonEntropy (J.map Prod.fst) = shannonEntropy p := ent_core_fst p L M
    rw [← hJ, e1, shannonEntropy_core]
    unfold ent
    simp only [Function.comp_def]; ring
  have hA := condMutualInfo_lawA h2 p L M
  have hB := condMutualInfo_lawA h2 (pswap p) M L
  rw [coreJoint_swap, ent_map, ent_map] at hB
  have hB1 : ent J ((fun t : (G × G) × V × U => (t.1.1 + t.1.2, t.2)) ∘
      fun t => ((t.1.2, t.1.1), (t.2.2, t.2.1))) = ent J (fun t => (t.1.1 + t.1.2, t.2)) :=
    ent_eq_of_fun _ _ _ (fun a => (a.1, (a.2.2, a.2.1))) (fun a => (a.1, (a.2.2, a.2.1)))
      (fun t => by simp [add_comm]) (fun t => by simp [add_comm])
  have hB2 : ent J ((fun t : (G × G) × V × U => (t.2.2, t.1.1 + t.1.2)) ∘
      fun t => ((t.1.2, t.1.1), (t.2.2, t.2.1))) = ent J (fun t => (t.2.1, t.1.1 + t.1.2)) := by
    congr 1; funext t; simp [add_comm]
  have hB3 : ∑ t, (pswap p).pmf t * shannonEntropy (M t.1) = ∑ t, p.pmf t * shannonEntropy (M t.2) :=
    Fintype.sum_equiv (Equiv.prodComm G G) _ _ fun _ => rfl
  rw [hB1, hB2, hB3] at hB
  have hUV : mutualInfo (lawUV p L M) = ent J (fun t => t.2.1) + ent J (fun t => t.2.2)
      - ent J (fun t => t.2) := mutualInfo_map J (fun t => t.2.1) (fun t => t.2.2)
  have hUZ : mutualInfo (lawUZ p L M) = ent J (fun t => t.2.1) + ent J (fun t => t.1.1 + t.1.2)
      - ent J (fun t => (t.2.1, t.1.1 + t.1.2)) :=
    mutualInfo_map J (fun t => t.2.1) (fun t => t.1.1 + t.1.2)
  have hVZ : mutualInfo (lawUZ (pswap p) M L) = ent J (fun t => t.2.2)
      + ent J (fun t => t.1.1 + t.1.2) - ent J (fun t => (t.2.2, t.1.1 + t.1.2)) := by
    unfold lawUZ
    rw [coreJoint_swap, map_comp_eq]
    have := mutualInfo_map J (fun t => t.2.2) (fun t => t.1.1 + t.1.2)
    rw [← this]
    congr 2; funext t; simp [add_comm]
  rw [hobj, hz, hA, hB, hUV, hUZ, hVZ]; ring

end InfoTheory.PaperProofs.KornerMartonModuloSum
