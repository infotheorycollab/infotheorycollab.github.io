import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.Lemma4Step
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.Lemma4ContextB

open scoped BigOperators Topology
open InfoTheory Bridge

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section Lemma4

/-- Expected conditional KL divergence `E_{A,B}[D(P_{C|A,B} ‖ Q)]` is unchanged by swapping
    `B1` and `B2` in `(A, B1, B2, C)`. -/
private lemma cond_div_swap_cond
    {A B1 B2 C : Type*} [Fintype A] [Fintype B1] [Fintype B2] [Fintype C]
    (R : ProbDist ((A × B1) × B2 × C)) (Q : ProbDist C) :
    let R' : ProbDist ((A × B2) × B1 × C) := R.map fun p => ((p.1.1, p.2.1), p.1.2, p.2.2)
    (∑ ab : (A × B1) × B2, (R.map fun p => (p.1, p.2.1)).pmf ab *
        klNats (condDistSnd (R.map fun p => ((p.1, p.2.1), p.2.2)) ab) Q) =
    (∑ ab : (A × B2) × B1, (R'.map fun p => (p.1, p.2.1)).pmf ab *
        klNats (condDistSnd (R'.map fun p => ((p.1, p.2.1), p.2.2)) ab) Q) := by
  classical
  intro R'
  let eswap : ((A × B1) × B2) ≃ ((A × B2) × B1) :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2), invFun := fun p => ((p.1.1, p.2), p.1.2),
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  refine Fintype.sum_equiv eswap _ _ fun ab => ?_
  have hm : (R.map fun p => (p.1, p.2.1)).pmf ab = (R'.map fun p => (p.1, p.2.1)).pmf (eswap ab) := by
    dsimp only [R']; rw [probDist_map_map]; simp only [Function.comp_apply, ProbDist.map]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : (r.1, r.2.1) = ab ↔ ((r.1.1, r.2.1), r.1.2) = eswap ab := by
      rcases ab with ⟨⟨a, b1⟩, b2⟩; rcases r with ⟨⟨a', b1'⟩, b2', c'⟩; simp [eswap]; tauto
    by_cases hc : (r.1, r.2.1) = ab
    · rw [if_pos hc, if_pos (hiff.mp hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
  rw [hm]
  by_cases hp : (R'.map fun p => (p.1, p.2.1)).pmf (eswap ab) ≤ 0
  · have hp0 := le_antisymm hp ((ProbDist.map _ _).nonneg _); rw [hp0, zero_mul, zero_mul]
  · push Not at hp
    congr 1; congr 1; apply probDist_ext; intro c
    have hfst1 : ((R.map fun p => ((p.1, p.2.1), p.2.2)).map Prod.fst) = R.map fun p => (p.1, p.2.1) := by
      rw [probDist_map_map]; rfl
    have hfst2 : ((R'.map fun p => ((p.1, p.2.1), p.2.2)).map Prod.fst) = R'.map fun p => (p.1, p.2.1) := by
      rw [probDist_map_map]; rfl
    have hp1 : 0 < ((R.map fun p => ((p.1, p.2.1), p.2.2)).map Prod.fst).pmf ab := by rw [hfst1, hm]; exact hp
    have hp2 : 0 < ((R'.map fun p => ((p.1, p.2.1), p.2.2)).map Prod.fst).pmf (eswap ab) := by rw [hfst2]; exact hp
    rw [condDistSnd_pmf _ ab hp1 c, condDistSnd_pmf _ (eswap ab) hp2 c, hfst1, hfst2, hm]
    congr 1; dsimp only [R']; rw [probDist_map_map]; simp only [Function.comp_apply, ProbDist.map]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : ((r.1, r.2.1), r.2.2) = (ab, c) ↔ (((r.1.1, r.2.1), r.1.2), r.2.2) = (eswap ab, c) := by
      rcases ab with ⟨⟨a, b1⟩, b2⟩; rcases r with ⟨⟨a', b1'⟩, b2', c'⟩; simp [eswap]; tauto
    by_cases hc : ((r.1, r.2.1), r.2.2) = (ab, c)
    · rw [if_pos hc, if_pos (hiff.mp hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]

/-- If `I(B2; C | A, B1) = 0`, then
    `E_{A,B1}[D(C|A,B1 ‖ Q)] = E_{A,B2}[D(C|A,B2 ‖ Q)] + I(B1; C | A, B2)`. -/
private lemma cond_div_transfer_of_markov
    {A B1 B2 C : Type*} [Fintype A] [Fintype B1] [Fintype B2] [Fintype C]
    (R : ProbDist ((A × B1) × B2 × C)) (Q : ProbDist C)
    (hac : AbsCont (R.map fun p => p.2.2) Q)
    (hmk : condMI R = 0) :
    let R' : ProbDist ((A × B2) × B1 × C) := R.map fun p => ((p.1.1, p.2.1), p.1.2, p.2.2)
    (∑ a : A × B1, (R.map Prod.fst).pmf a * klNats (condDistSnd (R.map fun p => (p.1, p.2.2)) a) Q) =
    (∑ a : A × B2, (R'.map Prod.fst).pmf a * klNats (condDistSnd (R'.map fun p => (p.1, p.2.2)) a) Q) +
    condMI R' := by
  intro R'
  have h1 := cond_div_sub_eq_condMI R Q hac
  rw [hmk] at h1
  have hac' : AbsCont (R'.map fun p => p.2.2) Q := by
    dsimp only [R']; rw [probDist_map_map]; exact hac
  have h2 := cond_div_sub_eq_condMI R' Q hac'
  have hsw := cond_div_swap_cond R Q
  dsimp only at hsw
  rw [hsw] at h1
  have hcomb : ∀ x y z w : ℝ, y - x = 0 → y - z = w → x = z + w := fun _ _ _ _ a b => by linarith
  exact hcomb _ _ _ _ h1 h2

variable {T X Y1 Y2 Z : Type*} [Fintype T] [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- Helper: apply `cond_div_transfer_of_markov` to `lemma4CoupledLaw` at coordinate `i`. -/
private lemma lemma4_F1_transfer
    (W1 : DMC X Y1) (M : DMC Y1 Y2) (WZ : DMC X Z) (x0 : X)
    {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) (i : Fin n)
    (hac1_i : AbsCont ((lemma4CoupledLaw W1 M WZ P_TX).map fun q => q.2.2.1 i) (dmcRow W1 x0)) :
    let P := lemma4CoupledLaw W1 M WZ P_TX
    (∑ ty : T × (Fin i.1 → Y1), (P.map fun q => (q.1, vecPref i.2.le q.2.2.1)).pmf ty *
        klNats (condDistSnd (P.map fun q => ((q.1, vecPref i.2.le q.2.2.1), q.2.2.1 i)) ty) (dmcRow W1 x0)) =
    (∑ ty : T × (Fin i.1 → Y2), (P.map fun q => (q.1, vecPref i.2.le q.2.2.2.1)).pmf ty *
        klNats (condDistSnd (P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), q.2.2.1 i)) ty) (dmcRow W1 x0)) +
    condMI (P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecPref i.2.le q.2.2.1, q.2.2.1 i)) := by
  intro P
  let R := P.map fun q => ((q.1, vecPref i.2.le q.2.2.1), vecPref i.2.le q.2.2.2.1, q.2.2.1 i)
  have hacR : AbsCont (R.map fun p => p.2.2) (dmcRow W1 x0) := by
    dsimp only [R]; rw [probDist_map_map]; exact hac1_i
  have htr := cond_div_transfer_of_markov R (dmcRow W1 x0) hacR (lemma4_Y2_pref_markov W1 M WZ P_TX i)
  dsimp only [R] at htr
  have hR' : ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.1), vecPref i.2.le q.2.2.2.1, q.2.2.1 i)).map
      fun p => ((p.1.1, p.2.1), p.1.2, p.2.2)) =
      P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecPref i.2.le q.2.2.1, q.2.2.1 i) := by
    rw [probDist_map_map]; rfl
  rw [hR'] at htr
  have hm1 : ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.1), vecPref i.2.le q.2.2.2.1, q.2.2.1 i)).map Prod.fst) =
      P.map fun q => (q.1, vecPref i.2.le q.2.2.1) := by rw [probDist_map_map]; rfl
  have hm2 : ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.1), vecPref i.2.le q.2.2.2.1, q.2.2.1 i)).map fun p => (p.1, p.2.2)) =
      P.map fun q => ((q.1, vecPref i.2.le q.2.2.1), q.2.2.1 i) := by rw [probDist_map_map]; rfl
  have hm3 : ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecPref i.2.le q.2.2.1, q.2.2.1 i)).map Prod.fst) =
      P.map fun q => (q.1, vecPref i.2.le q.2.2.2.1) := by rw [probDist_map_map]; rfl
  have hm4 : ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecPref i.2.le q.2.2.1, q.2.2.1 i)).map fun p => (p.1, p.2.2)) =
      P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), q.2.2.1 i) := by rw [probDist_map_map]; rfl
  rw [hm1, hm2, hm3, hm4] at htr
  exact htr

lemma lemma4_discrepancy_coord
    (W1 : DMC X Y1) (M : DMC Y1 Y2) (WZ : DMC X Z) (x0 : X)
    {n : ℕ} (P_TX : ProbDist (T × (Fin n → X))) (i : Fin n)
    (hac1_i : AbsCont ((lemma4CoupledLaw W1 M WZ P_TX).map fun q => q.2.2.1 i) (dmcRow W1 x0))
    (hac2_i : AbsCont ((lemma4CoupledLaw W1 M WZ P_TX).map fun q => q.2.2.2.1 i) (dmcRow (dmcComp W1 M) x0)) :
    let P := lemma4CoupledLaw W1 M WZ P_TX
    let P_ctx := lemma4CtxDist (dmcComp W1 M) WZ P_TX
    let I1 (j : Fin n) : ℝ :=
      condMI (P.map fun q => ((q.1, vecPref j.2.le q.2.2.2.1), vecPref j.2.le q.2.2.1, q.2.2.1 j))
    let IZ (j : Fin n) : ℝ :=
      condMI (P.map fun q => ((q.1, vecPref j.2 q.2.2.2.1), q.2.2.1 j, vecSuff (j.1 + 1) q.2.2.2.2))
    (∑ ty : T × (Fin i.1 → Y1),
      (P.map fun q => (q.1, vecPref i.2.le q.2.2.1)).pmf ty *
        klNats (condDistSnd (P.map fun q => ((q.1, vecPref i.2.le q.2.2.1), q.2.2.1 i)) ty) (dmcRow W1 x0)) -
    (∑ ty : T × (Fin i.1 → Y2),
      (P.map fun q => (q.1, vecPref i.2.le q.2.2.2.1)).pmf ty *
        klNats (condDistSnd (P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), q.2.2.2.1 i)) ty) (dmcRow (dmcComp W1 M) x0)) =
    (∑ tu : T × ContextOut Y2 Z n i,
      ((P_ctx i).map Prod.fst).pmf tu *
        (divFunc W1 x0 (condDistSnd (P_ctx i) tu) - divFunc (dmcComp W1 M) x0 (condDistSnd (P_ctx i) tu))) +
    I1 i - IZ i := by
  intro P P_ctx I1 IZ
  have hF1 := lemma4_F1_transfer W1 M WZ x0 P_TX i hac1_i
  dsimp only at hF1
  have hZ1 := cond_div_sub_eq_condMI
    (P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.1 i)) (dmcRow W1 x0)
    (by rw [probDist_map_map]; exact hac1_i)
  have hZ2 := cond_div_sub_eq_condMI
    (P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.2.1 i)) (dmcRow (dmcComp W1 M) x0)
    (by rw [probDist_map_map]; exact hac2_i)
  have hm5 : ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.1 i)).map Prod.fst) =
      P.map fun q => (q.1, vecPref i.2.le q.2.2.2.1) := by rw [probDist_map_map]; rfl
  have hm6 : ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.1 i)).map fun p => (p.1, p.2.2)) =
      P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), q.2.2.1 i) := by rw [probDist_map_map]; rfl
  have hm7 : ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.2.1 i)).map Prod.fst) =
      P.map fun q => (q.1, vecPref i.2.le q.2.2.2.1) := by rw [probDist_map_map]; rfl
  have hm8 : ((P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), vecSuff (i.1 + 1) q.2.2.2.2, q.2.2.2.1 i)).map fun p => (p.1, p.2.2)) =
      P.map fun q => ((q.1, vecPref i.2.le q.2.2.2.1), q.2.2.2.1 i) := by rw [probDist_map_map]; rfl
  have ho1 := lemma4_ctx_out1 W1 M WZ x0 P_TX i
  have ho2 := lemma4_ctx_out2 W1 M WZ x0 P_TX i
  have hIZ := lemma4_IZ_diff W1 M WZ P_TX i
  dsimp only at ho1 ho2 hIZ
  rw [hm5, hm6, ho1] at hZ1
  rw [hm7, hm8, ho2] at hZ2
  have hsplit_sub : (∑ tu : T × ContextOut Y2 Z n i, ((P_ctx i).map Prod.fst).pmf tu *
      (divFunc W1 x0 (condDistSnd (P_ctx i) tu) - divFunc (dmcComp W1 M) x0 (condDistSnd (P_ctx i) tu))) =
      (∑ tu : T × ContextOut Y2 Z n i, ((P_ctx i).map Prod.fst).pmf tu * divFunc W1 x0 (condDistSnd (P_ctx i) tu)) -
      (∑ tu : T × ContextOut Y2 Z n i, ((P_ctx i).map Prod.fst).pmf tu * divFunc (dmcComp W1 M) x0 (condDistSnd (P_ctx i) tu)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit_sub]
  have hcomb : ∀ a b c d e f g h j : ℝ,
      a = b + g → c - b = h → d - e = j → h - j = f →
      a - e = (c - d) + g - f := fun _ _ _ _ _ _ _ _ _ e1 e2 e3 e4 => by linarith
  exact hcomb _ _ _ _ _ _ _ _ _ hF1 hZ1 hZ2 hIZ

end Lemma4

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
