import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.HybridConverse

/-!
# Lemma 4 (Backward-Induction Hybrid Inequality) and Theorem 5's Jensen Hybrid Inequality

Provides:
- A self-contained finite conditional mutual information calculus (`condDistSnd`, `condMI`,
  entropy form, chain rule, Markov dropping, conditional-divergence identity, conditional less-noisy).
- `lemma4_backward_induction`: under `X → Y_1 → Y_2` and `Y_1 ⪰_ln Z`, proves eq. (22) via
  the physical coupling, exact discrepancy eq. (25), and backward induction eq. (26).
- `theorem5_jensen_hybrid`: under `Y_1 ⪰_ln Y_2` and `X → Y_1 → Z`, proves eq. (22) via
  Theorem 1's hybrid telescope at `j = 1` and Jensen's inequality on convex `D_1 - D_2`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

/-! ## Conditional Mutual Information Calculus on Finite `ProbDist` -/

section CondMICalculus

variable {A B C D X Y Y1 Y2 Z : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype X] [Fintype Y] [Fintype Y1] [Fintype Y2] [Fintype Z]

@[simp]
lemma probDist_map_map (P : ProbDist A) (f : A → B) (g : B → C) :
    (P.map f).map g = P.map (g ∘ f) := by
  classical
  apply probDist_ext; intro c
  simp only [ProbDist.map]
  have h1 : ∀ b : B, (if g b = c then ∑ a : A, if f a = b then P.pmf a else 0 else 0) =
      ∑ a : A, if g b = c ∧ f a = b then P.pmf a else 0 := fun b => by
    by_cases hg : g b = c
    · simp only [hg, ↓reduceIte, true_and]
    · simp only [hg, ↓reduceIte, false_and, Finset.sum_const_zero]
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp [Function.comp]
  · intro b _ hb; rw [if_neg]; intro h; exact hb h.2.symm
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Conditional distribution of `B` given `A = a` using `P.snd` as fallback when `P.fst(a) = 0`. -/
noncomputable def condDistSnd (P : ProbDist (A × B)) (a : A) : ProbDist B :=
  condDist P P.snd a

lemma fst_pmf_eq_map (P : ProbDist (A × B)) (a : A) :
    P.fst.pmf a = (P.map Prod.fst).pmf a := by
  simp only [ProbDist.fst, ProbDist.map, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => by simp [ha']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma condDistSnd_pmf (P : ProbDist (A × B)) (a : A) (ha : 0 < (P.map Prod.fst).pmf a) (b : B) :
    (condDistSnd P a).pmf b = P.pmf (a, b) / (P.map Prod.fst).pmf a := by
  have ha' : 0 < P.fst.pmf a := by rwa [fst_pmf_eq_map]
  unfold condDistSnd condDist
  rw [dif_pos ha']
  exact congrArg (P.pmf (a, b) / ·) (fst_pmf_eq_map P a)

lemma miNats_eq_entNats (P : ProbDist (A × B)) :
    miNats P = entNats (P.map Prod.fst) + entNats (P.map Prod.snd) - entNats P := by
  have hf : P.fst = P.map Prod.fst := probDist_ext fun a => fst_pmf_eq_map P a
  have hs : P.snd = P.map Prod.snd := probDist_ext fun b => by
    simp only [ProbDist.snd, ProbDist.map, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ => by simp [hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold miNats mutualInfo entNats
  rw [hf, hs]; ring

/-- Entropy invariance under an equivalence `e : A ≃ B`. -/
lemma entNats_map_equiv (P : ProbDist A) (e : A ≃ B) :
    entNats (P.map e) = entNats P := by
  rw [entNats_eq_sum, entNats_eq_sum]
  symm
  refine Fintype.sum_equiv e _ _ fun a => ?_
  have hpmf : (P.map e).pmf (e a) = P.pmf a := by
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; rw [if_neg]; intro heq; exact ha' (e.injective heq)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hpmf]

/-- Chain rule for entropy: `H(A, B) - H(A) = ∑ a, P_A(a) H(P_{B | A = a})`. -/
lemma entNats_prod_sub_fst (P : ProbDist (A × B)) :
    entNats P - entNats (P.map Prod.fst) =
      ∑ a : A, (P.map Prod.fst).pmf a * entNats (condDistSnd P a) := by
  rw [entNats_eq_sum, entNats_eq_sum, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : (P.map Prod.fst).pmf a ≤ 0
  · have ha0 : (P.map Prod.fst).pmf a = 0 := le_antisymm ha ((P.map Prod.fst).nonneg a)
    have hpa0 : ∀ b : B, P.pmf (a, b) = 0 := fun b => by
      have hsum : (∑ b' : B, P.pmf (a, b')) = 0 := by rw [← ha0, ← fst_pmf_eq_map]; rfl
      exact le_antisymm (by have := Finset.single_le_sum (fun b' _ => P.nonneg (a, b')) (Finset.mem_univ b); linarith) (P.nonneg (a, b))
    simp [ha0, hpa0]
  · push Not at ha
    rw [if_neg (not_le.mpr ha), entNats_eq_sum, Finset.mul_sum]
    have hsum_b : (∑ b : B, P.pmf (a, b)) = (P.map Prod.fst).pmf a := by rw [← fst_pmf_eq_map]; rfl
    have hsplit : (∑ b : B, if P.pmf (a, b) ≤ 0 then 0 else -(P.pmf (a, b) * Real.log (P.pmf (a, b)))) =
        (∑ b : B, (P.map Prod.fst).pmf a *
          (if (condDistSnd P a).pmf b ≤ 0 then 0 else -((condDistSnd P a).pmf b * Real.log ((condDistSnd P a).pmf b)))) -
        (P.map Prod.fst).pmf a * Real.log ((P.map Prod.fst).pmf a) := by
      have hterm : ∀ b : B,
          (if P.pmf (a, b) ≤ 0 then 0 else -(P.pmf (a, b) * Real.log (P.pmf (a, b)))) =
          (P.map Prod.fst).pmf a *
            (if (condDistSnd P a).pmf b ≤ 0 then 0 else -((condDistSnd P a).pmf b * Real.log ((condDistSnd P a).pmf b))) -
          P.pmf (a, b) * Real.log ((P.map Prod.fst).pmf a) := by
        intro b
        have hcd := condDistSnd_pmf P a ha b
        by_cases hpb : P.pmf (a, b) ≤ 0
        · have hpb0 := le_antisymm hpb (P.nonneg _); simp [hcd, hpb0]
        · push Not at hpb
          have hcd_pos : 0 < (condDistSnd P a).pmf b := by rw [hcd]; exact div_pos hpb ha
          rw [if_neg (not_le.mpr hpb), if_neg (not_le.mpr hcd_pos), hcd, Real.log_div hpb.ne' ha.ne']
          field_simp [ha.ne']; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_b]
    simp_rw [neg_mul] at hsplit ⊢
    linarith

/-- Conditional mutual information `I(B; C | A)` for `P : ProbDist (A × B × C)`. -/
noncomputable def condMI (P : ProbDist (A × B × C)) : ℝ :=
  entNats (P.map fun p => (p.1, p.2.1)) +
  entNats (P.map fun p => (p.1, p.2.2)) -
  entNats (P.map Prod.fst) -
  entNats P

/-- `condMI P = ∑ a, P_A(a) * miNats (condDistSnd P a)`. -/
lemma condMI_eq_exp_miNats (P : ProbDist (A × B × C)) :
    condMI P = ∑ a : A, (P.map Prod.fst).pmf a * miNats (condDistSnd P a) := by
  classical
  have hAB := entNats_prod_sub_fst (P.map fun p => (p.1, p.2.1))
  have hAC := entNats_prod_sub_fst (P.map fun p => (p.1, p.2.2))
  have hABC := entNats_prod_sub_fst P
  have hfst1 : (P.map fun p => (p.1, p.2.1)).map Prod.fst = P.map Prod.fst := by
    apply probDist_ext; intro a; simp [probDist_map_map]; rfl
  have hfst2 : (P.map fun p => (p.1, p.2.2)).map Prod.fst = P.map Prod.fst := by
    apply probDist_ext; intro a; simp [probDist_map_map]; rfl
  rw [hfst1] at hAB; rw [hfst2] at hAC
  have hcd_fst : ∀ a : A, 0 < (P.map Prod.fst).pmf a →
      condDistSnd (P.map fun p => (p.1, p.2.1)) a = (condDistSnd P a).map Prod.fst := by
    intro a ha; apply probDist_ext; intro b
    have ha1 : 0 < ((P.map fun p => (p.1, p.2.1)).map Prod.fst).pmf a := by rwa [hfst1]
    rw [condDistSnd_pmf _ a ha1 b, hfst1]
    simp only [ProbDist.map]
    have hsum : (∑ x : B × C, if x.1 = b then (condDistSnd P a).pmf x else 0) =
        (∑ x : B × C, if x.1 = b then P.pmf (a, x) else 0) / (P.map Prod.fst).pmf a := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · exact condDistSnd_pmf P a ha x
      · simp
    rw [hsum]; congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => by
        by_cases hb : b' = b <;> simp [hb]
    · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcd_snd : ∀ a : A, 0 < (P.map Prod.fst).pmf a →
      condDistSnd (P.map fun p => (p.1, p.2.2)) a = (condDistSnd P a).map Prod.snd := by
    intro a ha; apply probDist_ext; intro c
    have ha2 : 0 < ((P.map fun p => (p.1, p.2.2)).map Prod.fst).pmf a := by rwa [hfst2]
    rw [condDistSnd_pmf _ a ha2 c, hfst2]
    simp only [ProbDist.map]
    have hsum : (∑ x : B × C, if x.2 = c then (condDistSnd P a).pmf x else 0) =
        (∑ x : B × C, if x.2 = c then P.pmf (a, x) else 0) / (P.map Prod.fst).pmf a := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · exact condDistSnd_pmf P a ha x
      · simp
    rw [hsum]; congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => by
        by_cases hc : c' = c <;> simp [hc]
    · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum : (∑ a : A, (P.map Prod.fst).pmf a * miNats (condDistSnd P a)) =
      (∑ a : A, (P.map Prod.fst).pmf a * entNats (condDistSnd (P.map fun p => (p.1, p.2.1)) a)) +
      (∑ a : A, (P.map Prod.fst).pmf a * entNats (condDistSnd (P.map fun p => (p.1, p.2.2)) a)) -
      (∑ a : A, (P.map Prod.fst).pmf a * entNats (condDistSnd P a)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : (P.map Prod.fst).pmf a ≤ 0
    · have ha0 := le_antisymm ha ((P.map Prod.fst).nonneg a); simp [ha0]
    · push Not at ha
      rw [hcd_fst a ha, hcd_snd a ha, miNats_eq_entNats]; ring
  rw [hsum, ← hAB, ← hAC, ← hABC]
  unfold condMI; ring

/-- Conditional-divergence identity:
    `E_{A, B}[D(P_{Y | A, B} ‖ Q)] - E_A[D(P_{Y | A} ‖ Q)] = I(B; Y | A)`. -/
lemma cond_div_sub_eq_condMI (P : ProbDist (A × B × Y)) (Q : ProbDist Y)
    (hac : AbsCont (P.map fun p => p.2.2) Q) :
    (∑ ab : A × B, (P.map fun p => (p.1, p.2.1)).pmf ab *
      klNats (condDistSnd (P.map fun p => ((p.1, p.2.1), p.2.2)) ab) Q) -
    (∑ a : A, (P.map Prod.fst).pmf a *
      klNats (condDistSnd (P.map fun p => (p.1, p.2.2)) a) Q) = condMI P := by
  classical
  have hkl_ent : ∀ (R : ProbDist Y), AbsCont R Q →
      klNats R Q = -entNats R - ∑ y : Y, if Q.pmf y ≤ 0 then 0 else R.pmf y * Real.log (Q.pmf y) := by
    intro R hR
    rw [klNats_eq_sum, entNats_eq_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hr : R.pmf y ≤ 0
    · have hr0 := le_antisymm hr (R.nonneg y); simp [hr0]
    · push Not at hr
      have hq : 0 < Q.pmf y := by
        by_contra h; push Not at h
        have hq0 := le_antisymm h (Q.nonneg y); linarith [hR y hq0]
      rw [if_neg (not_le.mpr hr), if_neg (not_le.mpr hr), if_neg (not_le.mpr hq),
        Real.log_div hr.ne' hq.ne']
      ring
  have h1 : (∑ ab : A × B, (P.map fun p => (p.1, p.2.1)).pmf ab *
      klNats (condDistSnd (P.map fun p => ((p.1, p.2.1), p.2.2)) ab) Q) =
      -(∑ ab : A × B, (P.map fun p => (p.1, p.2.1)).pmf ab *
          entNats (condDistSnd (P.map fun p => ((p.1, p.2.1), p.2.2)) ab)) -
      (∑ y : Y, if Q.pmf y ≤ 0 then 0 else (P.map fun p => p.2.2).pmf y * Real.log (Q.pmf y)) := by
    have hterm : ∀ ab : A × B,
        (P.map fun p => (p.1, p.2.1)).pmf ab * klNats (condDistSnd (P.map fun p => ((p.1, p.2.1), p.2.2)) ab) Q =
        -((P.map fun p => (p.1, p.2.1)).pmf ab * entNats (condDistSnd (P.map fun p => ((p.1, p.2.1), p.2.2)) ab)) -
        ∑ y : Y, if Q.pmf y ≤ 0 then 0 else P.pmf (ab.1, ab.2, y) * Real.log (Q.pmf y) := by
      intro ab
      by_cases hab : (P.map fun p => (p.1, p.2.1)).pmf ab ≤ 0
      · have hab0 := le_antisymm hab ((P.map fun p => (p.1, p.2.1)).nonneg ab)
        have hp0 : ∀ y : Y, P.pmf (ab.1, ab.2, y) = 0 := fun y => by
          have hsum : (∑ y' : Y, P.pmf (ab.1, ab.2, y')) = 0 := by
            rw [← hab0]; simp only [ProbDist.map, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single ab.1]
            · rw [Finset.sum_eq_single ab.2]
              · refine Finset.sum_congr rfl fun _ _ => by simp
              · intro b' _ hb'; refine Finset.sum_eq_zero fun _ _ => by rw [if_neg]; intro h; exact hb' (congrArg Prod.snd h)
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [if_neg]; intro h; exact ha' (congrArg Prod.fst h)
            · intro h; exact absurd (Finset.mem_univ _) h
          exact le_antisymm (by have := Finset.single_le_sum (fun y' _ => P.nonneg (ab.1, ab.2, y')) (Finset.mem_univ y); linarith) (P.nonneg _)
        simp [hab0, hp0]
      · push Not at hab
        have hfst : ((P.map fun p => ((p.1, p.2.1), p.2.2)).map Prod.fst) = P.map fun p => (p.1, p.2.1) := by
          apply probDist_ext; intro x; simp [probDist_map_map]; rfl
        have hab' : 0 < ((P.map fun p => ((p.1, p.2.1), p.2.2)).map Prod.fst).pmf ab := by rwa [hfst]
        have hcd_eq : ∀ y : Y, (condDistSnd (P.map fun p => ((p.1, p.2.1), p.2.2)) ab).pmf y =
            P.pmf (ab.1, ab.2, y) / (P.map fun p => (p.1, p.2.1)).pmf ab := fun y => by
          rw [condDistSnd_pmf _ ab hab' y, hfst]
          congr 1; simp only [ProbDist.map]
          rw [Finset.sum_eq_single (ab.1, ab.2, y)]
          · simp
          · rintro ⟨a', b', y'⟩ _ hne; rw [if_neg]; intro h; apply hne; simp at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        have hac_cd : AbsCont (condDistSnd (P.map fun p => ((p.1, p.2.1), p.2.2)) ab) Q := by
          intro y hy
          have hpy0 : (P.map fun p => p.2.2).pmf y = 0 := hac y hy
          have hpmf0 : P.pmf (ab.1, ab.2, y) = 0 := by
            have hle : P.pmf (ab.1, ab.2, y) ≤ (P.map fun p => p.2.2).pmf y := by
              simp only [ProbDist.map]
              calc P.pmf (ab.1, ab.2, y) = (if (ab.1, ab.2, y).2.2 = y then P.pmf (ab.1, ab.2, y) else 0) := by simp
                _ ≤ _ := Finset.single_le_sum (f := fun p : A × B × Y => if p.2.2 = y then P.pmf p else 0)
                    (fun p _ => by split_ifs <;> [exact P.nonneg p; exact le_rfl]) (Finset.mem_univ (ab.1, ab.2, y))
            exact le_antisymm (by linarith) (P.nonneg _)
          rw [hcd_eq y, hpmf0, zero_div]
        rw [hkl_ent _ hac_cd, mul_sub, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hq : Q.pmf y ≤ 0
        · simp [hq]
        · rw [if_neg hq, if_neg hq, hcd_eq y]; field_simp [hab.ne']
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hq : Q.pmf y ≤ 0
    · simp [hq]
    · simp only [if_neg hq, ← Finset.sum_mul]
      congr 1
      simp only [ProbDist.map, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'; simp [hy']
      · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ a : A, (P.map Prod.fst).pmf a * klNats (condDistSnd (P.map fun p => (p.1, p.2.2)) a) Q) =
      -(∑ a : A, (P.map Prod.fst).pmf a * entNats (condDistSnd (P.map fun p => (p.1, p.2.2)) a)) -
      (∑ y : Y, if Q.pmf y ≤ 0 then 0 else (P.map fun p => p.2.2).pmf y * Real.log (Q.pmf y)) := by
    have hterm : ∀ a : A,
        (P.map Prod.fst).pmf a * klNats (condDistSnd (P.map fun p => (p.1, p.2.2)) a) Q =
        -((P.map Prod.fst).pmf a * entNats (condDistSnd (P.map fun p => (p.1, p.2.2)) a)) -
        ∑ y : Y, if Q.pmf y ≤ 0 then 0 else (P.map fun p => (p.1, p.2.2)).pmf (a, y) * Real.log (Q.pmf y) := by
      intro a
      have hfst : ((P.map fun p => (p.1, p.2.2)).map Prod.fst) = P.map Prod.fst := by
        apply probDist_ext; intro x; simp [probDist_map_map]; rfl
      by_cases ha : (P.map Prod.fst).pmf a ≤ 0
      · have ha0 := le_antisymm ha ((P.map Prod.fst).nonneg a)
        have hp0 : ∀ y : Y, (P.map fun p => (p.1, p.2.2)).pmf (a, y) = 0 := fun y => by
          have hsum : (∑ y' : Y, (P.map fun p => (p.1, p.2.2)).pmf (a, y')) = 0 := by
            rw [← ha0, ← hfst, ← fst_pmf_eq_map]; rfl
          exact le_antisymm (by have := Finset.single_le_sum (fun y' _ => (P.map fun p => (p.1, p.2.2)).nonneg (a, y')) (Finset.mem_univ y); linarith) ((P.map fun p => (p.1, p.2.2)).nonneg _)
        simp [ha0, hp0]
      · push Not at ha
        have ha' : 0 < ((P.map fun p => (p.1, p.2.2)).map Prod.fst).pmf a := by rwa [hfst]
        have hac_cd : AbsCont (condDistSnd (P.map fun p => (p.1, p.2.2)) a) Q := by
          intro y hy
          have hpy0 : (P.map fun p => p.2.2).pmf y = 0 := hac y hy
          have hpmf0 : (P.map fun p => (p.1, p.2.2)).pmf (a, y) = 0 := by
            have hle : (P.map fun p => (p.1, p.2.2)).pmf (a, y) ≤ (P.map fun p => p.2.2).pmf y := by
              simp only [ProbDist.map]
              refine Finset.sum_le_sum fun p _ => ?_
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (congrArg Prod.snd h1) h2
              · exact P.nonneg p
              · exact le_rfl
            exact le_antisymm (by linarith) ((P.map fun p => (p.1, p.2.2)).nonneg _)
          rw [condDistSnd_pmf _ a ha' y, hpmf0, zero_div]
        rw [hkl_ent _ hac_cd, mul_sub, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hq : Q.pmf y ≤ 0
        · simp [hq]
        · rw [if_neg hq, if_neg hq, condDistSnd_pmf _ a ha' y, hfst]; field_simp [ha.ne']
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hq : Q.pmf y ≤ 0
    · simp [hq]
    · simp only [if_neg hq, ← Finset.sum_mul]
      congr 1
      have hmarg : (P.map fun p => (p.1, p.2.2)).map Prod.snd = P.map fun p => p.2.2 := by
        apply probDist_ext; intro y'; simp [probDist_map_map]; rfl
      rw [← hmarg]; simp only [ProbDist.map, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'; simp [hy']
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]
  have he1 := entNats_prod_sub_fst (P.map fun p => ((p.1, p.2.1), p.2.2))
  have he2 := entNats_prod_sub_fst (P.map fun p => (p.1, p.2.2))
  have hfst1 : (P.map fun p => ((p.1, p.2.1), p.2.2)).map Prod.fst = P.map fun p => (p.1, p.2.1) := by
    apply probDist_ext; intro x; simp [probDist_map_map]; rfl
  have hfst2 : (P.map fun p => (p.1, p.2.2)).map Prod.fst = P.map Prod.fst := by
    apply probDist_ext; intro x; simp [probDist_map_map]; rfl
  have heq_assoc : entNats (P.map fun p => ((p.1, p.2.1), p.2.2)) = entNats P :=
    entNats_map_equiv P (Equiv.prodAssoc A B Y).symm
  rw [hfst1, heq_assoc] at he1
  rw [hfst2] at he2
  unfold condMI
  linarith

/-- Symmetry of conditional mutual information: `I(B; C | A) = I(C; B | A)`. -/
lemma condMI_symm (P : ProbDist (A × B × C)) :
    condMI (P.map fun p => (p.1, p.2.2, p.2.1)) = condMI P := by
  unfold condMI
  have h1 : (P.map fun p => (p.1, p.2.2, p.2.1)).map (fun p => (p.1, p.2.1)) = P.map fun p => (p.1, p.2.2) := by
    apply probDist_ext; intro x; simp [probDist_map_map]; rfl
  have h2 : (P.map fun p => (p.1, p.2.2, p.2.1)).map (fun p => (p.1, p.2.2)) = P.map fun p => (p.1, p.2.1) := by
    apply probDist_ext; intro x; simp [probDist_map_map]; rfl
  have h3 : (P.map fun p => (p.1, p.2.2, p.2.1)).map Prod.fst = P.map Prod.fst := by
    apply probDist_ext; intro x; simp [probDist_map_map]; rfl
  have h4 : entNats (P.map fun p => (p.1, p.2.2, p.2.1)) = entNats P :=
    entNats_map_equiv P (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm B C))
  rw [h1, h2, h3, h4]; ring

/-- Chain rule for conditional mutual information:
    `I(B; (C, D) | A) = I(B; C | A) + I(B; D | (A, C))`. -/
lemma condMI_chain (P : ProbDist (A × B × C × D)) :
    condMI P =
      condMI (P.map fun p => (p.1, p.2.1, p.2.2.1)) +
      condMI (P.map fun p => ((p.1, p.2.2.1), p.2.1, p.2.2.2)) := by
  unfold condMI
  have hm1 : (P.map fun p => (p.1, p.2.1, p.2.2.1)).map (fun p => (p.1, p.2.1)) = P.map fun p => (p.1, p.2.1) := by
    apply probDist_ext; intro x; simp [probDist_map_map]; rfl
  have hm2 : (P.map fun p => (p.1, p.2.1, p.2.2.1)).map (fun p => (p.1, p.2.2)) = P.map fun p => (p.1, p.2.2.1) := by
    apply probDist_ext; intro x; simp [probDist_map_map]; rfl
  have hm3 : (P.map fun p => (p.1, p.2.1, p.2.2.1)).map Prod.fst = P.map Prod.fst := by
    apply probDist_ext; intro x; simp [probDist_map_map]; rfl
  have hm4 : (P.map fun p => ((p.1, p.2.2.1), p.2.1, p.2.2.2)).map Prod.fst = P.map fun p => (p.1, p.2.2.1) := by
    apply probDist_ext; intro x; simp [probDist_map_map]; rfl
  have heq1 : entNats ((P.map fun p => ((p.1, p.2.2.1), p.2.1, p.2.2.2)).map fun p => (p.1, p.2.1)) =
      entNats (P.map fun p => (p.1, p.2.1, p.2.2.1)) := by
    have hmap : ((P.map fun p => ((p.1, p.2.2.1), p.2.1, p.2.2.2)).map fun p => (p.1, p.2.1)) =
        (P.map fun p => (p.1, p.2.1, p.2.2.1)).map (fun q : A × B × C => ((q.1, q.2.2), q.2.1)) := by
      apply probDist_ext; intro x; simp [probDist_map_map]; rfl
    rw [hmap]
    exact entNats_map_equiv _
      { toFun := fun q => ((q.1, q.2.2), q.2.1), invFun := fun q => (q.1.1, q.2, q.1.2),
        left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have heq2 : entNats ((P.map fun p => ((p.1, p.2.2.1), p.2.1, p.2.2.2)).map fun p => (p.1, p.2.2)) =
      entNats (P.map fun p => (p.1, p.2.2)) := by
    have hmap : ((P.map fun p => ((p.1, p.2.2.1), p.2.1, p.2.2.2)).map fun p => (p.1, p.2.2)) =
        (P.map fun p => (p.1, p.2.2)).map (fun q : A × C × D => ((q.1, q.2.1), q.2.2)) := by
      apply probDist_ext; intro x; simp [probDist_map_map]; rfl
    rw [hmap]
    exact entNats_map_equiv _ (Equiv.prodAssoc A C D).symm
  have heq3 : entNats (P.map fun p => ((p.1, p.2.2.1), p.2.1, p.2.2.2)) = entNats P :=
    entNats_map_equiv P
      { toFun := fun p => ((p.1, p.2.2.1), p.2.1, p.2.2.2), invFun := fun q => (q.1.1, q.2.1, q.1.2, q.2.2),
        left_inv := fun ⟨_, _, _, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
  rw [hm1, hm2, hm3, hm4, heq1, heq2, heq3]; ring

/-- Nonnegativity of `condMI`: `0 ≤ I(B; C | A)`. -/
lemma condMI_nonneg (P : ProbDist (A × B × C)) : 0 ≤ condMI P := by
  rw [condMI_eq_exp_miNats]
  exact Finset.sum_nonneg fun a _ => mul_nonneg ((P.map Prod.fst).nonneg a) (miNats_nonneg _)

/-- `I(B; C | A) = 0` when `C` is generated from `A` via a DMC `M : DMC A C` independently of `B`. -/
lemma condMI_eq_zero_of_markov (PAB : ProbDist (A × B)) (M : DMC A C) :
    let P : ProbDist (A × B × C) :=
      { pmf := fun p => PAB.pmf (p.1, p.2.1) * M.trans p.1 p.2.2
        nonneg := fun p => mul_nonneg (PAB.nonneg _) (M.nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, M.sum_one, mul_one]
          rw [← Fintype.sum_prod_type]; exact PAB.sum_one }
    condMI P = 0 := by
  classical
  intro P
  rw [condMI_eq_exp_miNats]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : (P.map Prod.fst).pmf a ≤ 0
  · have ha0 := le_antisymm ha ((P.map Prod.fst).nonneg a); simp [ha0]
  · push Not at ha
    have hprod : condDistSnd P a = ((condDistSnd P a).map Prod.fst).prod (dmcRow M a) := by
      apply probDist_ext; rintro ⟨b, c⟩
      have hcd_b : ((condDistSnd P a).map Prod.fst).pmf b = PAB.pmf (a, b) / (P.map Prod.fst).pmf a := by
        simp only [ProbDist.map]
        have hsum : (∑ x : B × C, if x.1 = b then (condDistSnd P a).pmf x else 0) =
            (∑ x : B × C, if x.1 = b then P.pmf (a, x) else 0) / (P.map Prod.fst).pmf a := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs
          · exact condDistSnd_pmf P a ha x
          · simp
        rw [hsum]; congr 1
        rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
        · simp only [↓reduceIte, P, ← Finset.mul_sum, M.sum_one, mul_one]
        · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ => by simp [hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [condDistSnd_pmf P a ha (b, c)]
      simp only [ProbDist.prod, hcd_b, dmcRow, P]; ring
    have hmi0 : miNats (condDistSnd P a) = 0 := by
      rw [hprod, miNats_eq_entNats]
      have h1 : (((condDistSnd P a).map Prod.fst).prod (dmcRow M a)).map Prod.fst = (condDistSnd P a).map Prod.fst := by
        apply probDist_ext; intro b
        change (∑ x : B × C, if x.1 = b then ((condDistSnd P a).map Prod.fst).pmf x.1 * (dmcRow M a).pmf x.2 else 0) =
          ((condDistSnd P a).map Prod.fst).pmf b
        rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
        · simp only [↓reduceIte, ← Finset.mul_sum, (dmcRow M a).sum_one, mul_one]
        · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ => by simp [hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : (((condDistSnd P a).map Prod.fst).prod (dmcRow M a)).map Prod.snd = dmcRow M a := by
        apply probDist_ext; intro c
        change (∑ x : B × C, if x.2 = c then ((condDistSnd P a).map Prod.fst).pmf x.1 * (dmcRow M a).pmf x.2 else 0) =
          (dmcRow M a).pmf c
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c]
        · simp only [↓reduceIte, ← Finset.sum_mul, ((condDistSnd P a).map Prod.fst).sum_one, one_mul]
        · intro c' _ hc'; exact Finset.sum_eq_zero fun _ _ => by simp [hc']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hent_prod : entNats (((condDistSnd P a).map Prod.fst).prod (dmcRow M a)) =
          entNats ((condDistSnd P a).map Prod.fst) + entNats (dmcRow M a) := by
        have hch := entNats_prod_sub_fst (((condDistSnd P a).map Prod.fst).prod (dmcRow M a))
        rw [h1] at hch
        have hcd_eq : ∀ b, 0 < ((condDistSnd P a).map Prod.fst).pmf b →
            condDistSnd (((condDistSnd P a).map Prod.fst).prod (dmcRow M a)) b = dmcRow M a := fun b hb => by
          apply probDist_ext; intro c
          have hb' : 0 < ((((condDistSnd P a).map Prod.fst).prod (dmcRow M a)).map Prod.fst).pmf b := by rwa [h1]
          rw [condDistSnd_pmf _ b hb' c, h1]; simp only [ProbDist.prod]; field_simp [hb.ne']
        have hsum : (∑ b, ((condDistSnd P a).map Prod.fst).pmf b *
            entNats (condDistSnd (((condDistSnd P a).map Prod.fst).prod (dmcRow M a)) b)) = entNats (dmcRow M a) := by
          have h3 : ∀ b, ((condDistSnd P a).map Prod.fst).pmf b *
              entNats (condDistSnd (((condDistSnd P a).map Prod.fst).prod (dmcRow M a)) b) =
              ((condDistSnd P a).map Prod.fst).pmf b * entNats (dmcRow M a) := fun b => by
            by_cases hb : ((condDistSnd P a).map Prod.fst).pmf b ≤ 0
            · have hb0 := le_antisymm hb (((condDistSnd P a).map Prod.fst).nonneg b); simp [hb0]
            · push Not at hb; rw [hcd_eq b hb]
          simp_rw [h3, ← Finset.sum_mul, ((condDistSnd P a).map Prod.fst).sum_one, one_mul]
        linarith
      rw [h1, h2, hent_prod]; ring
    rw [hmi0, mul_zero]

private lemma condMI_lessNoisy_mi_eq {A B X Y : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    (PABX : ProbDist (A × B × X)) (a : A) (ha : 0 < (PABX.map Prod.fst).pmf a)
    (eB : B ≃ Fin (Fintype.card B))
    (W : DMC X Y) (PW : ProbDist (A × B × Y))
    (hPW : ∀ p, PW.pmf p = ∑ x : X, PABX.pmf (p.1, p.2.1, x) * W.trans x p.2.2)
    (hfstW : PW.map Prod.fst = PABX.map Prod.fst) :
    let PBa : ProbDist (Fin (Fintype.card B)) := ((condDistSnd PABX a).map Prod.fst).map eB
    let Ka : DMC (Fin (Fintype.card B)) X :=
      { trans := fun u x =>
          let b := eB.symm u
          if h : 0 < ((condDistSnd PABX a).map Prod.fst).pmf b then
            (condDistSnd PABX a).pmf (b, x) / ((condDistSnd PABX a).map Prod.fst).pmf b
          else ((condDistSnd PABX a).map Prod.snd).pmf x
        nonneg := fun u x => by
          dsimp only; split_ifs with h
          · exact div_nonneg ((condDistSnd PABX a).nonneg _) h.le
          · exact ((condDistSnd PABX a).map Prod.snd).nonneg x
        sum_one := fun u => by
          dsimp only; split_ifs with h
          · rw [← Finset.sum_div]
            have hsum : (∑ x : X, (condDistSnd PABX a).pmf (eB.symm u, x)) =
                ((condDistSnd PABX a).map Prod.fst).pmf (eB.symm u) := by
              rw [← fst_pmf_eq_map]; rfl
            rw [hsum, div_self h.ne']
          · exact ((condDistSnd PABX a).map Prod.snd).sum_one }
    miNats ((dmcComp Ka W).joint PBa) = miNats (condDistSnd PW a) := by
  classical
  intro PBa Ka
  have heq_joint : (dmcComp Ka W).joint PBa = (condDistSnd PW a).map (Equiv.prodCongr eB (Equiv.refl Y)) := by
    apply probDist_ext; rintro ⟨u, y⟩
    have hmap : ((condDistSnd PW a).map (Equiv.prodCongr eB (Equiv.refl Y))).pmf (u, y) =
        (condDistSnd PW a).pmf (eB.symm u, y) := by
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (eB.symm u, y)]
      · simp
      · rintro ⟨b', y'⟩ _ hne; rw [if_neg]; intro h; apply hne
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        simp at h1 h2; subst h2; ext; simp [← h1]; rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmap]
    have haW : 0 < (PW.map Prod.fst).pmf a := by rwa [hfstW]
    rw [condDistSnd_pmf PW a haW (eB.symm u, y), hfstW, hPW]
    let Q := (condDistSnd PABX a).map Prod.fst
    have hPBa : (Q.map eB).pmf u = Q.pmf (eB.symm u) := by
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (eB.symm u)]
      · simp
      · intro b' _ hb'; rw [if_neg]; intro h; exact hb' (by rw [← h, eB.symm_apply_apply])
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [DMC.joint, dmcComp]
    change (Q.map eB).pmf u * _ = _
    rw [hPBa]
    by_cases hb : 0 < ((condDistSnd PABX a).map Prod.fst).pmf (eB.symm u)
    · rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Ka, dif_pos hb]
      rw [condDistSnd_pmf PABX a ha (eB.symm u, x)]
      dsimp only [Q]
      field_simp [hb.ne', ha.ne']
    · have hb0 : ((condDistSnd PABX a).map Prod.fst).pmf (eB.symm u) = 0 :=
        le_antisymm (not_lt.mp hb) (((condDistSnd PABX a).map Prod.fst).nonneg _)
      rw [hb0, zero_mul]
      symm; rw [div_eq_zero_iff]; left
      refine Finset.sum_eq_zero fun x _ => ?_
      have h0 : PABX.pmf (a, eB.symm u, x) = 0 := by
        have hle : (condDistSnd PABX a).pmf (eB.symm u, x) ≤ ((condDistSnd PABX a).map Prod.fst).pmf (eB.symm u) := by
          rw [← fst_pmf_eq_map]
          exact Finset.single_le_sum (fun x' _ => (condDistSnd PABX a).nonneg (eB.symm u, x')) (Finset.mem_univ x)
        have hcd0 : (condDistSnd PABX a).pmf (eB.symm u, x) = 0 := le_antisymm (by linarith) ((condDistSnd PABX a).nonneg _)
        rw [condDistSnd_pmf PABX a ha (eB.symm u, x), div_eq_zero_iff] at hcd0
        rcases hcd0 with h | h
        · exact h
        · linarith
      rw [h0, zero_mul]
  rw [heq_joint, miNats_eq_entNats, miNats_eq_entNats]
  have hfst_eq : ((condDistSnd PW a).map (Equiv.prodCongr eB (Equiv.refl Y))).map Prod.fst =
      ((condDistSnd PW a).map Prod.fst).map eB := by
    apply probDist_ext; intro u; simp [probDist_map_map]; rfl
  have hsnd_eq : ((condDistSnd PW a).map (Equiv.prodCongr eB (Equiv.refl Y))).map Prod.snd =
      (condDistSnd PW a).map Prod.snd := by
    apply probDist_ext; intro y; simp [probDist_map_map]; rfl
  rw [hfst_eq, hsnd_eq, entNats_map_equiv _ eB, entNats_map_equiv _ (Equiv.prodCongr eB (Equiv.refl Y))]

/-- Conditional less-noisy inequality: if `LessNoisy W1 WZ` and `(A, B) → X → (Y1, Z)`
    under `(W1, WZ)`, then `I(B; Y1 | A) ≥ I(B; Z | A)`. -/
lemma condMI_lessNoisy (PABX : ProbDist (A × B × X)) (W1 : DMC X Y1) (WZ : DMC X Z)
    (hln : LessNoisy W1 WZ) :
    let P1 : ProbDist (A × B × Y1) :=
      { pmf := fun p => ∑ x : X, PABX.pmf (p.1, p.2.1, x) * W1.trans x p.2.2
        nonneg := fun p => Finset.sum_nonneg fun x _ => mul_nonneg (PABX.nonneg _) (W1.nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
          have h1 : ∀ a b, (∑ y1 : Y1, ∑ x : X, PABX.pmf (a, b, x) * W1.trans x y1) =
              ∑ x : X, PABX.pmf (a, b, x) := fun a b => by
            rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, W1.sum_one, mul_one]
          have h2 : ∀ a : A, (∑ b : B, ∑ x : X, PABX.pmf (a, b, x)) = ∑ bx : B × X, PABX.pmf (a, bx) :=
            fun a => (Fintype.sum_prod_type (fun bx : B × X => PABX.pmf (a, bx))).symm
          simp_rw [h1, h2]; rw [← Fintype.sum_prod_type]; exact PABX.sum_one }
    let PZ : ProbDist (A × B × Z) :=
      { pmf := fun p => ∑ x : X, PABX.pmf (p.1, p.2.1, x) * WZ.trans x p.2.2
        nonneg := fun p => Finset.sum_nonneg fun x _ => mul_nonneg (PABX.nonneg _) (WZ.nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
          have h1 : ∀ a b, (∑ z : Z, ∑ x : X, PABX.pmf (a, b, x) * WZ.trans x z) =
              ∑ x : X, PABX.pmf (a, b, x) := fun a b => by
            rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, WZ.sum_one, mul_one]
          have h2 : ∀ a : A, (∑ b : B, ∑ x : X, PABX.pmf (a, b, x)) = ∑ bx : B × X, PABX.pmf (a, bx) :=
            fun a => (Fintype.sum_prod_type (fun bx : B × X => PABX.pmf (a, bx))).symm
          simp_rw [h1, h2]; rw [← Fintype.sum_prod_type]; exact PABX.sum_one }
    condMI PZ ≤ condMI P1 := by
  intro P1 PZ
  rw [condMI_eq_exp_miNats, condMI_eq_exp_miNats]
  have hfst1 : P1.map Prod.fst = PABX.map Prod.fst := by
    apply probDist_ext; intro a; simp only [ProbDist.map, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => ?_
    by_cases ha : a' = a
    · subst ha; simp only [↓reduceIte]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, W1.sum_one, mul_one]
    · simp [ha]
  have hfstZ : PZ.map Prod.fst = PABX.map Prod.fst := by
    apply probDist_ext; intro a; simp only [ProbDist.map, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => ?_
    by_cases ha : a' = a
    · subst ha; simp only [↓reduceIte]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, WZ.sum_one, mul_one]
    · simp [ha]
  rw [hfst1, hfstZ]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : (PABX.map Prod.fst).pmf a ≤ 0
  · have ha0 := le_antisymm ha ((PABX.map Prod.fst).nonneg a); simp [ha0]
  · push Not at ha
    apply mul_le_mul_of_nonneg_left _ ha.le
    let eB := Fintype.equivFin B
    let PBa : ProbDist (Fin (Fintype.card B)) := ((condDistSnd PABX a).map Prod.fst).map eB
    let Ka : DMC (Fin (Fintype.card B)) X :=
      { trans := fun u x =>
          let b := eB.symm u
          if h : 0 < ((condDistSnd PABX a).map Prod.fst).pmf b then
            (condDistSnd PABX a).pmf (b, x) / ((condDistSnd PABX a).map Prod.fst).pmf b
          else ((condDistSnd PABX a).map Prod.snd).pmf x
        nonneg := fun u x => by
          dsimp only; split_ifs with h
          · exact div_nonneg ((condDistSnd PABX a).nonneg _) h.le
          · exact ((condDistSnd PABX a).map Prod.snd).nonneg x
        sum_one := fun u => by
          dsimp only; split_ifs with h
          · rw [← Finset.sum_div]
            have hsum : (∑ x : X, (condDistSnd PABX a).pmf (eB.symm u, x)) =
                ((condDistSnd PABX a).map Prod.fst).pmf (eB.symm u) := by
              rw [← fst_pmf_eq_map]; rfl
            rw [hsum, div_self h.ne']
          · exact ((condDistSnd PABX a).map Prod.snd).sum_one }
    have hln_a := hln (Fintype.card B) PBa Ka
    rw [← condMI_lessNoisy_mi_eq PABX a ha eB W1 P1 (fun _ => rfl) hfst1,
        ← condMI_lessNoisy_mi_eq PABX a ha eB WZ PZ (fun _ => rfl) hfstZ]
    exact hln_a

end CondMICalculus

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
